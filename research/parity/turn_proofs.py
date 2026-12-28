"""Static slabs and replay for Note 29, Python 3.10+.

Signed IDs stand for distinct variables x and xbar in the formal ring.
All coefficients are integers. No Boolean reductions are used in replay.
"""

from collections import defaultdict
from itertools import product
from pathlib import Path
import argparse
import json


def mono(*xs):
    return tuple(sorted(xs))


def mon(*xs):
    return {mono(*xs): 1}


def add(*polys):
    out = defaultdict(int)
    for p in polys:
        for m, c in p.items():
            out[m] += c
    return {m: c for m, c in out.items() if c}


def neg(p):
    return {m: -c for m, c in p.items()}


def times(p, q):
    out = defaultdict(int)
    for m, c in p.items():
        for n, d in q.items():
            out[mono(*m, *n)] += c*d
    return {m: c for m, c in out.items() if c}


ONE = mon()


class Formula:
    def __init__(self, h, R):
        assert h >= 1 and R >= 2
        self.h, self.R = h, R
        self.I = range(R)
        self.side = ["-"]
        self.bans = set()
        self.parents = {}
        self.rows = []
        self.pre, self.a, self.b, self.chains = {}, {}, {}, {}
        for layer in range(h+1):
            row = []
            for j in range(h+1-layer):
                v = len(self.parents)
                self.parents[v] = tuple(self.rows[-1][j:j+2]) if layer else ()
                row.append(v)
                self.pre[v] = p = [self.bit("A") for _ in range(R+1)]
                self.a[v] = a = [self.bit("A") for _ in self.I]
                self.b[v] = [self.bit("B") for _ in self.I]
                self.bans.update([(p[0],), (-p[-1],)])
                for i in self.I:
                    for x, y, z in product((0, 1), repeat=3):
                        if x+y != z:
                            self.bans.add(mono(*[u if b else -u for u, b in
                                                  zip((p[i], a[i], p[i+1]), (x, y, z))]))
            self.rows.append(row)
        self.top = self.rows[-1][0]
        for v in [*self.parents, -1]:
            vertices = (self.top,) if v == -1 else (*self.parents[v], v)
            for ii in product(self.I, repeat=len(vertices)):
                aa = [self.a[w][i] for w, i in zip(vertices, ii)]
                bb = [self.b[w][i] for w, i in zip(vertices, ii)]
                if v != -1:
                    bb[-1] *= -1
                left, right = self.chain(aa, "A"), self.chain(bb, "B")
                self.chains[v, ii] = left, right
                self.bans.add(mono(left[-1], right[-1]))

    def bit(self, side):
        self.side.append(side)
        return len(self.side)-1

    def chain(self, xs, side):
        outputs = [xs[0]]
        for x in xs[1:]:
            prev, out = outputs[-1], self.bit(side)
            self.bans.update([mono(prev, x, -out), mono(-prev, out), mono(-x, out)])
            outputs.append(out)
        return outputs

    def error(self, v):
        return add(*(mon(a, -b) for a, b in zip(self.a[v], self.b[v])))


# Static expressions are lists of (base, monomial, coefficient).
# Bases: an actual ban ("q", ...), a complement ("c", i) or an earlier
# slab output ("e", vertex). The construction never assumes G or E as a bit.
def ban(*xs):
    return ("q", *mono(*xs))


def comp(x):
    return ("c", abs(x))


def scaled(proof, p):
    for base, m, c in proof:
        for n, d in p.items():
            yield base, mono(*m, *n), c*d


def prefix_gap(f, v):
    """1 - sum a_i by interpolating the prefix discrepancies."""
    p = f.pre[v]
    yield comp(p[-1]), (), -1
    yield ban(-p[-1]), (), 1
    yield ban(p[0]), (), 1
    for i, a in enumerate(f.a[v]):
        xs = (p[i], a, p[i+1])
        for bits in product((0, 1), repeat=3):
            c = bits[2] - bits[0] - bits[1]
            if c:
                yield ban(*(x if b else -x for x, b in zip(xs, bits))), (), c
        # Interpolation inserted (x+xbar) on every absent bit.
        for x, c in zip(xs, (-1, -1, 1)):
            y, z = (u for u in xs if u != x)
            yield comp(y), (x,), -c
            for sign in (-1, 1):
                yield comp(z), mono(x, sign*y), -c


def gap(f, v):
    """G_v - sum a_i b_i."""
    yield from prefix_gap(f, v)
    for a, b in zip(f.a[v], f.b[v]):
        yield comp(b), (a,), -1


def chain_gap(xs, os):
    """Product of inputs minus the flag."""
    for j in range(1, len(xs)):
        x, y, z = os[j-1], xs[j], os[j]
        step = [(ban(x, y, -z), (), 1), (ban(-x, z), (), -1),
                (ban(-y, z), (x,), -1), (comp(z), mono(x, y), -1),
                (comp(x), (z,), 1), (comp(y), mono(x, z), 1)]
        yield from scaled(step, mon(*xs[j+1:]))


def local(f, v):
    """A static expression for the corresponding line of (4)."""
    positive = (f.top,) if v == -1 else f.parents[v]
    vertices = positive if v == -1 else (*positive, v)
    for ii in product(f.I, repeat=len(vertices)):
        aa = [f.a[w][i] for w, i in zip(vertices, ii)]
        bb = [f.b[w][i] for w, i in zip(vertices, ii)]
        if v != -1:
            bb[-1] *= -1
        left, right = f.chains[v, ii]
        yield ban(left[-1], right[-1]), (), 1
        yield from scaled(chain_gap(aa, left), mon(*bb))
        yield from scaled(chain_gap(bb, right), mon(left[-1]))
    for j, w in enumerate(positive):
        factor = ONE if v == -1 else f.error(v)
        for t, u in enumerate(positive):
            if t < j:
                factor = times(factor, add(ONE, neg(f.error(u))))
            elif t > j:
                factor = times(factor, add(*(mon(x, y) for x, y in zip(f.a[u], f.b[u]))))
        yield from scaled(gap(f, w), factor)


def slab(f, v, depth):
    if not depth and f.parents[v]:
        yield ("e", v), (), 1
        return
    yield from local(f, v)
    if f.parents[v]:
        l, r = f.parents[v]
        ev = f.error(v)
        yield from scaled(slab(f, l, depth-1), ev)
        yield from scaled(slab(f, r, depth-1), times(ev, add(ONE, neg(f.error(l)))))


def certificate(f, t):
    assert 1 <= t <= f.h
    result = []
    bottom = 0
    for j in range(t):
        top = (j+1)*f.h//t
        for v in f.rows[top]:
            expr = defaultdict(int)
            for base, m, c in slab(f, v, top-bottom):
                expr[base, m] += c
            if v == f.top:
                for base, m, c in local(f, -1):
                    expr[base, m] += c
            # Emit the actual factor order for every summand.
            side = "AB"[j % 2]
            terms = [(base, sorted(m, key=lambda x: f.side[abs(x)] != side), c)
                     for (base, m), c in expr.items() if c]
            result.append((v, terms))
        bottom = top
    return [f.h, f.R, t, result]

def replay(doc, verbose=True):
    """Check all starting polynomials, unroll multiplications, track path switches."""
    h, R, t, stages = doc
    assert all(type(u) is int for u in (h, R, t)) and 1 <= t <= h and R >= 2
    f = Formula(h, R)
    done = {}
    mults = summands = 0
    for v, terms in stages:
        assert type(v) is int and v in f.parents and v not in done and terms
        line = defaultdict(int)
        paths = {}
        for base, factors, coeff in terms:
            kind, *ids = base
            assert all(type(i) is int for i in ids)
            assert type(coeff) is int and coeff
            hist = {"": 0}
            if kind == "q":
                assert tuple(ids) in f.bans
                row = {tuple(ids): 1}
            elif kind == "c":
                i, = ids
                assert 1 <= i < len(f.side)
                row = {(): -1, (i,): 1, (-i,): 1}
            else:
                assert kind == "e" and len(ids) == 1
                row, hist = done[ids[0]]
            for x in factors:
                assert type(x) is int and 0 < abs(x) < len(f.side)
                letter = f.side[abs(x)]
                hist = {letter: max(k+int(prev not in ("", letter))
                                    for prev, k in hist.items())}
                # Multiply by a single formal variable, preserving all powers.
                row = {tuple(sorted((*m, x))): c for m, c in row.items()}
                mults += 1
            for key, n in hist.items():
                paths[key] = max(paths.get(key, 0), n)
            summands += 1
            for m, c in row.items():
                line[m] += c*coeff
        line = {m: c for m, c in line.items() if c}
        expected = {tuple(sorted((x, -y))): 1 for x, y in zip(f.a[v], f.b[v])}
        assert line == ({(): 1} if v == f.top else expected)
        done[v] = line, paths
    assert stages[-1][0] == f.top
    turns = max(done[f.top][1].values())
    assert turns <= t
    if verbose:
        print(f"h={h} R={R} budget={t} switches={turns} clauses={len(f.bans)}"
              f" summands={summands} multiplications={mults}")


def test():
    for h, R in [(1, 2), (2, 2), (2, 4), (3, 2), (4, 2)]:
        for t in range(1, h+1):
            replay(certificate(Formula(h, R), t))
    doc = certificate(Formula(2, 2), 2)
    doc[2] = 1
    must_fail(doc)
    doc[2] = 2
    doc[-1][-1][1].pop()
    must_fail(doc)
    print("Both altered certificates rejected")


def must_fail(doc):
    try:
        replay(doc, False)
    except AssertionError:
        return
    raise AssertionError("altered proof accepted")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", nargs=4, metavar=("H", "R", "T", "PATH"))
    parser.add_argument("--verify", type=Path)
    opt = parser.parse_args()
    if opt.verify:
        replay(json.loads(opt.verify.read_text()))
    elif opt.export:
        h, R, t, path = opt.export
        doc = certificate(Formula(int(h), int(R)), int(t))
        replay(doc)
        Path(path).write_text(json.dumps(doc) + "\n")
    else:
        test()
