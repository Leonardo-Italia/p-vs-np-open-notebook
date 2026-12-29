"""Note 30. Generate and replay small PCR proofs on the lifted CNFs.

Python 3.10+ and the Note 28 phase_pcr.py in the same directory.
A block is a list of [earlier line, scalar, multiplier word] summands.
Only single-variable multiplications and linear combinations are needed.
The reader evaluates these in the formal ring without any reductions.
"""

import argparse
import json
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path

import phase_pcr as base

# 2 denotes omega and 3 denotes 1+omega.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
ONE = {(): 1}


def term(x):
    return {(x,): 1}


def plus(*polys):
    out = defaultdict(int)
    for p in polys:
        for m, c in p.items():
            out[m] ^= c
    return {m: c for m, c in out.items() if c}


def times(*polys):
    val = ONE
    for p in polys:
        out = defaultdict(int)
        for u, c in val.items():
            for v, d in p.items():
                out[tuple(sorted(u+v))] ^= MUL[c][d]
        val = {m: c for m, c in out.items() if c}
    return val


def lit(x):
    return term(x) if x > 0 else plus(ONE, term(-x))


def source(n, arcs, last=1):
    """Clauses on positive indicator IDs, in the order of the ternary branch."""
    out = {}
    for e in range(len(arcs)):
        xs = tuple(3*e+1+j for j in range(3))
        out["some", 3, e] = xs
        for i, j in combinations(range(3), 2):
            out["pair", 3, e, i, j] = (-xs[i], -xs[j])
    for v in range(n):
        edges = [e for e, ends in enumerate(arcs) if v in ends]
        assert edges
        for ds in product(range(3), repeat=len(edges)):
            signed = sum(j if arcs[e][0] == v else -j for e, j in zip(edges, ds))
            if signed % 3 != (last if v == n-1 else 0):
                out["forbid", 3, v, ds] = tuple(-3*e-1-j for e, j in zip(edges, ds))
    return out


class Lift:
    def __init__(self, n, arcs, last=1):
        assert n >= 2 and all(0 <= u < n and 0 <= v < n and u != v for u, v in arcs)
        self.n, self.arcs = n, arcs
        self.src = source(n, arcs, last)
        self.bits = 0
        self.occ = defaultdict(list)
        self.by_clause, self.links, self.clauses, self.gates = {}, {}, [], []
        for key, clause in self.src.items():
            a = self.fresh()
            positions = [(a, self.fresh(), self.fresh()) for x in clause]
            for x, pos in zip(clause, positions):
                self.occ[abs(x)].append(pos)
            start = len(self.clauses)
            for i in range(2):
                xs = [pos[1+i] if x > 0 else -pos[1+i] for x, pos in zip(clause, positions)]
                z = xs[0]
                for x in xs[1:]:
                    z = self.gate(z, x, False)
                self.clauses.append((-a if i else a, z))
            self.by_clause[key] = positions, range(start, len(self.clauses))
        for chain in self.occ.values():
            for u, v in zip(chain, chain[1:]):
                start = len(self.clauses)
                for i, j in product(range(2), repeat=2):
                    g = self.gate(u[0] if i else -u[0], v[0] if j else -v[0], True)
                    x, y = u[1+i], v[1+j]
                    self.clauses.extend([(-g, -x, y), (-g, -y, x)])
                self.links[u, v] = range(start, len(self.clauses))
        self.shifts = {}
        for x, chain in self.occ.items():
            if (x-1) % 3:
                a, b, c = chain[0]
                for inputs in [(b,), (c,), (a, b), (a, c)]:
                    self.shifts[inputs] = self.bits + len(self.shifts) + 1
        self.defs = {z: plus({(): 2}, *map(term, inputs)) for inputs, z in self.shifts.items()}
        self.init = [{tuple(sorted(-x for x in clause)): 1} for clause in self.clauses]
        self.comp, self.bool, self.shift_id = {}, {}, {}
        for i in range(1, self.bits+1):
            self.comp[i] = len(self.init)
            self.init.append(plus(ONE, term(i), term(-i)))
            self.bool[i] = len(self.init)
            self.init.append({(i, i): 1, (i,): 1})
        for z, rhs in self.defs.items():
            self.shift_id[z] = len(self.init)
            self.init.append(plus(term(z), rhs))

    def fresh(self):
        self.bits += 1
        return self.bits

    def gate(self, x, y, is_and):
        z = self.fresh()
        self.gates.append((x, y, z, is_and))
        if is_and:
            self.clauses.extend([(-z, x), (-z, y), (z, -x, -y)])
        else:
            self.clauses.extend([(z, -x), (z, -y), (-z, x, y)])
        return z

    def phase(self, pos):
        a, b, c = pos

        def p(*inputs):
            return {(self.shifts[inputs],): 3}

        # Cancel p(a)^6 on the cube before writing the monomial.
        return times(p(a, b), p(a, b), p(b), p(b), p(a, c), p(c), p(c))


def lookup(pos):
    a, b, c = pos
    return plus(times(lit(-a), term(b)), times(term(a), term(c)))


def sub(poly, meanings):
    return plus(*(times({(): c}, *(meanings[i] for i in m)) for m, c in poly.items()))


def weighted(index, coeff=ONE):
    return [(index, c, m) for m, c in coeff.items()]


class Writer:
    def __init__(self, lift):
        self.f = lift
        self.ops = []
        self.bans = {}
        self.equal = {}
        for (u, v), clauses in lift.links.items():
            self.equal[u, v] = self.local(plus(lookup(u), lookup(v)), clauses)

    def issue(self, summands):
        # A zero line is an explicit cancellation of two copies of one axiom.
        self.ops.append(summands or [(0, 1, ()), (0, 1, ())])
        return len(self.f.init) + len(self.ops) - 1

    def ban(self, i):
        if i not in self.bans:
            xs = [-x for x in self.f.clauses[i]]
            proof = weighted(i)
            for k, x in enumerate(xs):
                if x < 0:
                    ctx = times(*(lit(y) for y in xs[:k]), *(term(y) for y in xs[k+1:]))
                    proof += weighted(self.f.comp[-x], ctx)
            self.bans[i] = self.issue(proof)
        return self.bans[i]

    def reduce(self, poly, proof):
        # Add static multiples deriving poly plus its multilinear representative.
        reps = []
        for m, scalar in poly.items():
            p = {(): scalar}
            for k, x in enumerate(m):
                tail = {m[k+1:]: 1}
                if x in self.f.defs:
                    proof += weighted(self.f.shift_id[x], times(p, tail))
                    rhs = self.f.defs[x]
                else:
                    rhs = term(x)
                nxt = defaultdict(int)
                for word, c in times(p, rhs).items():
                    xs = list(word)
                    if len(set(word)) != len(word):
                        y = next(y for y in word if word.count(y) == 2)
                        xs.remove(y)
                        ctx = xs.copy()
                        ctx.remove(y)
                        proof += weighted(self.f.bool[y], times({tuple(ctx): c}, tail))
                    nxt[tuple(xs)] ^= c
                p = {u: a for u, a in nxt.items() if a}
            reps.append(p)
        return plus(*reps)

    def local(self, poly, clauses):
        proof = []
        rep = self.reduce(poly, proof)
        if rep:
            support = sorted({x for m in rep for x in m})

            def branch(true, c):
                # Stop at a violated clause. Multiply only by missing literals.
                pending = []
                for i in clauses:
                    q = self.f.clauses[i]
                    if any(x in true for x in q):
                        continue
                    missing = [x for x in q if -x not in true]
                    if not missing:
                        ctx = sorted(true.difference(-x for x in q))
                        proof.extend(weighted(self.ban(i), times({(): c}, *map(lit, ctx))))
                        return
                    pending.append(missing)
                assert pending, "local consequence is false"
                y = min(pending, key=len)[0]
                branch(true | {y}, c)
                branch(true | {-y}, c)

            for signs in product((1, -1), repeat=len(support)):
                true = {x*s for x, s in zip(support, signs)}
                c = 0
                for m, a in rep.items():
                    if all(y in true for y in m):
                        c ^= a
                if c:
                    branch(true, c)
        return self.issue(proof)

    def clause(self, key):
        xs = self.f.src[key]
        positions, checks = self.f.by_clause[key]
        vals = [plus(lookup(pos), ONE if x > 0 else {}) for x, pos in zip(xs, positions)]
        start = self.local(times(*vals), checks)
        proof = weighted(start)
        for k, (x, pos) in enumerate(zip(xs, positions)):
            chain = self.f.occ[abs(x)]
            rest = times(*vals[:k], *vals[k+1:])
            for u, v in zip(chain, chain[1:]):
                if u == pos:
                    break
                proof += weighted(self.equal[u, v], rest)
            vals[k] = plus(lookup(chain[0]), ONE if x > 0 else {})
        return self.issue(proof)


    def generate(self):
        f = self.f
        m = len(f.arcs)
        # Reuse only the proof schedule of Note 28. Select its ternary
        # branch by setting the guard bit to one, and zero the unused bits.
        meanings = {1: ONE, -1: {}}
        for e in range(m):
            for j in (0, 1):
                i = abs(base.bit(2, e, j))
                meanings[i], meanings[-i] = {}, ONE
            for j in range(3):
                x = base.bit(3, e, j)
                pos = f.occ[3*e+1+j][0]
                meanings[x] = lookup(pos)
                meanings[-x] = plus(ONE, meanings[x])
                if j:
                    p = f.phase(pos)
                    meanings[base.shift(m, e, j)] = (times({(): 2}, p) if x > 0 else
                                                       times({(): 3}, p, p))
        lines = []
        for key, poly in base.axioms(f.n, f.arcs).items():
            if key in f.src:
                lines.append(self.clause(key))
            else:
                lines.append(self.local(sub(poly, meanings), ()))
        for op in base.generate(f.n, f.arcs):
            if op[0] == "+":
                _, i, j, c = op
                lines.append(self.issue(weighted(lines[i])+weighted(lines[j], {(): c})))
            else:
                _, i, x = op
                lines.append(self.issue(weighted(lines[i], meanings[x])))
        assert lines[-1] == len(f.init)+len(self.ops)-1
        return [f.n, f.arcs, self.ops]


def replay(doc):
    """Use only the lifted axioms and explicit PCR rules. No substitution."""
    n, arcs, ops = doc
    assert type(n) is int and all(type(x) is int for edge in arcs for x in edge)
    f = Lift(n, arcs)
    rows = f.init.copy()
    steps = 0
    for block in ops:
        assert block
        out = defaultdict(int)
        for i, c, word in block:
            assert type(i) is int and 0 <= i < len(rows)
            assert type(c) is int and 1 <= c < 4
            assert all(type(x) is int and (1 <= abs(x) <= f.bits or x in f.defs) for x in word)
            # Concatenation records the successive formal multiplications.
            # Sorting uses commutativity, never idempotence.
            steps += len(word)
            for m, d in rows[i].items():
                out[tuple(sorted((*m, *word)))] ^= MUL[c][d]
        rows.append({m: c for m, c in out.items() if c})
    assert rows[-1] == ONE
    return len(f.clauses), f.bits, len(f.defs), len(ops), steps


def balanced(n, arcs):
    """Control with zero charge at every vertex and zero flow."""
    f = Lift(n, arcs, 0)
    for mode in range(4):
        values = {}
        for k, (key, (positions, _)) in enumerate(f.by_clause.items()):
            i = (mode & 1) ^ ((mode >> 1) & (k & 1))
            for x, (a, b, c) in zip(f.src[key], positions):
                values[a] = i
                selected = (abs(x)-1) % 3 == 0
                values[b], values[c] = (not selected, selected) if i else (selected, not selected)

        def read(x):
            return bool(values[abs(x)]) != (x < 0)

        for x, y, z, is_and in f.gates:
            values[z] = (read(x) and read(y)) if is_and else (read(x) or read(y))
        assert len(values) == f.bits
        assert all(any(map(read, clause)) for clause in f.clauses)


def test(folder):
    for n, arcs in [(2, [(0, 1)]), (3, [(0, 1), (1, 2), (2, 0)]),
                    (4, [(0, 1), (0, 1), (1, 2), (2, 3), (3, 0)])]:
        balanced(n, arcs)
        doc = Writer(Lift(n, arcs)).generate()
        print(f"n={n} balanced=4 clauses,bits,shifts,blocks,multiplications={replay(doc)}")
        if folder:
            (folder / f"lift{n}.json").write_text(json.dumps(doc) + "\n")
        # Scale the conclusion, then require rejection of the changed proof.
        for j, (i, c, w) in enumerate(doc[-1][-1]):
            doc[-1][-1][j] = (i, MUL[2][c], w)
        try:
            replay(doc)
        except AssertionError:
            continue
        raise AssertionError("an altered conclusion was accepted")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--export", type=Path)
    group.add_argument("--verify", nargs="+", type=Path)
    opts = parser.parse_args()
    if opts.verify:
        for path in opts.verify:
            print(path, replay(json.loads(path.read_text())))
    else:
        if opts.export:
            opts.export.mkdir()
        test(opts.export)
