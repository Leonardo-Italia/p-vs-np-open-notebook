"""Note 31, Python 3.10+. Two distinct levels of PCR checks.

For tori replay the final combination from the class and cube equations.
For a four-vertex path replay the entire proof from the lifted clauses,
bit axioms and one distributed polynomial definition. No mixed shifts.
"""

import argparse
import json
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from probe_proofs import (
    MUL, ONE, Lift, Writer, balanced, lookup, plus, term, times, weighted,
)


def phase(x):
    return plus(ONE, times({(): 3}, x))


def tori(m):
    for x, y in product(range(m), repeat=2):
        for i, (a, b) in enumerate(((x+1, y), (x, y+1), (x+3*y, y), (x, y+3*x))):
            head = (a % m, b % m)
            if (x, y) != head:
                yield (x, y), head, i


def blocks(m, p):
    def group(u):
        return tuple(j % p for j in u)

    vertices = list(product(range(m), repeat=2))
    t = m*m // (p*p)
    assert set(Counter(map(group, vertices)).values()) == {t}
    directed = list(tori(m))
    assert max(Counter(v for u, w, i in directed for v in (u, w)).values()) <= 8
    groups = defaultdict(list)
    # Check the class equation also on a planted balanced, nonconstant flow.
    charges, incident = Counter(), Counter()
    for j, (u, v, i) in enumerate(directed):
        residue = (i*i + j + u[0]*v[1]) % 3
        charges[u] += residue
        charges[v] -= residue
        a, b = group(u), group(v)
        if a != b:
            groups[a, b, i].append((u, v, residue))
    expected = {(u, v, i) for u, v, i in tori(p)}
    assert set(groups) == expected
    assert len(groups) <= 4*p*p
    ends = []
    for a, b, i in sorted(groups):
        block = groups[a, b, i]
        assert len(block) == len({u for u, _, _ in block}) == len({v for _, v, _ in block}) == t
        flow = sum(row[2] for row in block)
        incident[a] += flow
        incident[b] -= flow
        ends.append((a[0]*p+a[1], b[0]*p+b[1]))
    for u in vertices:
        incident[group(u)] -= charges[u]
    assert all(v % 3 == 0 for v in incident.values())
    assert sum(charges.values()) == 0
    return ends


def smallest_cut(m):
    # Both orientations and parallel edges count separately.
    n = m*m
    edges = [(1 << (x*m+y), 1 << (a*m+b)) for (x, y), (a, b), _ in tori(m)]
    return min(sum(bool(mask & u) != bool(mask & v) for u, v in edges)
               / mask.bit_count()
               for mask in range(1, 1 << n) if mask.bit_count() <= n//2)


def quotient_axioms(p, balanced_case=False):
    # Construct the signed incidence rows directly on quotient coordinates,
    # independently of the large graph and the generator of the proof.
    ids = []
    for x, y in product(range(p), repeat=2):
        for i, (dx, dy) in enumerate(((1, 0), (0, 1), (3*y, 0), (0, 3*x))):
            u = x*p+y
            v = ((x+dx) % p)*p + (y+dy) % p
            if u != v:
                ids.append((u, v, i))
    exps = [[] for _ in range(p*p)]
    for j, (u, v, _) in enumerate(sorted(ids), 1):
        exps[u].append(j)
        exps[v].extend([j, j])
    axioms = [plus({tuple(sorted(w)): 1}, {(): 1 if i or balanced_case else 2})
              for i, w in enumerate(exps)]
    axioms += [{(j, j, j): 1, (): 1} for j in range(1, len(ids)+1)]
    return axioms, len(ids)


def quotient_ops(p, ends):
    # Block = linear combination of earlier lines multiplied by words.
    count = p*p + len(ends)
    ops = []
    acc = 0
    for v in range(1, p*p):
        w = [j for j, (a, b) in enumerate(ends, 1)
             for _ in range((a == v)+2*(b == v))]
        ops.append([(acc, 1, w), (v, 2, ())])
        acc = count + len(ops)-1
    for j in range(1, len(ends)+1):
        word = [i for i in range(j+1, len(ends)+1) for _ in range(3)]
        ops.append([(acc, 1, ()), (p*p+j-1, 1, word)])
        acc = count + len(ops)-1
    ops.append([(acc, 2, ())])
    return ops


# The toy graph is a path 2--0--1--3. The partition into {0,1},{2,3}
# has one internal edge and two crossing edges in one matching.
ARCS = [(0, 2), (1, 3), (0, 1)]


def path_lift(balanced_case=False):
    f = Lift(4, ARCS, 0 if balanced_case else 1)
    # Keep exactly the clauses and bit axioms, discard all Note 30 names.
    del f.init[min(f.shift_id.values()):]
    f.shifts.clear()
    f.defs.clear()
    f.shift_id.clear()
    return f


def path_axioms(balanced_case):
    f = path_lift(balanced_case)
    rhs = ONE
    for e in range(2):
        for j in (1, 2):
            a, b, c = f.occ[3*e+1+j][0]
            x = plus(term(b), times(term(a), plus(term(b), term(c))))
            value = plus(ONE, times({(): 3}, x))
            for _ in range(j):
                rhs = times(rhs, value)
    return f.init + [plus(term(f.bits+1), rhs)], f.bits


def path_ops():
    f = path_lift()
    y = f.bits+1
    # Positive virtual IDs in this calculation stand for selected expressions.
    selected = {i: lookup(chain[0]) for i, chain in f.occ.items()}
    expand_cache = {}

    def expand(word):
        if word not in expand_cache:
            expand_cache[word] = times(*(selected[i] for i in word))
        return expand_cache[word]

    factors = [3*e+1+j for e in range(2) for j in (1, 2) for _ in range(j)]
    h = times(*(phase(term(i)) for i in factors))
    rhs = plus(*(times({(): a}, expand(m)) for m, a in h.items()))
    definition = len(f.init)
    f.init.append(plus(term(y), rhs))
    w = Writer(f)
    clauses = {k: w.clause(k) for k in f.src}
    boolean = {i: w.local(plus(x, times(x, x)), ()) for i, x in selected.items()}
    complete = {}
    for e in range(3):
        # At-least-one plus all three pair bans and a triple gives 1+sum x.
        op = weighted(clauses["some", 3, e])
        for i, j in ((0, 1), (0, 2), (1, 2)):
            op += weighted(clauses["pair", 3, e, i, j])
        op += weighted(clauses["pair", 3, e, 0, 1], selected[3*e+3])
        complete[e] = w.issue(op)

    def class_row(edges, vertices, incoming):
        op = weighted(definition, plus(term(y), rhs) if incoming else ONE)
        # Interpolate every monomial on the local one-hot edge tuples.
        poly = plus(times(h, h) if incoming else h, {(): 2 if incoming else 1})
        rows = defaultdict(int)
        for word, scalar in poly.items():
            xs = list(word)
            while len(xs) != len(set(xs)):
                i = next(i for i in xs if xs.count(i) > 1)
                xs.remove(i)
                ctx = xs.copy()
                ctx.remove(i)
                op += weighted(boolean[i], times({(): scalar}, expand(tuple(ctx))))
            fixed = {}
            for i in xs:
                e, j = divmod(i-1, 3)
                if e in fixed:
                    ctx = tuple(k for k in xs if k not in (i, 3*e+1+fixed[e]))
                    op += weighted(clauses["pair", 3, e, fixed[e], j],
                                   times({(): scalar}, expand(ctx)))
                    break
                fixed[e] = j
            else:
                def fill(t):
                    if t == len(edges):
                        rows[tuple(fixed[e] for e in edges)] ^= scalar
                    elif edges[t] in fixed:
                        fill(t+1)
                    else:
                        ctx = tuple(3*e+1+j for e, j in fixed.items())
                        op.extend(weighted(complete[edges[t]], times({(): scalar}, expand(ctx))))
                        for j in range(3):
                            fixed[edges[t]] = j
                            fill(t+1)
                        del fixed[edges[t]]
                fill(0)
        for ds, scalar in rows.items():
            if not scalar:
                continue
            for v in vertices:
                key = ("forbid", 3, v, tuple(j for e, j in zip(edges, ds) if v in ARCS[e]))
                if key in clauses:
                    rest = tuple(3*e+1+j for e, j in zip(edges, ds) if v not in ARCS[e])
                    op += weighted(clauses[key], times({(): scalar}, expand(rest)))
                    break
            else:
                raise AssertionError("no violated local star")
        return w.issue(op)

    a = class_row((0, 1, 2), (0, 1), False)
    b = class_row((0, 1), (2, 3), True)
    # Derive the cube law by replacing Y and telescoping the six factors.
    op = weighted(definition, plus(times(term(y), term(y)), times(term(y), rhs), times(rhs, rhs)))
    prefix = ONE
    for i in factors:
        value = phase(selected[i])
        cube = times(value, value, value)
        op += weighted(w.local(plus(cube, ONE), ()), prefix)
        prefix = times(prefix, cube)
    c = w.issue(op)
    w.issue([(a, 2, (y, y)), (b, 2, ()), (c, 2, ())])
    return w.ops


def replay(doc, balanced_case=False):
    mode, p, ops = doc
    if mode == "quotient":
        assert type(p) is int and p >= 1 and p & (p-1) == 0
        lines, count = quotient_axioms(p, balanced_case)
        alphabet = set(range(1, count+1))
    else:
        assert mode == "path" and p == 0
        lines, bits = path_axioms(balanced_case)
        alphabet = set(range(-bits, bits+2)) - {0}
    steps = 0
    for op in ops:
        out = defaultdict(int)
        assert op
        for line, scalar, word in op:
            assert type(line) is int and 0 <= line < len(lines)
            assert type(scalar) is int and 1 <= scalar <= 3
            assert all(type(i) is int and i in alphabet for i in word)
            steps += len(word)
            for u, a in lines[line].items():
                out[tuple(sorted((*u, *word)))] ^= MUL[a][scalar]
        lines.append({u: a for u, a in out.items() if a})
    assert lines[-1] == ONE
    return len(ops), steps


def check(doc, folder):
    mode, p, ops = doc
    size = replay(doc)
    print(mode, p, "blocks, single-variable multiplications", size)
    if folder:
        (folder / f"{mode}{p}.json").write_text(json.dumps(doc) + "\n")
    bad = [mode, p, ops[:-1] + [[(i, MUL[2][c], w) for i, c, w in ops[-1]]]]
    for data, sat in ((doc, True), (bad, False)):
        try:
            replay(data, sat)
        except AssertionError:
            continue
        raise AssertionError("incorrect proof accepted")


def test(folder):
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    for m in (2, 4):
        print(f"m={m} minimum expansion={smallest_cut(m)}")
    budgets = scales = 0
    for h in range(1, 7):
        m = 1 << h
        for i in range(h+1):
            p = 1 << i
            arcs = blocks(m, p)
            scales += 1
            if m == 16:
                check(["quotient", p, quotient_ops(p, arcs)], folder)
        for k in range(m*m+1):
            p = 1
            while 16*p*p <= k:
                p *= 2
            assert m % p == 0 and k+1 <= 16*p*p and (p == 1 or 4*p*p <= k)
            budgets += 1
    print(f"{scales} quotient checks, {budgets} budgets")
    balanced(4, ARCS)
    check(["path", 0, path_ops()], folder)
    print("altered conclusions and zero-charge controls rejected")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--export", type=Path)
    group.add_argument("--verify", nargs="+", type=Path)
    args = parser.parse_args()
    if args.verify:
        for path in args.verify:
            print(path, replay(json.loads(path.read_text())))
    else:
        test(args.export)
