"""Independent reader of Note 29 JSON proofs. Python 3.10+.

Monomials are products of primes, one prime per signed ID.
Arithmetic is exact in the ordinary integer polynomial ring.
For small test cases, not intended for untrusted or enormous inputs.
"""

from collections import defaultdict
from itertools import groupby, product
from math import prod
from pathlib import Path
import json
import sys


def primes(count):
    x = 2
    while count:
        d = 2
        while d*d <= x and x % d:
            d += 1
        if d*d > x:
            yield x
            count -= 1
        x += 1


def check(path):
    h, R, t, doc = json.loads(Path(path).read_text())
    assert type(h) is type(R) is type(t) is int and 1 <= t <= h and R >= 2
    n = (h+1)*(h+2)//2
    internal = n-h-1
    nv = n*(3*R+1) + 4*internal*R**3
    nc = n*(5*R+2) + (h+2)*R + 13*internal*R**3
    gen = primes(2*nv)
    ids = {x: next(gen) for i in range(1, nv+1) for x in (i, -i)}

    def mono(xs):
        return prod(ids[x] for x in xs)

    # Direct offsets, no row/queue indexing shared with the generator.
    def p(v, j):
        return v*(3*R+1)+1+j

    def a(v, j):
        return p(v, R+1+j)

    def b(v, j):
        return p(v, 2*R+1+j)

    data = set()
    axioms = set()

    def forbid(*xs):
        axioms.add(mono(xs))

    def gate(x, y, z):
        forbid(-x, z)
        forbid(-y, z)
        forbid(x, y, -z)

    for v in range(n):
        forbid(p(v, 0))
        forbid(-p(v, R))
        for j in range(R):
            l, k, r = p(v, j), a(v, j), p(v, j+1)
            forbid(-l, -k, r)
            forbid(-l, k, -r)
            forbid(l, -k, -r)
            forbid(l, k, -r)
            forbid(l, k, r)
            data.add(b(v, j))
            if v <= h:
                forbid(k, -b(v, j))
            elif v == n-1:
                forbid(k, b(v, j))
    fresh = n*(3*R+1)
    for i in range(1, h+1):
        for v in range(n-(h-i+1)*(h-i+2)//2, n-(h-i)*(h-i+1)//2):
            l = v-(h-i+2)
            for x, y, z in product(range(R), repeat=3):
                fresh += 4
                gate(a(l, x), a(l+1, y), fresh-3)
                gate(fresh-3, a(v, z), fresh-2)
                gate(b(l, x), b(l+1, y), fresh-1)
                gate(fresh-1, -b(v, z), fresh)
                data.update([fresh-1, fresh])
                forbid(fresh-2, fresh)
    assert fresh == nv and len(axioms) == nc

    done, paths = {}, {}
    terms = steps = 0
    for v, rhs in doc:
        assert type(v) is int and 0 <= v < n and v not in done
        line = defaultdict(int)
        words = set()
        for (kind, *args), factors, c in rhs:
            assert type(c) is int and c
            assert all(type(x) is int for x in args + factors)
            heads = {""}
            terms += 1
            if kind == "q":
                q = mono(args)
                assert q in axioms
                deltas = {q: 1}
            elif kind == "c":
                x, = args
                assert x > 0
                deltas = {ids[x]: 1, ids[-x]: 1, 1: -1}
            else:
                assert kind == "e"
                w, = args
                deltas = done[w]
                heads = paths[w]
            factor = mono(factors)
            suffix = "".join("B" if abs(x) in data else "A" for x in factors)
            steps += len(suffix)
            for head in heads:
                words.add("".join(k for k, _ in groupby(head+suffix)))
            for mon, cc in deltas.items():
                line[mon*factor] += c*cc
        normalized = {k: c for k, c in line.items() if c}
        expected = {mono([a(v, j), -b(v, j)]): 1 for j in range(R)}
        assert normalized == (expected if v < n-1 else {1: 1})
        done[v] = normalized
        paths[v] = words
    assert doc[-1][0] == n-1 and max(map(len, paths[n-1])) - 1 <= t
    print(f"h={h} R={R} budget={t} variables={nv} clauses={nc} terms={terms}"
          f" multiplications={steps} words={sorted(paths[n-1])}")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) < 2:
        raise SystemExit("Run python3 turn_verify.py FILE.json ... without -O")
    for filename in sys.argv[1:]:
        check(filename)
