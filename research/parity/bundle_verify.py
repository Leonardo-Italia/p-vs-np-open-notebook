"""Independent reader for Note 31's path0.json, with no project imports.

A monomial is an integer with one digit per formal variable. Each digit
stores an exponent. A preliminary degree bound prevents carries.
"""

from collections import defaultdict
from functools import reduce
from itertools import combinations, product
import json
from pathlib import Path
import sys


def source(balanced):
    for e in range(3):
        triple = tuple(range(3*e+1, 3*e+4))
        yield triple
        for a, b in combinations(triple, 2):
            yield (-a, -b)
    # The internal edge is positive at vertex 0 and negative at 1.
    for i, j in product(range(3), repeat=2):
        if (i+j) % 3:
            yield (-1-i, -7-j)
    for i, j in product(range(3), repeat=2):
        if (i-j) % 3:
            yield (-4-i, -7-j)
    yield (-2,)
    yield (-3,)
    yield (-5,) if balanced else (-4,)
    yield (-6,) if balanced else (-5,)


def lift(balanced):
    cnf, ids = [], defaultdict(list)
    n = 0
    for clause in source(balanced):
        a = n+1
        n += 1+2*len(clause)
        for i, x in enumerate(clause):
            ids[abs(x)].append((a, a+2*i+1))
        for t in (0, 1):
            values = [(a+2*i+1+t)*(1 if x > 0 else -1) for i, x in enumerate(clause)]
            output = values[0]
            for right in values[1:]:
                n += 1
                cnf.extend(((n, -output), (n, -right), (-n, output, right)))
                output = n
            cnf.append((a*(-1)**t, output))
    for src in range(1, 10):
        chain = ids[src]
        for (a, x), (b, y) in zip(chain, chain[1:]):
            for i, j in product((0, 1), repeat=2):
                n += 1
                p, q = (-a, a)[i], (-b, b)[j]
                cnf.extend(((-n, p), (-n, q), (n, -p, -q),
                            (-n, -x-i, y+j), (-n, -y-j, x+i)))
    return cnf, n, ids


def product4(a, b):
    # Polynomial multiplication and division by t^2+t+1.
    v = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return v ^ (7 if v >= 4 else 0)


def replay(ops, balanced=False, tamper=False):
    cnf, n, ids = lift(balanced)
    # Two selected values per edge, of degree two, one squared.
    degrees = [len(c) for c in cnf] + [1, 2]*n + [12]
    for block in ops:
        assert block and all(type(i) is int and 0 <= i < len(degrees)
                             and type(c) is int and 0 < c < 4 for i, c, w in block)
        degrees.append(max(degrees[i]+len(w) for i, c, w in block))
    width = max(degrees).bit_length()
    label = {x: 1 << (width*(x+n)) for x in range(-n, n+2) if x}
    y = label[n+1]
    lines = [{sum(label[-x] for x in c): 1} for c in cnf]
    for x in range(1, n+1):
        lines.extend(({label[x]: 1, label[-x]: 1, 0: 1}, {label[x]*2: 1, label[x]: 1}))
    factors = []
    for src in (2, 3, 5, 6):
        a, u = ids[src][0]
        j = 2 if src % 3 == 0 else 1
        # Square the second phase by Frobenius.
        words = (label[u], label[a]+label[u], label[a]+label[u+1])
        factors.append([(0, 1)]+[(j*k, 3 if j == 1 else 2) for k in words])
    rhs = defaultdict(int)
    for chosen in product(*factors):
        rhs[sum(m for m, c in chosen)] ^= reduce(product4, (c for m, c in chosen), 1)
    if tamper:
        rhs[0] ^= 1
    lines.append({y: 1, **rhs})
    for block in ops:
        row = defaultdict(int)
        for i, c, w in block:
            assert all(type(x) is int and x in label for x in w)
            t = sum(label[x] for x in w)
            for m, u in lines[i].items():
                row[t+m] ^= product4(c, u)
        lines.append({m: v for m, v in row.items() if v})
    if not balanced and not tamper:
        assert lines[-1] == {0: 1}
        assert {y: 1, 0: 1} in lines and {2*y: 1, 0: 2} in lines and {3*y: 1, 0: 1} in lines
        print("bits, clauses, terms, blocks, degree cap", n, len(cnf), len(rhs), len(ops), max(degrees))
    else:
        assert lines[-1] != {0: 1}
        print("control rejected", "zero charge" if balanced else "changed definition")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    name, p, ops = json.loads(Path(sys.argv[1]).read_text())
    assert name == "path" and p == 0
    replay(ops)
    replay(ops, balanced=True)
    replay(ops, tamper=True)
