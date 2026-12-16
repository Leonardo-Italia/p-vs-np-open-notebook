"""Exact residual solver for pair columns adjacent to at most two right rows."""
from fractions import Fraction
from itertools import count


def primes():
    found = []
    for n in count(2):
        if all(n % p for p in found if p*p <= n):
            found.append(n)
            yield n


def matrix(right_count, neighbors):
    labels = tuple(p for _, p in zip(neighbors, primes()))
    return [[(1 if j == ns[0] else p) if j in ns else 0
             for ns, p in zip(neighbors, labels, strict=True)]
            for j in range(right_count)]


def echelon(a, width):
    a = [list(map(Fraction, r)) for r in a]
    pivots = []
    for j in range(width):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        lead = a[k][j]
        a[k] = [x/lead for x in a[k]]
        for i, row in enumerate(a):
            if i != k and row[j]:
                c = row[j]
                a[i] = [x-c*y for x, y in zip(row, a[k], strict=True)]
        pivots.append(j)
    return a, pivots


def wedge_column(v, col):
    out = {}
    for mask, a in v.items():
        for j, b in enumerate(col):
            bit = 1 << j
            if b and not mask & bit:
                target = mask | bit
                sign = -1 if (mask >> (j+1)).bit_count() % 2 else 1
                out[target] = out.get(target, 0) + sign*a*b
    return {m: a for m, a in out.items() if a}


def solve(right_count, neighbors, triples, cap=3):
    """Return (SAT,witness), (UNSAT,None), or (UNKNOWN,None) outside scope/cap."""
    L = len(neighbors)
    R = right_count
    d = L-R
    if any(len(ns) > 2 for ns in neighbors):
        return "UNKNOWN", None
    if d < 0 or d % 3 or d//3 > len(triples):
        return "UNSAT", None
    if d > 3*cap:
        return "UNKNOWN", None
    return solve_matrix(R, neighbors, triples, matrix(R, neighbors))


def solve_matrix(R, neighbors, triples, a):
    """Trial on an explicit pair matrix; UNSAT here is specific to the matrix."""
    L = len(neighbors)
    d = L-R
    a, pivots = echelon(a, L)
    if len(pivots) != R:
        return "UNSAT", None
    free = sorted(set(range(L))-set(pivots))
    cols = [[Fraction(int(l == f)) for f in free] for l in range(L)]
    for i, l in enumerate(pivots):
        cols[l] = [-a[i][f] for f in free]
    basis = [({0: Fraction(1)}, ())]
    for _ in range(d//3):
        slots = {}
        for v, ids in basis:
            for j, t in enumerate(triples):
                product = v
                for l in t:
                    product = wedge_column(product, cols[l])
                reduced = dict(product)
                while reduced:
                    m = min(reduced)
                    c = reduced[m]
                    if m not in slots:
                        slots[m] = ({u: x/c for u, x in reduced.items()}, product, ids+(j,))
                        break
                    for u, y in slots[m][0].items():
                        new = reduced.get(u, 0)-c*y
                        if new:
                            reduced[u] = new
                        else:
                            reduced.pop(u, None)
        basis = [(orig, ids) for _, orig, ids in slots.values()]
        if not basis:
            return "UNSAT", None
    _, witness = basis[0]
    banned = {l for i in witness for l in triples[i]}
    assert len(banned) == d
    pair = [-1]*R
    g = [[r for r in neighbors[l]] for l in range(L)]
    for root in range(L):
        if root in banned:
            continue
        trail = {root: None}
        stack = [root]
        done = False
        while stack and not done:
            l = stack.pop()
            for r in g[l]:
                other = pair[r]
                if other < 0:
                    while True:
                        pair[r] = l
                        if trail[l] is None:
                            break
                        l, r = trail[l]
                    done = True
                    break
                if other not in trail:
                    stack.append(other)
                    trail[other] = l, r
        assert done
    assert len(set(pair)|banned) == L and all(r in neighbors[l] for r,l in enumerate(pair))
    return "SAT", (witness, tuple(pair))
