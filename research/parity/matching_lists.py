"""Note 34, Section 6. Exhaustive small graphs and direct F4 ranks."""

from itertools import combinations, product
from random import Random

from probe_checks import insert, packed

PHASE = (1, 2, 3)  # 1, omega, omega^2 in the basis (1, omega)
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def phase(l, s, left, right, power=1):
    exponent = sum(((left >> i) & 1) * ((right >> ((i+s) % l)) & 1)
                   for i in range(l))
    return PHASE[power*exponent % 3]


def expansion(l, s, left, right, power):
    # Evaluate all paths as polynomials with unary guards.
    assert l & (l-1) == 0
    out = 0
    for t in range(l):
        term = 1
        for bit in range(l.bit_length()-1):
            term *= int(((s ^ t) >> bit) & 1 == 0)
        for i in range(l):
            pair = int(bool(left & (1 << i)) and bool(right & (1 << ((i+t) % l))))
            term = MUL[term][PHASE[(pair*power) % 3]]
        out ^= term
    return out


def check_graph(l, edges):
    adj = [set() for _ in range(2*l)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    delta = max(map(len, adj))
    matchings = [[(i, l+(i+s) % l) for i in range(l)] for s in range(l)]
    overlap = [sum(v in adj[u] for u, v in matching) for matching in matchings]
    s = min(range(l), key=overlap.__getitem__)
    assert overlap[s] <= delta
    pairs = []
    endpoints = set()
    for u, v in matchings[s]:
        if v not in adj[u] and not (adj[u] | adj[v]) & endpoints:
            pairs.append((u, v))
            endpoints.update([u, v])
    assert len(pairs)*(2*delta+1) >= l-delta
    assert all(v not in adj[u] for u, v in combinations(endpoints, 2))
    return s, tuple(pairs)


def check_rank(l, s, pairs):
    # No Kronecker or matching rank formula used in this computation.
    r = len(pairs)
    rows = range(1 << r)
    left = [sum((1 << u) for i, (u, _) in enumerate(pairs) if x >> i & 1)
            for x in rows]
    right = [sum((1 << (v-l)) for i, (_, v) in enumerate(pairs) if x >> i & 1)
             for x in rows]
    basis = {}
    for x in left:
        insert(basis, packed([phase(l, s, x, y) for y in right]))
    assert len(basis) == 2**r


def main():
    evaluations = 0
    for l in (1, 2, 4):
        for s, x, y, j in product(range(l), range(1 << l), range(1 << l), range(6)):
            assert phase(l, s, x, y, j) == expansion(l, s, x, y, j)
            evaluations += 1
    print(f"{evaluations} matching expansions including powers 0 through 5")
    ranks = set()
    graphs = 0
    # The greedy inequality works also at non-power-of-two lengths.
    # Here we test the list endpoints after fixing a valid choice of shift.
    for l in (1, 2, 3):
        edges = list(combinations(range(2*l), 2))
        for mask in range(1 << len(edges)):
            subset = [e for i, e in enumerate(edges) if mask >> i & 1]
            ranks.add((l, *check_graph(l, subset)))
            graphs += 1
    print(f"{graphs} exhaustive endpoint graphs on 2, 4, 6 vertices")
    rng = Random(3406)
    for l in (4, 8):
        edges = list(combinations(range(2*l), 2))
        for k in range(201):
            subset = rng.sample(edges, k % (len(edges)+1))
            ranks.add((l, *check_graph(l, subset)))
    for args in sorted(ranks):
        check_rank(*args)
    assert max(len(pairs) for _, _, pairs in ranks) == 8
    print(f"402 additional graphs, {len(ranks)} direct ranks through 256 by 256")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
