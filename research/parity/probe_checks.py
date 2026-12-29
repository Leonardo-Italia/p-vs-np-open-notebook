"""Finite tensor tests for Note 30. Standard library, Python >= 3.10.

Represent a vector over F4 by two bit strings, one per coefficient
in 1,omega. Dependent probes can be discarded during elimination.
"""

from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
from collections import Counter


def mult(v, a):
    x, y = v
    return ((0, 0), (x, y), (y, x ^ y), (x ^ y, x))[a]


def packed(row):
    x = sum((a & 1) << i for i, a in enumerate(row))
    y = sum((a >> 1) << i for i, a in enumerate(row))
    return x, y


def insert(basis, v, extend=True):
    x, y = v
    while x | y:
        i = (x | y).bit_length() - 1
        a = (x >> i) + 2*(y >> i)
        if i not in basis:
            if extend:
                basis[i] = mult((x, y), (0, 1, 3, 2)[a])
            return True
        p, q = mult(basis[i], a)
        x ^= p
        y ^= q
    return False


# All nonzero local tables with first entry 1 and no zeros.
# The projective dual points are (j,1), and (1,0) encoded by 4.
LABELS = (1, 2, 3)
PAIRS = list(combinations(LABELS, 2))


def probe(word):
    x, y, d = 1, 0, 1
    for j in word:
        if j != 4:
            lo, hi = mult((x, y), j)
            x, y = lo | (x << d), hi | (y << d)
        d *= 2
    return x, y


def robust(word, r):
    return all(word.count(a)+word.count(b) >= r for a, b in PAIRS)


def compatible(word, c):
    return all(word.count(b) > 1 for b in LABELS if b != c)


def orbit_span(reps):
    # The span of all site permutations. Retain independent original
    # tensors and close their span under adjacent transpositions.
    basis = {}
    todo = list(reps)
    while todo:
        word = todo.pop()
        if insert(basis, probe(word)):
            for j in range(len(word)-1):
                if word[j] != word[j+1]:
                    todo.append(word[:j]+(word[j+1], word[j])+word[j+2:])
    return basis


def spaces(n, r):
    reps = [w for w in combinations_with_replacement(range(5), n) if robust(w, r)]
    count = sum(factorial(n)//prod(factorial(k) for k in Counter(w).values())
                for w in reps)
    local = {c: orbit_span(w for w in reps if compatible(w, c)) for c in LABELS}
    return count, orbit_span(reps), local


def restoration(n, r):
    # Three constant words on n free cells. All pairs are far.
    # All choices of the replaced local functional, modulo site permutations.
    count, full, local = spaces(n, r)
    assert len(full) == 2**n
    cases = failed = damaged = 0
    for first in range(5):
        for tail in combinations_with_replacement(range(5), n-1):
            old = (first, *tail)
            if not robust(old, r):
                continue
            for c in LABELS:
                if old.count(c) > 1:
                    continue
                for new in range(5):
                    word = (new, *tail)
                    damaged += int(not robust(word, r))
                    cases += 1
                    failed += int(insert(local[c], probe(word), False))
    assert cases and damaged
    print(f"n={n} r={r} robust={count} span={len(full)}"
          f" compatible={[len(b) for b in local.values()]} changes={cases}"
          f" lost robustness={damaged} outside span={failed}")
    return failed


def adaptive():
    # Try all possible forbidden subspaces in a two-dimensional
    # local factor via all ranks 1 and 2 of the partial contraction.
    vectors = [(j, 1) for j in range(4)] + [(1, 0)]

    def nonzero(a, b):
        # Dot product in F4 by multiplying the two entries of b
        # and summing their constant and omega coefficients.
        p, q = mult(packed([b[0]]), a[0])
        x, y = mult(packed([b[1]]), a[1])
        return (p ^ x, q ^ y) != (0, 0)

    trials = list(product(range(4), repeat=2))
    checks = 0
    for s in vectors + [None]:
        good = [l for l in trials if nonzero(l, s)] if s else trials[1:]
        for v, w in combinations(vectors, 2):
            hits = sum(not nonzero(l, v) or not nonzero(l, w) for l in good)
            assert hits*16 >= 3*len(good)
            checks += 1
    print(f"adaptive local cases={checks}")


def restriction():
    # Exact small probability calculations. Bounds in the proof refer
    # to the large-size regime, not the small restoration tests above.
    for n in (16, 32, 64):
        for doubles in range(n+1):
            # One designated difference in each of n clauses, with
            # a second differing cell in 'doubles' of those clauses.
            # Count (address, release coin) outcomes with i differences free.
            counts = [1]
            for j in range(n):
                wins = 2 if j < doubles else 1
                counts = [(4-wins)*x + wins*y for x, y in
                          zip(counts+[0], [0]+counts)]
            assert sum(counts) == 4**n
            tail = sum(counts[:n//8])
            assert tail <= sum(comb(n, i)*3**(n-i) for i in range(n//8))
    print("selection and release counts verified")


def rank_barrier():
    # Flatten the product of k addressed phases across addresses vs data.
    # The input in one cell is pinned to 0. The other input is free.
    for k in range(1, 9):
        basis = {}
        for address in range(1 << k):
            row = [(1, 2, 3)[(address & data).bit_count() % 3]
                   for data in range(1 << k)]
            insert(basis, packed(row))
        assert len(basis) == 2**k
    print("addressed phase ranks 2 through 256 verified")


def selector_phases():
    # Compute the second selector from Note 13's seven exact-one triples.
    table = {}
    for inputs in product(range(2), repeat=3):
        valid = []
        for private in product(range(2), repeat=9):
            u, slack = private[:3], private[3:6]
            if sum(u) != 1 or any(u[i]+slack[i] != inputs[i] for i in range(3)):
                continue
            earlier = [(1, 0), (2, 0), (2, 1)]
            if all(u[i]+inputs[j]+w == 1 for (i, j), w in zip(earlier, private[6:])):
                valid.append(u[1])
        assert len(valid) == int(any(inputs))
        table[inputs] = valid[0] if valid else None

    accepted = checked = 0
    for a, b, x, y, z, t in product(range(2), repeat=6):
        u, v = (x, y), (z, t)
        # Exponent of the shorter product in Section 7, modulo three.
        assert (2*(a ^ x) + 2*x + (a ^ y) + 2*y) % 3 == u[a]
        sides = ([], [])
        for i, j in product(range(2), repeat=2):
            g = int(a == i and b == j)
            sides[0].append(table[1-g, 1-u[i], v[j]])
            sides[1].append(table[1-g, 1-v[j], u[i]])
        assert (None not in sides[0]+sides[1]) == (u[a] == v[b])
        if u[a] == v[b]:
            accepted += 1
            for side in sides:
                for flips in product(range(2), repeat=4):
                    # Read the signed representatives using p(1-x)=omega p(x)^2.
                    read = [1+2*(s ^ f) if f else s for s, f in zip(side, flips)]
                    assert (1+2*sum(read)) % 3 == u[a]
                    checked += 1
    assert (accepted, checked) == (32, 1024)
    print(f"64 consistency inputs, {accepted} admitted, {checked} signed phase checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    adaptive()
    restriction()
    rank_barrier()
    selector_phases()
    assert restoration(8, 4) == 0
    assert restoration(8, 3) > 0  # insufficient slack
