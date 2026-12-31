"""Note 36. Small cases for output scopes, products and upper bounds."""

from collections import Counter
from itertools import combinations, product
from random import Random

from selector_checks import choose, paths, top


def forced_path(h):
    # Number outputs by preorder of a balanced elimination forest.
    n = (1 << h)-1
    parents, pos = [], []

    def split(lo, hi, parent):
        if lo == hi:
            return
        i = len(pos)
        pos.append((lo+hi)//2)
        parents.append(parent)
        split(lo, pos[i], i)
        split(pos[i]+1, hi, i)

    split(0, n, -1)
    scopes = paths(parents)
    assert max(map(len, scopes)) == h
    rows = [{a: [] for a in product(range(2), repeat=len(q))} for q in scopes]
    full = (1 << (1 << n))-1
    for j in range(n):
        node = pos.index(j)
        prev = pos.index(j-1) if j else None
        owner = node if not j or prev in scopes[node] else prev
        q = scopes[owner]
        assert node in q and (not j or prev in q)
        x = sum(1 << i for i in range(1 << n) if i >> j & 1)
        for a in rows[owner]:
            expected = x if not j or a[q.index(prev)] else 0
            rows[owner][a].append(expected ^ (full if a[q.index(node)] else 0))
    bad, y = choose(n, parents, rows)
    assert bad == 0
    for j in range(n):
        v = y[pos.index(j)]
        assert top(n, v)[0] == j+1
        for x in range(1 << n):
            assert (v >> x & 1) == int((x+1) % (1 << (j+1)) == 0)
    print(f"height {h}, path {n}, last degree {top(n, y[pos.index(n-1)])[0]}")


def prefix():
    # The eight clauses forbidding the eight rows of a three-bit cube.
    # Check all declared identities and replay the proof in a FORMAL
    # ring. Each polynomial is its set of monomials with coefficient 1.
    rows = list(product(range(2), repeat=3))
    violations = [tuple(f"x{i}_{bit}" for i, bit in enumerate(a)) for a in rows]
    gates = [f"y{i}" for i in range(8)]
    one = {()}
    equations = []
    previous = one
    for y, v in zip(gates, violations):
        shifted = tuple(sorted(next(iter(previous))+v))
        equations.append({(y,)} ^ previous ^ {shifted})
        previous = {(y,)}
    equations.append(previous)
    for a in rows:
        values = {f"x{i}_{b}": int(b == z) for i, z in enumerate(a) for b in range(2)}
        good = 1
        for y, row in zip(gates, rows):
            good *= int(row != a)
            values[y] = good
        for eq in equations:
            assert sum(all(values[f] for f in mon) for mon in eq) % 2 == 0
    edges = set()
    for eq in equations:
        used = sorted(set(gates).intersection(f for mon in eq for f in mon))
        edges.update(combinations(used, 2))
    assert edges == set(zip(gates, gates[1:]))
    derived = set()
    for i, v in enumerate(violations):
        monomial = v if not i else tuple(sorted(v+(gates[i-1],)))
        derived ^= equations[i] ^ {monomial}
        assert derived == one | {(gates[i],)}
    assert derived ^ equations[-1] == one
    print("8 prefix outputs, 7 graph edges, formal conclusion 1")


# F4 entries in the basis (1, omega).
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def field_products():
    # Compare two orders reaching one product. Directly constrain the
    # graph of formal products and enumerate all auxiliary values.
    checked = 0
    for a, b in product(range(4), repeat=2):
        paths_ab = []
        for aa, ab, aab in product(range(4), repeat=3):
            if (aa == MUL[a][a] and ab == MUL[a][b]
                    and aab == MUL[aa][b] and aab == MUL[ab][a]):
                paths_ab.append((aa, ab, aab))
            checked += 1
        assert paths_ab == [(MUL[a][a], MUL[a][b], MUL[a][MUL[a][b]])]
        assert MUL[MUL[a][a]][MUL[a][a]] == a
    print(f"{checked} field assignments for the two orders of a^2 b")


def network(length):
    # A basic input is a negative integer. Nonnegative integers
    # identify extra outputs. Each new circuit has private gates.
    gates, bags = [], []

    def gate(op, *args):
        gates.append((op, args))
        return len(gates)-1

    state = [gate(int(i == 0)) for i in range(3)]
    for j in range(length):
        start = len(gates)
        b = [-1-3*j-i for i in range(3)]
        sign = 1 if j % 2 == 0 else -1
        new = []
        for r in range(3):
            terms = [gate("and", b[i], state[(r-sign*i) % 3]) for i in range(3)]
            new.append(gate("or", terms[0], gate("or", *terms[1:])))
        bags.append(set(state).union(range(start, len(gates))))
        state = new

    neighbors = [set() for _ in gates]
    for v, (_, args) in enumerate(gates):
        scope = {v} | {i for i in args if i >= 0}
        assert any(scope <= bag for bag in bags)
        for a, b in combinations(scope, 2):
            neighbors[a].add(b)
            neighbors[b].add(a)
        places = [i for i, bag in enumerate(bags) if v in bag]
        assert places and max(places)-min(places)+1 == len(places) <= 2
    assert max(map(len, bags)) == 18

    def run(start, data, signs):
        # Also test either sign by reversing the residue of an input.
        bits = [int(i == start) for i in range(3)]
        raw = {}
        for j, (digit, s) in enumerate(zip(data, signs)):
            digit = digit*s*(1 if j % 2 == 0 else -1) % 3
            for i in range(3):
                raw[-1-3*j-i] = int(i == digit)
        for op, args in gates[3:3+15*len(data)]:
            v, w = [raw[a] if a < 0 else bits[a] for a in args]
            bits.append(v & w if op == "and" else v | w)
        end = [bits[i] for i in range(len(bits)-11, len(bits), 5)]
        assert sum(end) == 1
        return end.index(1)

    swaps = 0
    for z, a, b, s, t in product(range(3), range(3), range(3), (-1, 1), (-1, 1)):
        left = run(z, [a, b], [s, t])
        right = run(z, [b, a], [t, s])
        assert left == right == (z+s*a+t*b) % 3
        swaps += 1
    print(f"{len(gates)} extra bits, bag size 18, maximum degree "
          f"{max(map(len, neighbors))}, {swaps} signed swaps")


def predictions():
    rng = Random(3605)
    for d, m in ((1, 3), (2, 2), (3, 2)):
        v = (d+2)*m
        inputs = range(1 << v)
        lower = [j for j in inputs if j.bit_count() <= d]
        mon = {j: sum(1 << x for x in inputs if x & j == j) for j in lower}
        declared, default = [], []
        for i in range(m):
            start = i*(d+2)
            mask = ((1 << (d+1))-1) << (start+1)
            u = mon[1 << start]
            default.append(u)
            declared.append(u ^ sum(1 << x for x in inputs if x & mask == mask))
            assert (declared[-1] ^ u) & ~mon[1 << (start+1)] == 0

        def histogram(tables):
            return Counter(tuple(f >> x & 1 for f in tables) for x in inputs)

        assert set(histogram(declared).values()) == {1 << (v-m)}
        limit = (2*((1 << (d+1))-1))**m
        for trial in range(41):
            predictors = default.copy()
            if trial:
                for i in range(m):
                    for j in lower:
                        if rng.randrange(2):
                            predictors[i] ^= mon[j]
            err = histogram([f ^ g for f, g in zip(declared, predictors)])
            assert max(err.values()) <= limit
            if not trial:
                assert err[(0,)*m] == limit
        print(f"degree {d}, {v} bits, 41 prediction families, maximum bound {limit}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for height in (1, 2, 3):
        forced_path(height)
    prefix()
    field_products()
    network(32)
    predictions()
