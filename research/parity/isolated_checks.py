"""Small independent checks of Sections 4-6 of Note 33. Python 3.10+."""

from itertools import product
from random import Random

# Field basis 1,w over F2.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)
SITES = range(4)
CUBE = list(product(range(4), repeat=4))
SCOPES = [(j,) for j in SITES] + [(0, 1), (1, 2), (2, 3)]
CLOSED = [{j for q in SCOPES if i in q for j in q} for i in SITES]


def table(factors, repair=False):
    out = {}
    for point in CUBE:
        value = 1
        for scope, f in factors:
            a = f[tuple(point[i] for i in scope)]
            value = MUL[value][1 if repair and a == 0 else a]
        out[point] = value
    return out


def essential(values):
    witness = {}
    for i in SITES:
        for pt in CUBE:
            base = pt[:i]+(0,)+pt[i+1:]
            if values[pt] != values[base]:
                witness[i] = pt
                break
    return witness


def quotient(a, b):
    return {x: MUL[a[x]][INV[b[x]]] for x in CUBE}


def factors(rng):
    terms = []
    for scope in SCOPES:
        f = {x: rng.choice((1, 2, 3)) for x in product(range(4), repeat=len(scope))}
        if rng.randrange(9) == 0:
            f[rng.choice(list(f))] = 0
        terms.append((scope, f))
    return terms


def bad(f):
    return {i for scope, values in f if 0 in values.values() for i in scope}


def projective(word):
    scale = next((INV[t] for t in word if t), 0)
    return tuple(MUL[scale][v] for v in word)


def check_terms():
    rng = Random(33)
    witnesses = projections = 0
    for _ in range(120):
        f, g = factors(rng), factors(rng)
        a, b = table(f), table(g)
        u, v = table(f, True), table(g, True)
        ratio = quotient(u, v)
        where = essential(ratio)
        assert set(essential(quotient(a, v))) <= set(where) | bad(f)
        # Assignment-indicator decompositions in Section 4 need no
        # cancellation-free representation of a ratio.
        for i in SITES:
            local = {}
            for x in CUBE:
                outside = tuple(x[j] if j != i else 0 for j in SITES)
                key = tuple(x[j] for j in sorted(CLOSED[i]))
                q = MUL[ratio[x]][INV[ratio[outside]]]
                assert local.setdefault(key, q) == q
            if i in where and i not in bad(f) | bad(g):
                near = CLOSED[i] - {i}
                fixed = {j: where[i][j] for j in near}
                rows = {}
                for x in CUBE:
                    if any(x[j] != val for j, val in fixed.items()):
                        continue
                    key = x[:i]+x[i+1:]
                    rows.setdefault(key, [[], []])
                    rows[key][0].append(a[x])
                    rows[key][1].append(b[x])
                for s, t in rows.values():
                    if any(s) and any(t):
                        assert projective(s) != projective(t)
                        witnesses += 1
        # 0 and 2 can be simultaneously free when 1 and 3 are fixed.
        for x1, x3 in product(range(4), repeat=2):
            cols = [projective([a[i, x1, j, x3] for i in SITES]) for j in SITES]
            assert len({c for c in cols if any(c)}) <= 1
            projections += 1
    assert witnesses
    print("term pairs, witnessing slices, two-free-site tests", 120, witnesses, projections)


def marks():
    # Two independent switches, p=4*(Delta+1). The site events are
    # correlated, and each fires for at most two designated copies.
    p = 12
    active = [{i for i in SITES if a == i or b == 3-i}
              for a, b in product(range(p), repeat=2)]
    cases = 0
    for i in SITES:
        assert sum(not bool(act & CLOSED[i]) for act in active) >= len(active)//2
    for act in active:
        for bits in product(range(2), repeat=4):
            free = {i for i in SITES if not act & CLOSED[i]
                    and bits[i] and not any(bits[j] for j in CLOSED[i]-{i})}
            assert all(not ((act | free)-{i}) & CLOSED[i] for i in free)
            cases += 1
    print("activity and marking configurations", cases)


def clique_obstruction():
    # In a path of four sites, cliques touching both endpoints are absent.
    # After fixing the middle sites, each product has matrix rank at most
    # one on the endpoints. An equality table needs four such products.
    matrix = [[int(i == j) for j in SITES] for i in SITES]
    for i, row in enumerate(matrix):
        assert row[i] == 1
        assert all(not v for j, v in enumerate(row) if i != j)
    # A shift of a selected bit has four independent rows as data vary.
    # For each single bit flip, adding the constant row isolates one basis vector.
    t = [[2 ^ ((data >> i) & 1) for i in SITES] for data in range(16)]
    for i in SITES:
        assert [x ^ y for x, y in zip(t[0], t[1 << i])] == matrix[i]
    for address, data in product(SITES, range(16)):
        val = 1
        for i in SITES:
            l, u = int(address == i), (data >> i) & 1
            for z in (l ^ u, l, l, u, u):
                val = MUL[val][MUL[3][2 ^ z]]
        assert val == (1, 2)[(data >> address) & 1]
    print("four-site rank examples and 64 joint phase identities")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_terms()
    marks()
    clique_obstruction()
