"""Finite checks for Sections 3 and 4 of Note 31. Python 3.10+."""

from itertools import combinations, product
from random import Random

from probe_checks import insert, packed


# Integers 0,1,2,3 stand for 0,1,w,w+1. Addition is XOR.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
UNIT = (1, 2, 3)


def comparisons(r):
    pairs = list(combinations(range(r), 2))
    connected = split = 0
    for directions in product((0, 1, -1), repeat=len(pairs)):
        edges = [(i, j) if s == 1 else (j, i)
                 for s, (i, j) in zip(directions, pairs) if s]
        paths = {0: []}
        for _ in range(r):
            for e, (i, j) in enumerate(edges):
                if i in paths and j not in paths:
                    paths[j] = paths[i] + [(e, 1)]
                if j in paths and i not in paths:
                    paths[i] = paths[j] + [(e, -1)]
        if len(paths) < r:
            split += 1
            right = min(set(range(r)) - set(paths))
            for u, v in product(range(4), repeat=2):  # two-bit words
                data = [u if j in paths else v for j in range(r)]
                assert (data[0], data[right]) == (u, v)
                assert all(data[i] == data[j] for i, j in edges)
        else:
            connected += 1
            for data in product(range(2), repeat=r):
                diffs = [(data[j] - data[i]) % 3 for i, j in edges]
                ref = MUL[3][data[0] ^ 2]
                for a, path in paths.items():
                    delta = sum(sign * diffs[e] for e, sign in path) % 3
                    assert MUL[ref][UNIT[delta]] == UNIT[data[a]]
    assert (connected, split) == {2: (2, 1), 4: (624, 105)}[r]
    print(f"R={r} connected={connected} split={split}")


def rank_example():
    # One joint function of two disjoint comparisons per bank.
    # Restrict first bit of each pair to 0 so differences are bits.
    for banks in range(1, 9):
        basis = {}
        for u in range(1 << banks):
            row = [UNIT[(u & v).bit_count() % 3] for v in range(1 << banks)]
            assert insert(basis, packed(row))
        assert len(basis) == 1 << banks
    print("full flattening ranks 2 through 256 before the copy restriction")


# Polynomials are sparse dictionaries on exponent tuples. The first
# two coordinates are Boolean, all others range independently over F4.
def add_term(poly, word, a):
    a ^= poly.get(word, 0)
    if a:
        poly[word] = a
    else:
        poly.pop(word, None)


def normal(word):
    return tuple(int(e > 0) if i < 2 else 1 + (e-1) % 3 if e else 0
                 for i, e in enumerate(word))


def times(f, g, reduce=True):
    out = {}
    for u, a in f.items():
        for v, b in g.items():
            w = tuple(i+j for i, j in zip(u, v))
            add_term(out, normal(w) if reduce else w, MUL[a][b])
    return out


def power_image(f, e, width):
    out = {(0,)*width: 1}
    if e & 1:
        out = f
    if e & 2:
        square = {}
        for w, a in f.items():
            add_term(square, normal(tuple(2*i for i in w)), MUL[a][a])
        out = times(out, square)
    return out


def image(word, gates, first):
    active = {i for i in gates if word[i]}
    bound = 1
    poly = {normal(word): 1}
    for i in reversed(gates):
        if i not in active:
            continue
        rhs = gates[i]
        active.update(j for w in rhs for j in gates if w[j])
        bound *= max(1, len(rhs)) ** 2
        powers = [power_image(rhs, e, len(word)) for e in range(4)]
        out = {}
        for w, a in poly.items():
            t = w[:i] + (0,) + w[i+1:]
            for u, b in times({t: a}, powers[w[i]]).items():
                add_term(out, u, b)
        poly = out
        assert len(poly) <= bound
    assert all(not any(w[first:]) for w in poly)
    return poly, bound


def evaluate(poly, values):
    result = 0
    for w, a in poly.items():
        for z, power in zip(values, w):
            # Repeated squaring of field elements, no normal-form logic.
            while power:
                if power & 1:
                    a = MUL[a][z]
                z = MUL[z][z]
                power //= 2
        result ^= a
    return result


def correct(poly):
    # Replay monomial multiples of z^d-z in the ordinary ring.
    result = dict(poly)
    for word, a in poly.items():
        u = list(word)
        for i in range(len(u)):
            d = 2 if i < 2 else 4
            while u[i] >= d:
                u[i] -= d
                high, low = list(u), list(u)
                high[i] += d
                low[i] += 1
                add_term(result, tuple(high), a)
                add_term(result, tuple(low), a)
                u = low
    return result


def cones():
    for s in range(2, 17):
        i = s+2
        f = {tuple(int(k == j) for k in range(i+1)): 1 for j in range(2, i)}
        h, bound = image((0,)*i + (3,), {i: f}, i)
        assert len(h) == bound == s*s
    # All gates after the first one in this circuit are shared products.
    # Positive field exponents cycle with period three.
    i = 5
    gates = {i: {tuple(int(k == j) for k in range(i+5)): 1 for j in range(2, i)}}
    for j in range(i+1, i+5):
        gates[j] = {(0,)*i + (1,)*(j-i) + (0,)*(i+5-j): 1}
    h, bound = image((0,)*i + (3,)*5, gates, i)
    assert len(h) == bound == 9
    rng = Random(31)
    runs = 160
    points = list(product(range(2), range(2), range(4), range(4)))
    for trial in range(runs):
        first, width = 4, 10

        def word(limit):
            return tuple(rng.choice((0, 0, 0, 1, 2, 3, 4, 10**12+1))
                         for _ in range(limit)) + (0,)*(width-limit)

        gates = {}
        for j in range(first, width):
            gates[j] = {}
            for _ in range(rng.randrange(6)):
                add_term(gates[j], word(j), rng.randrange(1, 4))
        m = word(width)
        z = tuple(int(j == trial % width) for j in range(width))
        left, _ = image(m, gates, first)
        right, _ = image(z, gates, first)
        both, _ = image(tuple(a+b for a, b in zip(m, z)), gates, first)
        assert correct(times(left, right, reduce=False)) == both
        for point in points:
            values = list(point)
            for rhs in gates.values():
                values.append(evaluate(rhs, values))
            assert evaluate(left, point) == evaluate({m: 1}, values)
            assert evaluate(both, point) == MUL[evaluate(left, point)][values[trial % width]]
    print(f"tight s^2 for s=2..16, shared gate bound=9, "
          f"{runs} circuits and {runs*len(points)} assignments verified")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    comparisons(2)
    comparisons(4)
    rank_example()
    cones()
