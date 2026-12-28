"""Small independent function checks for Note 28. Python 3.10+.

This is a finite test of the product identities, not of asymptotic ranks.
No PCR proof generator or earlier notebook code is imported.
"""

from itertools import product


def mul(x, y):
    # 0,1,w,w^2 with w^2=w+1. Addition is XOR.
    return 0 if not x or not y else 1 + (x + y - 2) % 3


def degree(values):
    # Coefficients of the unique multilinear representative by subset inversion.
    a = list(values)
    step = 1
    while step < len(a):
        for i in range(len(a)):
            if i & step:
                a[i] ^= a[i ^ step]
        step *= 2
    assert step == len(a)
    return max((i.bit_count() for i, c in enumerate(a) if c), default=0)


def phases():
    patterns = 0
    for exps in product(range(3), repeat=5):
        row = []
        for x in range(32):
            # w+x_i is w^(1+x_i). Sum exponents modulo three.
            row.append(
                1 + sum(e * (1 + ((x >> j) & 1)) for j, e in enumerate(exps)) % 3
            )
        assert degree(row) == sum(e != 0 for e in exps)
        patterns += 1
    aff = []
    for c in product(range(4), repeat=4):
        row = []
        for x in range(8):
            z = c[0]
            for j, a in enumerate(c[1:]):
                if x >> j & 1:
                    z ^= a
            row.append(z)
        aff.append(row)
    for row in aff:
        b = [mul(mul(x, x), x) for x in row]
        u = [x or 1 for x in row]
        assert all(
            g in (0, 1) and mul(g, h) == x for x, g, h in zip(row, b, u, strict=True)
        )
        assert degree(row) <= 1 and degree(b) <= 3 and degree(u) <= 3
    # Uniformly replacing nonzero values by 1 can lose a ternary equation.
    assert mul(3, mul(2, 2)) == 2  # edge value one
    assert mul(1, mul(1, 1)) != 2
    print("shift patterns", patterns, "affine maps", len(aff))


def echelon(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j in pivots:
                row ^= pivots[j]
            else:
                pivots[j] = row
                break
    return pivots


def product_test():
    # A full truth table on seven bits. The auxiliary equation cuts it in half.
    inputs = range(128)
    legal = [x for x in inputs if ((x >> 6) ^ x ^ (x >> 1)) & 1 == 0]
    assert len(legal) == 64
    masks = [0b1000101, 0b0001011, 0b0010110, 0b0100111, 0b0011111]
    subsets = range(1 << len(masks))

    def parity(x):
        return x.bit_count() & 1

    def failure(i, x):
        return parity(masks[i] & x) ^ (i & 1)

    def errors_at_point(x):
        return sum(failure(i, x) << i for i in range(len(masks)))

    # Coordinate columns for degree <= 3 on the full cube, including x_6.
    terms = [t for t in inputs if t.bit_count() <= 3]
    rows = [sum(int(x & t == t) << j for j, t in enumerate(terms)) for x in inputs]

    def rank(points):
        return len(echelon(rows[x] for x in points))

    # At each of two rounds try the entire binary span of the failures.
    # Measure rank by evaluation on the error set in the legal half-cube.
    approximators = {}
    errors = set()
    for M in subsets:
        bad = [x for x in legal if errors_at_point(x) & M]
        tests = []
        for _ in range(2):

            def score(c):
                return rank(x for x in bad if not parity(errors_at_point(x) & c))

            choices = [c for c in subsets if c & M == c]
            best = min(choices, key=lambda c: (score(c), -c.bit_count(), c))
            tests.append(best)
            bad = [x for x in bad if not parity(errors_at_point(x) & best)]
        approximators[M] = [
            int(all(not parity(errors_at_point(x) & c) for c in tests)) for x in inputs
        ]
        assert degree(approximators[M]) <= 2
        errors.update(bad)

    # Pick a multiplier that kills all legal errors, with value 1 at one
    # simultaneous success. Test the linear equations by direct evaluation.
    pivots = echelon(rows[x] for x in sorted(errors))
    kernel = []
    for j in range(len(terms)):
        if j in pivots:
            continue
        vector = 1 << j
        for k, r in sorted(pivots.items()):
            vector |= parity(r & vector) << k
        kernel.append(vector)
    legal_success = [x for x in legal if not errors_at_point(x)]
    assert legal_success and rank(errors) < rank(legal)

    def certified(w):
        return any(parity(w & rows[x]) for x in legal_success)

    w = next(w for w in kernel if certified(w))
    F = [parity(w & r) for r in rows]
    assert all(not F[x] for x in errors) and degree(F) <= 3

    # These factors are (1+g_i)(omega+x_i), so both parts matter.
    def unit(i, x):
        return 2 ^ ((x >> i) & 1)

    def literal(i, x):
        return 0 if failure(i, x) else unit(i, x)

    def image(M, x, weight):
        z = weight * approximators[M][x]
        for i in range(len(masks)):
            if M >> i & 1:
                z = mul(z, unit(i, x))
        return z

    tests = unweighted = offscope = live = 0
    for M in subsets:
        for i in range(len(masks)):
            if M >> i & 1:
                continue
            for x in inputs:
                a = image(M | 1 << i, x, 1)
                b = mul(image(M, x, 1), literal(i, x))
                if x in legal:
                    assert mul(a, F[x]) == mul(b, F[x])
                    unweighted += a != b
                    live += bool(a * F[x])
                    tests += 1
                else:
                    offscope += bool(F[x] and a != b)
    assert unweighted and live and offscope
    print(
        "lists",
        len(subsets),
        "ranks",
        rank(errors),
        rank(legal),
        "errors",
        len(errors),
        "multiplier degree",
        degree(F),
    )
    print(
        "legal comparisons",
        tests,
        "live",
        live,
        "fail without F",
        unweighted,
        "weighted failures off scope",
        offscope,
    )


def library(q):
    # F_3, F_5, F_7 and F_9. Integers a + 3*b encode a + b*i for i^2=-1.
    assert q in (3, 5, 7, 9)
    m = q - 1

    def times(a, b):
        if q != 9:
            return a * b % q
        u, v = divmod(a, 3)
        w, z = divmod(b, 3)
        return (v * z - u * w) % 3 + 3 * ((v * w + u * z) % 3)

    def power(x, n):
        out = 1
        for _ in range(n):
            out = times(out, x)
        return out

    # For every two-input function, test all 16 substitutions.
    subs = [(0, 0), (1, 1), (0, 1), (1, 0)]
    flips = set()
    good = 0
    for table in product(range(q), repeat=4):
        pairs = set()
        for u, v in product(subs, repeat=2):
            a, b = (table[2 * u[i] + v[i]] for i in range(2))
            if a and b and a != b:
                pairs.add((a, b))
        if len(set(table) - {0}) >= 2:
            assert pairs
            good += 1
            flips.update(pairs)
        else:
            assert not pairs
    assert good == q**4 - (1 + 15 * m)
    assert len(flips) == m * (m - 1)

    nonprimitive = 0
    for a, b in flips:
        rho = times(b, power(a, m - 1))
        assert rho != 1 and power(rho, m) == 1
        nonprimitive += any(power(rho, j) == 1 for j in range(1, m))
        norm = power(a, (-sum(range(m))) % m)
        codes = []
        for j in range(m):
            code = norm
            for k in range(1, m):
                code = times(code, power(b if j == k else a, k))
            assert code == power(rho, j)
            codes.append(code)
        for i, j, k in product(range(m), repeat=3):
            lhs = times(times(codes[i], codes[j]), power(codes[k], m - 1))
            assert lhs == power(rho, (i + j - k) % m)

    # Cycle space and gradients computed in Z/m, including composite m.
    # Directed triangle with one additional 0->1 edge.
    edges = [(0, 1), (1, 2), (2, 0), (0, 1)]
    vectors = list(product(range(m), repeat=4))
    flows = [(x, y, z, t) for x, y, z, t in vectors if (x + t - y) % m == 0 and y == z]
    annihilator = {
        v
        for v in vectors
        if all(sum(x * y for x, y in zip(v, f, strict=True)) % m == 0 for f in flows)
    }
    gradients = {
        tuple((u[i] - u[j]) % m for i, j in edges) for u in product(range(m), repeat=3)
    }
    assert annihilator == gradients and len(gradients) == m**2
    print(
        "field",
        q,
        "templates",
        q**4,
        "two nonzero values",
        good,
        "nonprimitive ratios by pair",
        nonprimitive,
        "gradients",
        len(gradients),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    phases()
    product_test()
    for q in (3, 5, 7, 9):
        library(q)
