"""Finite checks for Note 34, Sections 2-5. Python >= 3.10, standard library."""

from fractions import Fraction
from itertools import product
from random import Random


def distribution():
    # Two four-valued words in a patch. Include correlated writes, all
    # their prefixes, and single-site resets. Compute the infinite law
    # exactly by solving 2 mu = delta_00 + K mu over the rationals.
    words = list(product(range(4), repeat=2))
    maps = {(0, 0), (1, 2), (3, 1), (2, 2), (None, None)}
    maps.update((a, None) for a in range(4))
    maps.update((None, a) for a in range(4))
    moves = [[words.index(tuple(a if a is not None else b for a, b in zip(op, w)))
              for w in words] for op in maps]
    n, m = len(words), len(moves)
    matrix = [[Fraction(2*int(i == j)) for j in range(n)] + [Fraction(i == 0)]
              for i in range(n)]
    for move in moves:
        for j, i in enumerate(move):
            matrix[i][j] -= Fraction(1, m)
    for i in range(n):
        pivot = matrix[i][i]
        matrix[i] = [v / pivot for v in matrix[i]]
        for j in range(n):
            if j != i:
                matrix[j] = [a-matrix[j][i]*b for a, b in zip(matrix[j], matrix[i])]
    mu = [row[-1] for row in matrix]
    assert sum(mu) == 1 and min(mu) > 0
    assert len(set(mu)) > 1
    images = [[sum(mu[i] for i, t in enumerate(move) if t == j)
               for j in range(n)] for move in moves]
    for j in range(n):
        assert 2*mu[j] == int(j == 0)+sum(row[j] for row in images)/m
        assert all(row[j] <= 2*m*mu[j] for row in images)
    # Any choice of a pair of operations, even after seeing the input.
    reachable = [{move[j] for move in moves} for j in range(n)]
    pre = [sum(mu[i] for i, targets in enumerate(reachable) if j in targets)
           for j in range(n)]
    for i, j in product(range(n), repeat=2):
        assert pre[i]*pre[j] <= (2*m*m)**2*mu[i]*mu[j]
    print(f"{m} patch operations, {m*n} exact atom bounds, {n*n} two-patch bounds")


def endpoint_trap():
    # Both endpoints look locally constant, yet a simultaneous overwrite
    # of three words changes the function. Every order detects the change.
    from itertools import permutations

    def g(w):
        return 2 if sum(a != 0 for a in w) >= 2 else 1

    def changes(w, i):
        return len({g(w[:i]+[a]+w[i+1:]) for a in range(4)}) > 1

    for order in permutations(range(3)):
        w = [0]*3
        assert not any(changes(w, i) for i in range(3)) and g(w) == 1
        hits = []
        for i in order:
            hits.append(changes(w, i))
            w[i] = 1
        assert not any(changes(w, i) for i in range(3)) and g(w) == 2
        assert hits == [False, True, False]
    print("6 orders detecting the change missed by both endpoints")


# F4 in the basis 1,w with w^2=w+1.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
INV = (0, 1, 3, 2)
SITES = range(7)
X = range(16)  # all four-bit coarse assignments


def evaluate(term, w, repaired=False):
    a = 1
    for q, f in term:
        b = f[tuple(w[i] for i in q)]
        a = MUL[a][1 if repaired and b == 0 else b]
    return a


def ratio(t, c, w):
    return MUL[evaluate(t, w, True)][INV[evaluate(c, w, True)]]


def neighborhood(term, sites):
    return set(sites).union(*(q for q, _ in term if sites.intersection(q)))


def normalized(v):
    scale = next((INV[y] for y in v if y), 0)
    return tuple(MUL[y][scale] for y in v)


def slice_at(term, w, i):
    return [evaluate(term, w[:i]+[a]+w[i+1:]) for a in range(4)]


def sensitive(t, c, w, i):
    return len({ratio(t, c, w[:i]+[a]+w[i+1:]) for a in range(4)}) > 1


def support(values):
    # Recover all nonzero multilinear coefficients by subset inversion.
    coeff = list(values)
    for bit in (1, 2, 4, 8):
        for j in X:
            if j & bit:
                coeff[j] ^= coeff[j ^ bit]
    mask = 0
    for j, a in enumerate(coeff):
        if a:
            mask |= j
    return mask


def sample_term(rng):
    # Includes overlapping scopes with the same least site.
    order = rng.sample(SITES, len(SITES))
    scopes = [(i,) for i in SITES] + [(0, 1), (0, 2)]
    scopes += [tuple(sorted(order[i:i+2])) for i in range(2, 6, 2)]
    term = []
    for q in sorted(set(scopes)):
        f = {w: rng.randint(1, 3) for w in product(range(4), repeat=len(q))}
        if rng.randrange(4) == 0:
            f[rng.choice(list(f))] = 0
        term.append((q, f))
    return term


def sample_checks():
    rng = Random(3404)
    comparisons = differences = excluded = witnesses = zeros = 0
    for trial in range(120):
        t = sample_term(rng)
        c = sample_term(rng) if trial % 3 else t[1:]
        base = rng.choices(range(4), k=len(SITES))
        order = rng.sample(SITES, len(SITES))
        free = set(order[:1+trial % 2])
        active = set(order[2:3+trial % 3])
        # Each active word uses one coarse bit, possibly shared.
        src = {i: 1 << rng.randrange(4) for i in active}
        write = {i: rng.sample(range(4), 2) for i in active}

        def bitmask(sites):
            return sum({src[i] for i in sites & active})

        # Count prefix sensitivities by direct evaluation for all x.
        affected = set()
        final = []
        for x in X:
            w = base.copy()
            for i in order:
                if i in active:
                    if sensitive(t, c, w, i):
                        affected.add(i)
                    w[i] = write[i][int(bool(x & src[i]))]
            final.append(w)
        local = neighborhood(t+c, affected)
        assert not support([ratio(t, c, w) for w in final]) & ~bitmask(local)
        groups = [[(q, f) for q, f in t if min(q) == i] for i in SITES]
        local |= neighborhood(t, free)
        for group in groups:
            sites = set().union(*(q for q, _ in group))
            if free & sites or any(evaluate(group, w) == 0 for w in final):
                local |= sites

        def clean(term):
            return {i for i in free
                    if neighborhood(term, {i}) & (active | free) == {i}}

        clean_t, clean_c = clean(t), clean(c)
        differences += int(clean_t != clean_c)
        for i in clean_t & clean_c:
            a = slice_at([(q, f) for q, f in t if i in q], base, i)
            b = slice_at([(q, f) for q, f in c if i in q], base, i)
            if 0 in a+b:
                excluded += 1
            else:
                changed = sensitive(t, c, base, i)
                assert changed == (normalized(a) != normalized(b))
                witnesses += int(changed)
        for z in product(range(4), repeat=len(free)):
            values = []
            for w in final:
                point = w.copy()
                for i, a in zip(sorted(free), z):
                    point[i] = a
                value = evaluate(t, point)
                values.append(MUL[value][INV[evaluate(c, w, True)]])
                zeros += int(not value)
                for term, sites in ((t, clean_t), (c, clean_c)):
                    for i in sites:
                        part = [(q, f) for q, f in term if i in q]
                        row = slice_at(term, point, i)
                        if any(row):
                            assert normalized(row) == normalized(slice_at(part, base, i))
            assert not support(values) & ~bitmask(local)
            comparisons += 1
    assert differences and excluded and witnesses and zeros
    print(f"{comparisons} specialized quotients, {differences} unequal clean sets, "
          f"{witnesses} witnesses, {excluded} zero exclusions, {zeros} zero values")


def dual_checks():
    # Exhaust all 4^4 local linear functionals. Use one fixed nonzero
    # vector s for the still-visible tensor and all ordered pairs of
    # distinct projective directions. All choices of s are equivalent
    # under an invertible linear change of basis.
    rows = list(product(range(4), repeat=4))
    directions = sorted({normalized(v) for v in rows if any(v)})
    kills = []
    for v in directions:
        mask = 0
        for i, row in enumerate(rows):
            total = 0
            for a, b in zip(row, v):
                total ^= MUL[a][b]
            if not total:
                mask |= 1 << i
        kills.append(mask)
    allowed = ((1 << len(rows))-1) ^ kills[0]
    hits = [((a | b) & allowed).bit_count() for a in kills for b in kills if a != b]
    assert len(directions) == 85 and min(hits) == 48
    assert min(hits)*16 >= 3*len(rows)
    print(f"{len(hits)} ordered witness pairs, minimum {min(hits)} of 256 functionals")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    distribution()
    endpoint_trap()
    sample_checks()
    dual_checks()
