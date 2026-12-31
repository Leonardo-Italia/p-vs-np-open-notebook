"""Note 37, Proposition 3. Standalone checks by direct enumeration."""

from functools import reduce
from itertools import product
from operator import or_


def dimension(flat):
    n = flat.bit_count()
    assert n > 0 and not n & (n-1)
    return n.bit_length()-1


def union(flats):
    return reduce(or_, flats, 0)


def equations(domain, flat, forms):
    # Find independent answers cutting out flat by point sets alone.
    current, queries = domain, []
    for form in forms:
        cut = form if flat & form else ~form
        if not flat & ~cut and current & ~cut:
            queries.append(cut)
            current &= cut
    assert flat == current
    assert len(queries) == dimension(domain)-dimension(flat)
    return queries


def depth(domain, left, right, forms):
    if not left or not right:
        return 0
    assert not union(left) & union(right)
    flat = left[0]
    questions = equations(domain, flat, forms)
    cases = [domain]
    for f in questions:
        cases = [s & g for s in cases for g in (f, ~f)]
    assert cases[0] == flat and union(cases) == domain
    worst = 0
    for part in cases[1:]:
        assert part
        a = [p & part for p in left if p & part]
        b = []
        for q in right:
            if q & part:
                assert dimension(part)-dimension(q & part) < dimension(domain)-dimension(q)
                b.append(q & part)
        worst = max(worst, depth(part, a, b, forms))
    return len(questions)+worst


def check_affine():
    n = 3
    full = (1 << (1 << n))-1
    forms = [sum(((x & a).bit_count() % 2) << x for x in range(1 << n))
             for a in range(1, 1 << n)]
    flats = {full}
    for f in forms:
        flats.update(p & g for p in tuple(flats) for g in (f, ~f) if p & g)
    assert len(flats) == 51
    for d in (1, 2):
        reps = {0: []}
        for p in sorted(flats):
            if n-dimension(p) <= d:
                for s, cover in list(reps.items()):
                    reps.setdefault(s | p, cover+[p])
        count = maximum = 0
        for (u, a), (v, b) in product(reps.items(), repeat=2):
            if u & v:
                continue
            cost = depth(full, a, b, forms)
            maximum = max(maximum, cost)
            assert cost <= d*d
            count += 1
        print(f"Codimension {d}: {count} disjoint union pairs, max query depth {maximum}")


def path(start, forbidden):
    # Enumerate reachable states under a(1-b)f=0, allowing rises too.
    states = {start}
    for tests in forbidden:
        states = {b for a in states for b in (0, 1)
                  if all(a*(1-b)*f == 0 for f in tests)}
    return 0 in states


def path_height(vertices):
    if not vertices:
        return 0
    middle = len(vertices)//2
    return 1+max(path_height(vertices[:middle]), path_height(vertices[middle+1:]))


def check_lower():
    for h in range(1, 4):
        d = 2**(h-1)
        assert 1+path_height(list(range(1, d))) == h
        row = tuple(product((0, 1), repeat=d))
        possible = {(y, r): path(y, [(1-bit,) for bit in r])
                    for r in row for y in (0, 1)}
        ones = 0
        for matrix in product(row, repeat=d):
            values = [y for y in (0, 1) if all(possible[y, r] for r in matrix)
                      and path(1-y, matrix)]
            assert values == [int(all(any(r) for r in matrix))]
            ones += values[0]
        # All lower-degree monomials have even weight on the full cube.
        assert ones % 2 == 1 and ones == (2**d-1)**d
        print(f"Height {h}: {1 << (d*d)} matrices, {ones} ones, degree {d*d}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_affine()
    check_lower()
