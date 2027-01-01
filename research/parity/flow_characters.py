"""Note 39. Character normalization and closed-walk shifts, in exact arithmetic."""

from collections import defaultdict
from itertools import combinations, product

from masked_routes import graph


EDGES = graph(2)
N = len(EDGES)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % 3


def gradient(p):
    return tuple((p[u]-p[v]) % 3 for u, v in EDGES)


def divergence(flow):
    out = [0]*4
    for (u, v), x in zip(EDGES, flow):
        out[u] += x
        out[v] -= x
    return tuple(x % 3 for x in out)


def walk_vectors():
    # One fixed path per vertex to the anchor, also for the parallel copies.
    paths = [[0]*N for _ in range(4)]
    for v, vertices in enumerate(((0,), (1, 0), (2, 0), (3, 1, 0))):
        for i, j in zip(vertices, vertices[1:]):
            paths[v][EDGES.index((i, j))] += 1
    out = []
    for edge, (i, j) in enumerate(EDGES):
        c = tuple((int(k == edge)+paths[j][k]-paths[i][k]) % 3 for k in range(N))
        assert not any(divergence(c))
        if any(c):
            out.append(c)
    return out


def labels(bound):
    for k in range(bound+1):
        for edges in combinations(range(N), k):
            for values in product((1, 2), repeat=k):
                row = [0]*N
                for i, x in zip(edges, values):
                    row[i] = x
                yield tuple(row)


def check_labels():
    walks = walk_vectors()
    gradients = defaultdict(list)
    for p in product(range(3), repeat=4):
        gradients[gradient(p)].append(p)
    yes = no = 0
    for label in labels(4):
        detected = any(dot(label, c) for c in walks)
        assert detected == (label not in gradients)
        if detected:
            yes += 1
        else:
            no += 1
    groups = defaultdict(list)
    for label in labels(2):
        groups[tuple(dot(label, c) for c in walks)].append(label)
    reduced = 0
    for group in groups.values():
        for l, r in combinations(group, 2):
            diff = tuple((x-y) % 3 for x, y in zip(l, r))
            small = [p for p in gradients[diff] if sum(x != 0 for x in p) < 2]
            assert len(small) == 1
            p, = small
            support = [i for i, x in enumerate(diff) if x]
            for digits in product(range(3), repeat=len(support)):
                flow = [0]*N
                for i, x in zip(support, digits):
                    flow[i] = x
                assert dot(diff, flow) == dot(p, divergence(flow))
            reduced += 1
    print(f"{len(walks)} walks: {yes} detected labels, {no} gradients, "
          f"{reduced} equivalent pairs")


# F4 elements 0,1,w,w^2 as 0,1,2,3. Multiplication by w^exponent.
def rotate(value, exponent):
    return 0 if not value else 1+(value-1+exponent) % 3


PAIR = tuple(product(range(3), repeat=2))


def transform(table):
    # The odd order of the group is 1 in the base field.
    out = {}
    for l in PAIR:
        coef = 0
        for y in PAIR:
            coef ^= rotate(table[y], -dot(l, y))
        if coef:
            out[l] = coef
    return out


def evaluate(coeffs, y):
    result = 0
    for l, coef in coeffs.items():
        result ^= rotate(coef, dot(l, y))
    return result


def check_shifts():
    walks = walk_vectors()
    pair = next(ij for ij in combinations(range(N), 2)
                if len({(c[ij[0]], c[ij[1]]) for c in walks}) >= 4)
    shifts = sorted({(c[pair[0]], c[pair[1]]) for c in walks}-{(0, 0)})
    tests = 0
    for mask in range(512):
        table = {y: mask >> j & 1 for j, y in enumerate(PAIR)}
        coeffs = transform(table)
        assert all(evaluate(coeffs, y) == table[y] for y in PAIR)
        for c in shifts:
            diff = {l: coef ^ rotate(coef, dot(l, c)) for l, coef in coeffs.items()
                    if dot(l, c)}
            if not diff:
                continue
            aux = set()
            for l, r in combinations(diff, 2):
                aux.add(next(h for h in shifts if dot(l, h) != dot(r, h)))
            offsets = {(0, 0)}
            for h in aux:
                offsets = {tuple((x+t*d) % 3 for x, d in zip(y, h))
                           for y in offsets for t in range(3)}
            for base in PAIR:
                count = 0
                for shift in offsets:
                    y = tuple((a+b) % 3 for a, b in zip(base, shift))
                    z = tuple((a+b) % 3 for a, b in zip(y, c))
                    value = table[y] ^ table[z]
                    assert value == evaluate(diff, y)
                    count += value
                assert count*len(diff) >= len(offsets)
                tests += 1
    print(f"512 binary tables, {tests} nonzero derivative and offset tests")


def check_defect():
    star = gradient((1, 0, 0, 0))
    incident = [i for i, x in enumerate(star) if x]
    assert len(incident) == 4
    legal = changed = 0
    for row in product(range(3), repeat=4):
        a, b, c, d = (x*star[i] for x, i in zip(row, incident))
        left, right = (a+b) % 3, -(c+d) % 3
        original = (left == 0) ^ (right == 2)
        if (left-right) % 3 == 1:
            assert not original
            legal += 1
        if original:
            changed += 1
        if not any(row):
            assert original
    print(f"Origin: {legal} legal rows, {changed} rows differing from reduced zero")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_labels()
    check_shifts()
    check_defect()
