"""Note 38. Exact lazy walk probabilities and a finite masked flow example."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


def graph(side):
    edges = []
    for x, y in product(range(side), repeat=2):
        for a, b in ((x+1, y), (x, y+1), (x+3*y, y), (x, y+3*x)):
            u, v = side*x+y, side*(a % side)+b % side
            if u != v:
                edges.append((u, v))
    return edges


def advance(rows, edges, avoid=None):
    # Counts of walks, with denominator 16 per step. Avoid one parallel
    # edge by losing its mass instead of increasing the holding probability.
    new = []
    for row in rows:
        nxt = [16*x for x in row]
        for j, (u, v) in enumerate(edges):
            nxt[u] -= row[u]
            nxt[v] -= row[v]
            if j != avoid:
                nxt[u] += row[v]
                nxt[v] += row[u]
        new.append(nxt)
    return new


def check_bridges():
    for side in (2, 4):
        m = side*side
        edges = graph(side)
        unit = [[int(i == j) for j in range(m)] for i in range(m)]
        walk, length = unit, 0
        while min(map(min, walk))*2*m < 16**length:
            walk = advance(walk, edges)
            length += 1
            assert length < 200
        assert all(sum(row) == 16**length for row in walk)
        for avoid in range(len(edges)):
            killed = unit
            for _ in range(length):
                killed = advance(killed, edges, avoid)
            # Compare a uniform pair of endpoints with a stationary start.
            hit = [(a-b, a) for row, sub in zip(walk, killed) for a, b in zip(row, sub)]
            bridge = sum(Fraction(u, v) for u, v in hit)/(m*m)
            stationary = Fraction(sum(u for u, v in hit), m*16**length)
            assert bridge <= 2*stationary <= Fraction(length, 4*m)
        print(f"Graph on {m} vertices: length {length}, {len(edges)} edge tests")


# Toy graphs, separate from the mixing test. Parallel edges keep their IDs.
SMALL = ((0, 1), (1, 2), (2, 0))
MIDDLE = SMALL+((1, 0),)
TRIPLES = tuple(product(range(3), repeat=3))


def div(edges, values):
    out = [0]*3
    for (a, b), z in zip(edges, values):
        out[a] += z
        out[b] -= z
    return tuple(i % 3 for i in out)


def add(a, b):
    return tuple((x+y) % 3 for x, y in zip(a, b))


def charge(v):
    return tuple((int(i == 0)-int(i == v)) % 3 for i in range(3))


FLOWS = defaultdict(list)
for row in product(range(3), repeat=len(MIDDLE)):
    FLOWS[div(MIDDLE, row)].append(row)
DEFECTS = {v: [y for y in TRIPLES if div(SMALL, y) == charge(v)] for v in range(3)}


def column(src, dst, kind):
    # A direct clockwise route or its complementary reverse. A reverse
    # loop at a coincident pair goes around once. Allow parallel swaps.
    vec = [0]*4
    for step in range((dst-src) % 3):
        vec[(src+step) % 3] = 1
    if kind & 1:
        vec[:3] = [z-1 for z in vec[:3]]
    if kind & 2:
        vec[0], vec[3] = 0, -vec[0]
    return tuple(vec)


def route(cols, y):
    return tuple(sum(a*b for a, b in zip(row, y)) % 3 for row in zip(*cols))


def placements(kinds=4):
    for pi in TRIPLES:
        for choices in product(range(kinds), repeat=3):
            cols = tuple(column(pi[u], pi[v], k) for (u, v), k in zip(SMALL, choices))
            yield pi, cols


def transcript(Y, word):
    # Adaptive binary queries to an inactive word and then one-hot bits.
    answers = [word & 1]
    for j in range(4):
        index = (j+answers[-1]) % 4
        answers.append(int(Y[index] == (j+answers[0]) % 3))
    return tuple(answers)


def check_masks():
    uniform = {}
    different = set()
    tested = 0
    for pi, cols in placements():
        images = {y: route(cols, y) for y in TRIPLES}
        for y, row in images.items():
            raw = div(SMALL, y)
            expected = tuple(sum(raw[j] for j in range(3) if pi[j] == i) % 3
                             for i in range(3))
            assert div(MIDDLE, row) == expected
        masks = FLOWS[charge(pi[0])]
        assert len(masks) == 9
        for v in range(3):
            for y in DEFECTS[v]:
                samples = [add(b, images[y]) for b in masks]
                assert sorted(samples) == FLOWS[charge(pi[v])]
                # Conditional on the defect image, even the adaptive
                # answer histogram is independent of route and input.
                full = tuple(sorted(transcript(s, w) for s in samples for w in range(4)))
                assert full == uniform.setdefault(pi[v], full)
                if pi[v] == 0:
                    different.add(tuple(transcript(samples[0], w) for w in range(4)))
                tested += 1
    assert len(different) > 1
    print(f"{tested} exact uniform laws, {len(different)} distinct fixed-offset "
          "transcript lists at defect image zero")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_bridges()
    check_masks()
