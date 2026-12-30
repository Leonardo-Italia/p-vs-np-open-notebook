"""Interval and incidence checks for the layout of Note 33. Python 3.10+."""

from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import product
from random import Random

from four_rows import star, switched


def patch_port(g, head, s, m, side):
    # List the endpoint on a fine inter-patch edge, then the end
    # of its short stub (if present) where the vertical run starts.
    if g == 0:
        y = 10*m+s
        return [(0, y), (2+s, y)] if head else [(side-1, y), (side-3-s, y)]
    if g == 1:
        x = 2*m+3*s
        return [(x, 0), (x+1, 0)] if head else [(x, side-1)]
    if g == 2:
        return [((21 if head else 6)*m+s, 5*m)]
    assert g == 3
    x = 9*m+3*s
    return [(x, 6*m+3*x)] if head else [(x, 6*m), (x+1, 6*m)]


def step(g, x, y, t):
    dx, dy = ((1, 0), (0, 1), (3*y, 0), (0, 3*x))[g]
    return (x+dx) % t, (y+dy) % t


def seams(p, t):
    m = 2*p*p
    side = 1 << (100*m+10).bit_length()
    columns = set()
    for g, head, s in product(range(4), range(2), range(1, m+1)):
        col = patch_port(g, head, s, m, side)[-1][0]
        assert col not in columns
        columns.add(col)
    checked = 0
    for g, x, y in product(range(4), range(t), range(t)):
        u, v = step(g, x, y, t)
        if (u, v) == (x, y):
            continue
        for s in range(1, m+1):
            a, b = patch_port(g, False, s, m, side)[0]
            c, d = patch_port(g, True, s, m, side)[0]
            start = (x*side+a, y*side+b)
            end = (u*side+c, v*side+d)
            assert start != end and step(g, *start, t*side) == end
            checked += 1
    assert checked == (4*t*t-2*t)*m
    return checked


def route(net, p, port_map):
    """Route a whole switched patch, checking also unused paths."""
    m = 2*p*p
    side = 1 << (100*m + 4*net.size + len(net.wires) + 10).bit_length()
    centers = {i: (30*m+4*i, 50*m) for i in range(1, net.size+1)}
    by_axis = [defaultdict(list), defaultdict(list)]
    used, ends, degrees = set(), defaultdict(list), Counter()

    def attach(node, line):
        if isinstance(node, tuple):
            (port, digit), i, j = node
            g, head = port_map[port]
            # For incoming coarse arcs the positive outward digit
            # travels backwards. Copy indices follow the wire direction.
            backward = (digit == 2) ^ bool(head)
            s = 1 + backward*p*p + i*p+j
            assert (g, head, s) not in used
            used.add((g, head, s))
            path = patch_port(g, head, s, m, side)
            ends[path[0]].append(line)
            return path
        x, y = centers[node]
        dx = (0, 1, -1)[degrees[node]]
        degrees[node] += 1
        return [(x, y), (x+dx, y)] if dx else [(x, y)]

    def segment(u, v, line):
        assert u != v and all(0 <= z < side for z in (*u, *v))
        axis = int(u[0] == v[0])
        assert u[1-axis] == v[1-axis]
        a, b = sorted((u[axis], v[axis]))
        by_axis[axis][u[1-axis]].append((a, b, line))
        ends[u].append(line)
        ends[v].append(line)

    for line, (u, v, _) in enumerate(net.wires):
        l, r = attach(u, line), attach(v, line)
        y = 51*m+1+line
        path = l + [(l[-1][0], y), (r[-1][0], y)] + r[::-1]
        for a, b in zip(path, path[1:]):
            segment(a, b, line)
    assert len(used) == len(port_map)*m
    assert set(degrees) == set(centers) and max(degrees.values()) <= 3

    # A sorted sweep checks disjoint grid edges, then a point query
    # excludes every foreign through segment at a turn, node or seam.
    for lines in by_axis:
        for intervals in lines.values():
            intervals.sort()
            assert all(b <= c for (_, b, _), (c, _, _) in zip(intervals, intervals[1:]))
    center_ids = {pos: i for i, pos in centers.items()}
    for pt, labels in ends.items():
        if pt in center_ids:
            assert len(labels) == len(set(labels)) == degrees[center_ids[pt]]
        else:
            assert len(labels) == 2 and labels[0] == labels[1]
        for axis in (0, 1):
            intervals = by_axis[axis].get(pt[1-axis], [])
            j = bisect_left(intervals, (pt[axis],))
            assert j == 0 or intervals[j-1][1] <= pt[axis]

    # Remaining intersections are necessarily one horizontal and one
    # vertical interior. Count them by a Fenwick sweep on the columns.
    verticals = by_axis[1]
    xs = sorted(verticals)
    events = defaultdict(list)
    for i, x in enumerate(xs, 1):
        for a, b, _ in verticals[x]:
            events[a+1].append((i, 1))
            events[b].append((i, -1))
    tree = [0]*(1+len(xs))

    def prefix(i):
        result = 0
        while i:
            result += tree[i]
            i -= i & -i
        return result

    total = 0
    for y in sorted(set(events) | set(by_axis[0])):
        for i, delta in events[y]:
            while i < len(tree):
                tree[i] += delta
                i += i & -i
        for a, b, _ in by_axis[0].get(y, []):
            total += prefix(bisect_left(xs, b))-prefix(bisect_left(xs, a+1))
    assert prefix(len(xs)) == 0 and total
    return side, len(net.wires), total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(33)
    print("checked seam connections", sum(seams(p, t) for p, t in
                                           [(4, 2), (8, 4), (8, 8), (68, 2)]))
    for d, q, p in ((4, 1, 4), (4, 0, 8), (6, 0, 4)):
        base, rows = star(d, q)
        expanded, compressed = switched(base, p, rng)
        compressed.verify(rows)
        directions = [(g, head) for g in range(d//2) for head in range(2)]
        if d == 6:
            # At (0,y), y nonzero, the horizontal shear survives.
            assert directions[-1][0] == 2
        print("degree, charge, copies", d, q, p,
              "side, tracks, crossings", *route(expanded, p, directions))
