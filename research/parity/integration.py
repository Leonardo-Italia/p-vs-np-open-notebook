"""Integration tests for Notes 10--13. Requires NetworkX and Python >=3.10."""
from fractions import Fraction
from collections import Counter
import networkx as nx
from check import (PIN, SWAP, CROSS, SMALL, LARGE, table, cycle, cubic,
                   solve, positive, layout, guarded, neighbors)

CAP = (2, 3, 4, 1, 8, 7, 10, 9, 0, 11, 6, 5)


def wheel(p, order):
    n = len(p)
    g = nx.Graph()
    g.add_edges_from(zip(range(n-1), range(1, n)))
    g.add_edges_from(zip(p, p[1:]))
    ports = (0, n-1, p[0], p[-1])
    rim = tuple(range(n, n+4))
    g.add_edges_from(cycle(rim))
    g.add_edges_from((v, n+4) for v in rim)
    g.add_edges_from((v, ports[i]) for v, i in zip(rim, order))
    ok, emb = nx.check_planarity(g)
    assert ok
    emb.check_structure()


def split(rows):
    """Three disjoint perfect matchings by augmenting paths."""
    m = len(rows)
    adj = [[j for j, q in enumerate(rows) if i in q] for i in range(m)]
    out = []
    for _ in range(3):
        owner = {}
        def pair(v, seen):
            for j in adj[v]:
                if j not in seen:
                    seen.add(j)
                    if j not in owner or pair(owner[j], seen):
                        owner[j] = v
                        return True
            return False
        for i in range(m):
            assert pair(i, set())
        match = {i: j for j, i in owner.items()}
        for i, j in match.items():
            adj[i].remove(j)
        out.append(match)
    return out


def check_sum(p, bits):
    """bits[v] is the choice on the edge from v to its successor in p."""
    n = len(p)
    assert sorted(p) == list(range(n)) and n % 2 == 0
    assert all((x-y) % 2 and {x, y} != {n-2, n-1} for x, y in cycle(p))
    if bits is None:
        return
    assert len(bits) == n
    # Each endpoint contributes its place value. Pack both lists before adding.
    lhs, rhs = bytearray((n+7)//8), bytearray((n+7)//8)
    for x, y in cycle(p):
        if bits[x]:
            lhs[x//8] |= 1 << (x % 8)
            rhs[y//8] |= 1 << (y % 8)
    assert int.from_bytes(lhs, "little")+int.from_bytes(rhs, "little") == 2*((1 << n)-1)//3
    c = 0
    carry = [0]
    for i in range(n):
        c, t = divmod(c+(lhs[i//8] >> (i % 8) & 1)+(rhs[i//8] >> (i % 8) & 1), 2)
        assert t == i % 2
        carry.append(c)
    assert not c
    return carry


def bipartite(rows, matching, sol):
    m = len(rows)
    M, A, D = matching
    # Spread the pins over residual edges, one at each preceding variable.
    x = [14*i for i in range(m)]
    y = {M[i]: x[i]+1 for i in range(m)}
    succ, wires = {}, {}
    def set_edge(i, j, val):
        succ[i] = j
        wires[i] = val
    def reverse_path(i, j, p, start, end, word):
        nodes = [i]+[offset+v for v in reversed(p)]+[j]
        values = [start]+[word >> k & 1 for k in reversed(range(len(p)-1))]+[end]
        for u, v, bit in zip(nodes, nodes[1:], values):
            set_edge(u, v, bit)
    for i in range(m):
        val = 0 if sol is None else sol[i]
        set_edge(x[i], y[A[i]], val)
        set_edge(y[D[i]], x[i], val)
    for i in range(m-1):
        u = x[i]
        offset = u+2
        b = wires[u]
        word, = table((PIN,))[0, 0, b, b]
        reverse_path(u, succ[u], PIN, b, b, word)
    roots, seen = [], set()
    for v in x:
        if v in seen:
            continue
        roots.append(v)
        while v not in seen:
            seen.add(v)
            v = succ[v]
    offset = 14*m-12
    u = roots[0]
    for v in roots[1:]:
        a, b, i, j = wires[u], wires[v], succ[u], succ[v]
        word, = table(SWAP)[0, 0, b, a, a, b]
        reverse_path(u, j, SWAP[0], a, b, word)
        reverse_path(v, i, SWAP[1], b, a, word >> 5)
        offset += 12
    b = wires[u]
    word, = table((PIN,))[0, 0, b, b]
    reverse_path(u, succ[u], PIN, b, b, word)
    n = offset+12
    assert n == 14*m+12*(len(roots)-1) and n <= 20*m-12
    p = []
    v = n-1
    for _ in range(n):
        v = succ[v]
        p.append(v)
    assert p[-1] == n-1
    bits = bytearray(wires[i] for i in range(n)) if sol is not None else None
    carry = check_sum(p, bits)
    if sol is not None:
        assert all(carry[u+1] == sol[i] for i, u in enumerate(x))
    return p, bits, carry


def planar(p, bits, carry):
    """Integer coordinates with exact crossings. Close the cycle outside."""
    n = len(p)
    assert p[-1] == n-1
    pos = {v: i for i, v in enumerate(p)}
    pt = [(pos[i], (2*n**3+1)*i+pos[i]**2) for i in range(n)]
    blocks = [[] for _ in range(n+1)]
    def sub(a, b):
        return a[0]-b[0], a[1]-b[1]
    def det(a, b):
        return a[0]*b[1]-a[1]*b[0]
    for i in range(1, n):
        a, b = pt[i-1:i+1]
        ab = sub(b, a)
        for u, v in zip(p, p[1:]):
            if min(u, v) >= i or max(u, v) < i or {u, v} & {i-1, i}:
                continue
            c, d = pt[u], pt[v]
            cd, ac = sub(d, c), sub(c, a)
            z = det(ab, cd)
            if z:
                f, g = Fraction(det(ac, cd), z), Fraction(det(ac, ab), z)
                if 0 < f < 1 and 0 < g < 1:
                    blocks[i].append((f, g, u, CROSS))
    K = sum(map(len, blocks))
    blocks[n].append((0, 0, p[-1], CAP))
    old, onedge = [], [[] for _ in p]
    N = n+18*K+12
    newbits = bytearray(N) if bits is not None else None
    offset = 0
    for i, group in enumerate(blocks):
        for _, g, u, path in sorted(group):
            if (offset+path[0]-u) % 2 == 0:
                path = path[::-1]
            onedge[u].append((g, [offset+k for k in path]))
            if bits is not None:
                a, c = bits[u], carry[i]
                w, = table((path,), i % 2)[c, c, a, a]
                for j, v in enumerate(path):
                    newbits[offset+v] = w >> j & 1 if j+1 < len(path) else a
            offset += len(path)
        if i < n:
            old.append(offset)
            if bits is not None:
                newbits[offset] = bits[i]
            offset += 1
    out = []
    for u in p:
        out.append(old[u])
        for _, seq in sorted(onedge[u]):
            out.extend(seq)
    assert offset == N == len(out)
    return out, newbits, check_sum(out, newbits), K, old


def choose(p):
    n = len(p)
    graph = nx.Graph()
    graph.add_edges_from(cycle(p))
    graph.add_edges_from(zip(range(n-1), range(1, n)))
    ok, emb = nx.check_planarity(graph)
    assert ok
    emb.check_structure()
    # Direct both arcs bottom-to-top. Reverse the second in the traversal.
    signs, incoming, outgoing = {}, {}, {}
    k = p.index(0)
    order = p[k:]+p[:k]
    h = order.index(n-1)
    for seq, sign in [(order[:h+1], 1), ([0]+order[h:][::-1], -1)]:
        for x, v, y in zip(seq, seq[1:], seq[2:]):
            signs[v], incoming[v], outgoing[v] = sign, x, y
    paths = {0: (0,), n-1: (0,)}
    for v in range(1, n-1):
        ring = []
        for u in emb.neighbors_cw_order(v):
            ports = []
            if u == v-1:
                ports.append("C")
            if u == v+1:
                ports.append("D")
            if u == incoming[v]:
                ports.append("A")
            if u == outgoing[v]:
                ports.append("B")
            # A doubled edge has opposite rotation at its two endpoints.
            ring.extend(ports if v < u else ports[::-1])
        j = ring.index("C")
        order = "".join(ring[j:]+ring[:j])
        assert sorted(order) == sorted("CDAB")
        path = LARGE if order in ("CDAB", "CBAD") else SMALL
        paths[v] = path[::signs[v]]
    return paths


def physical(p, bits, carry, paths, variables, solution):
    n = len(p)
    start = [0]
    for i in range(n):
        start.append(start[-1]+len(paths[i]))
    N = start[-1]
    assert 16*(n-2)+2 <= N <= 22*(n-2)+2 and N % 6 == 0
    newbits = bytearray(N) if bits is not None else None
    out = []
    for i, v in enumerate(p):
        q, lo = paths[v], start[v]
        out.extend(lo+j for j in q)
        if bits is None:
            continue
        if len(q) == 1:
            newbits[lo] = bits[v]
            continue
        t = v % 2
        c = carry[v] ^ (1-t)
        d = carry[v+1] ^ t
        fwd = q in (SMALL, LARGE)
        l, r = bits[p[i-1]], bits[v]
        a, b = (l, r) if fwd else (r, l)
        a ^= 1-t
        b ^= t
        w, = table((q if fwd else q[::-1],), 1)[c, d, a, b]
        for j, k in enumerate(q[:-1]):
            newbits[lo+k] = w >> (j if fwd else len(q)-2-j) & 1
        newbits[lo+q[-1]] = b if fwd else a
    # At each original even variable follow its outgoing selector incidence
    # in traversal order, including when that is the reverse of the arc.
    following = dict(cycle(p))
    labels = {}
    for i, v in enumerate(variables):
        u = following[v]
        x = start[v]+paths[v][-1]
        y = start[u]+paths[u][0]
        assert abs(x-y) != 1
        k = (x if x % 2 == 0 else y)//2
        flip = v != 0 and paths[v] not in (SMALL, LARGE)
        assert k not in labels
        labels[k] = (i, flip)
        if solution is not None:
            assert newbits[x] == solution[i] ^ flip
    if bits is None:
        layout(out)
        return out
    else:
        check_sum(out, newbits)
        adj = neighbors(out)
        s = bytearray(N//2)
        for x, y in cycle(out):
            if x == 0 or y == 0:
                s[0] = newbits[x]
            even = y if x % 2 else x
            if even and (x+y-even) != even-1:
                s[even//2] = newbits[x]
        assert guarded(out, adj, s)
        assert all(s[k] == solution[i] ^ flip for k, (i, flip) in labels.items())
        return bytes(newbits)


def exercise(src, expect):
    rows = cubic(src)
    matching = split(rows)
    solutions = list(solve(rows))
    assert len(solutions) == expect
    p, _, _ = bipartite(rows, matching, None)
    q, _, _, k, old = planar(p, None, None)
    variables = [old[14*i] for i in range(len(rows))]
    paths = choose(q)
    physical(q, None, None, paths, variables, None)
    distinct = set()
    for sol in solutions:
        a, bits, carry = bipartite(rows, matching, sol)
        b, more, morecarry, _, loc = planar(a, bits, carry)
        assert loc == old
        assert p == a and q == b
        distinct.add(physical(b, more, morecarry, paths, variables, sol))
    assert len(distinct) == expect
    sizes = Counter(map(len, paths.values()))
    print(f"C={len(src)}, lifts={expect}, bipartite={len(p)}, crossings={k}, "
          f"planar={len(q)}, blocks={sizes[16]}+{sizes[22]}, N={sum(map(len, paths.values()))}")


if __name__ == "__main__":
    for p, order in [(CROSS, (0, 2, 1, 3)), (CAP, (0, 2, 3, 1)),
                     (SMALL, (0, 1, 3, 2)), (SMALL, (0, 2, 1, 3)), (LARGE, (0, 1, 2, 3))]:
        wheel(p, order)
    assert {k: len(v) for k, v in table((CAP,)).items()} == {(0, 0, b, b): 1 for b in (0, 1)}
    print("five wheel embeddings and terminal pin verified")
    exercise(positive(0, []), 1)
    exercise(positive(1, []), 2)
    exercise([(3, 3, 4), (0, 1, 2)], 3)
    exercise([(3, 3, 4), (3, 3, 3)], 0)
    exercise(positive(1, [(1,)]), 1)
