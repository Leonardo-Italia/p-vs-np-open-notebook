"""Finite checks for Note 24. Run with assertions and NetworkX.

No exponential lower bound follows from these examples. The legal-set
tests deliberately go past the asymptotic cutoff on scopes with a giant.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

import networkx as nx

from leaf_fields import algebra_audit, equations
from leaf_fields_projection import project
from planar_energy import coefficients


def bits(n):
    return product((0, 1), repeat=n)


def legal_checks(p):
    # Two triangles and a bridge. The imbalance is at vertex zero.
    edges = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 5), (5, 3)]
    vertices = set(range(6))
    b = (1, 0, 0, 0, 0, 0)
    full = defaultdict(list)
    for x in product(range(p), repeat=len(edges)):
        bx = [0] * 6
        for (u, v), t in zip(edges, x):
            bx[u] += t
            bx[v] -= t
        bad = tuple(i for i in vertices if (bx[i]-b[i]) % p)
        assert bad
        if len(bad) == 1:
            full[bad[0]].append(x)
    assert all(len(full[i]) == p**2 for i in vertices)
    # A primitive p-th root in F_7, for p in {2,3}.
    root = 6 if p == 2 else 2
    assert {pow(root, i, 7) for i in range(p)} == (
        {1, 6} if p == 2 else {1, 2, 4})
    legal = {}
    phases = 0
    for use in bits(len(edges)):
        S = tuple(i for i, t in enumerate(use) if t)
        graph = nx.Graph()
        graph.add_nodes_from(vertices)
        graph.add_edges_from(e for i, e in enumerate(edges) if not use[i])
        comps = sorted(nx.connected_components(graph), key=len, reverse=True)
        if len(comps[0]) <= 3:
            continue
        giant = comps[0]
        words = list(product(range(p), repeat=len(S)))
        # Compute legality by summing the original rows on small components.
        def cut(D, z):
            return sum(((edges[i][0] in D)-(edges[i][1] in D))*t
                       for i, t in zip(S, z)) % p == sum(b[u] for u in D) % p

        A = {z for z in words if all(cut(D, z) for D in comps[1:])}
        assert A
        for vertex in giant:
            actual = Counter(tuple(x[i] for i in S) for x in full[vertex])
            assert set(actual) == A and len(set(actual.values())) == 1
        legal[S] = A

        # Independently enumerate potentials normalized on the giant.
        gradients = {}
        for vals in product(range(p), repeat=len(comps)-1):
            u = [0]*6
            for D, a in zip(comps[1:], vals):
                for i in D:
                    u[i] = a
            label = tuple((u[edges[i][0]]-u[edges[i][1]]) % p for i in S)
            gradients[label] = pow(root, u[0], 7)
        for y in words:
            values = {pow(root, sum(a*t for a, t in zip(y, z)), 7) for z in A}
            if y in gradients:
                assert values == {gradients[y]}
            else:
                assert len(values) == p
            phases += 1
        assert len(gradients) * len(A) == len(words)

    nested = products = 0
    for U, A in legal.items():
        for S in legal:
            if not set(S) <= set(U):
                continue
            image = Counter(tuple(x[U.index(i)] for i in S) for x in A)
            assert set(image) == legal[S] and len(set(image.values())) == 1
            nested += 1
            # Disjoint blocks in opposite triangles, bridge left unexposed.
            if S and max(S) < 3 and 3 not in U:
                V = tuple(i for i in U if i not in S)
                if V and min(V) > 3:
                    assert A == {x+y for x in legal[S] for y in legal[V]}
                    products += 1
    # Independence does fail in general. Conditioning on one of two
    # incident nonbridge edges fixes the other at a degree-two vertex.
    assert len(legal[0, 1]) == len(legal[0,]) == len(legal[1,]) == p
    print("mod", p, "scopes", len(legal), "nested", nested,
          "character tests", phases, "product tests", products)


def cycle_leaves(p):
    """Check all scopes reached by both trees on a chorded 13-cycle."""
    # Cycle edge i goes from i to i+1. The last edge is a chord 5 -> 0.
    edges = [(i, (i+1) % 13) for i in range(13)] + [(5, 0)]
    stars = [tuple(j for j, uv in enumerate(edges) if i in uv) for i in range(13)]
    completions = {}
    for d in range(13):
        # The value on edge 12 and the chord determine the other edges.
        complete = []
        for back, chord in product(range(p), repeat=2):
            x = []
            last = back
            for i in range(13):
                incidence = chord*((i == 5)-(i == 0))
                last = (last+1-13*(i == d)-incidence) % p
                x.append(last)
            assert last == back
            x.append(chord)
            for i in range(13):
                value = sum(((a == i)-(b == i))*x[t]
                            for t, (a, b) in enumerate(edges))
                assert (value-1+13*(i == d)) % p == 0
            complete.append(x)
        completions[d] = complete

    def legal(scope):
        S = sorted(set(scope))
        graph = nx.Graph()
        graph.add_nodes_from(range(13))
        graph.add_edges_from(uv for i, uv in enumerate(edges) if i not in S)
        giant = max(nx.connected_components(graph), key=len)
        assert len(giant) >= 8
        images = [Counter(tuple(x[j] for j in S) for x in completions[d])
                  for d in giant]
        assert all(t == images[0] for t in images)
        return [dict(zip(S, row)) for row in images[0]]

    assert {tuple(x[i] for i in range(5)) for x in legal(range(5))} == {
        tuple((a+i) % p for i in range(5)) for a in range(p)}
    # M has a single one leaf. MX has one when edge 1 reads 1.
    # Check every vertex factor on each legal extension separately.
    for path in [(4,), (4, 1)]:
        for i, star in enumerate(stars):
            for x in legal(path+star):
                if len(path) == 1 or x[1] == 1:
                    assert sum(x[t]*((edges[t][0] == i)-(edges[t][1] == i))
                               for t in star) % p == 1
    # The extra factor X is forced true on legal extensions of the one leaf.
    assert all(x[0] == 0 for x in legal((4, 1, 0)) if x[1] == 1)
    # On a zero branch also query edge 0. Either X or row 1 is then
    # fully exposed and false, even on arbitrary points off the legal set.
    for x1, x0 in product(range(p), repeat=2):
        if x1 != 1:
            assert x0 != 0 or (x1-x0) % p != 1


def overlay(p):
    """Test the multiplication identity where pointwise equality fails.

    Use a 13-cycle with the chord 5 -> 0 and unit charges. The product
    of all vertex indicators is zero but admits a local one-leaf tree.
    For the extra factor [x_0=0], query x_1 first, then x_0 on all
    branches with x_1 != 1. The resulting tree function is [x_1=1].
    Restrict x_4. On S={0,...,4} the legal points are x_i=x_0+i.
    """
    cycle_leaves(p)
    assert 13 % p
    root = 6 if p == 2 else 2
    labels = list(product(range(p), repeat=5))
    zero = (0,)*5

    def indicator(i, a):
        return {tuple(t if h == i else 0 for h in range(5)):
                pow(p, -1, 7) * pow(root, (-t*a) % p, 7) % 7
                for t in range(p)}

    def convolve(A, B):
        out = Counter()
        for u, a in A.items():
            for v, b in B.items():
                out[tuple((x+y) % p for x, y in zip(u, v))] += a*b
        return {u: a % 7 for u, a in out.items() if a % 7}

    def reduce_shift(A, w):
        # Normalize at the giant (u_0=u_5=...=u_12=0) using gradients,
        # without directly evaluating the function on the legal points.
        out = [0]*p
        for y, a in A.items():
            z = [(i+j) % p for i, j in zip(y, w)]
            rep = sum(z) % p
            z[0] -= rep
            charge = u = 0
            for diff in z:
                u = (u-diff) % p
                charge += u
            assert u == 0
            out[rep] = (out[rep]+a*pow(root, charge, 7)) % 7
        return out

    for r in range(p):
        rho = indicator(4, r)
        lhs = convolve(rho, indicator(1, 1))
        rhs = convolve(rho, indicator(0, 0))
        assert lhs != rhs and any(reduce_shift(rho, zero))
        for w in labels:
            assert reduce_shift(lhs, w) == reduce_shift(rhs, w)
        # Replacing 1 by the wrong value must break the test for a suitable r.
        if r == 4 % p:
            wrong = convolve(rho, indicator(1, 0))
            assert reduce_shift(wrong, zero) != reduce_shift(rhs, zero)
    print("mod", p, "shifted overlays", p*len(labels))


def xor_ports():
    triple = {}
    for x, y, z in bits(3):
        triple[x, y, z] = sum(x+a+b == y+b+c == (1-z)+c+a == 1
                              for a, b, c in bits(3))
        assert triple[x, y, z] == int(z == x ^ y)
    relation = {}
    for a, b, c, d in bits(4):
        relation[a, b, c, d] = sum(
            triple[a, b, t]*triple[t, b, c]*triple[a, t, d] for t in (0, 1))
        assert relation[a, b, c, d] == int((a, b) == (c, d))
    return {row for row, n in relation.items() if n}


def swap(G):
    """Expand a swap. Return its four exterior nodes in cyclic order."""
    def node(typ):
        i = len(G)
        G.add_node(i, typ=typ)
        return i

    def gate(x, y, z=None):
        X, Y, Z = (node("E") for _ in range(3))
        G.add_edges_from([(X, Y), (Y, Z), (Z, X), (x, X), (y, Y)])
        if z is not None:
            G.add_edge(Z, z)
        G.nodes[Z]["negout"] = True
        return Z

    a, b, t = (node("J") for _ in range(3))
    gate(a, b, t)
    return a, b, gate(t, b), gate(a, t)


def read_network(G):
    """Represent every edge by a Boolean name. External degree-one nodes
    become free names. Return signed E constraints and junction triples."""
    ends = {}
    for a, b in G.edges:
        ends[a, b] = ends[b, a] = len(ends)//2
    E, J = [], []
    for i, attrs in G.nodes(data=True):
        if attrs["typ"] == "port":
            continue
        ns = list(G[i])
        assert len(ns) == 3
        row = tuple(ends[i, j] for j in ns)
        if attrs["typ"] == "J":
            J.append(row)
        else:
            # Z of a triangle meets its two siblings before its output wire.
            E.append((row, 1 if attrs.get("negout") else attrs.get("mask", 0)))
    return E, J, ends


def mixed(E, J, ports):
    """Length-two signed disks, directly from the formulas of Section 7."""
    index = dict(zip(ports, range(len(ports))))
    n = len(ports)
    tests = []
    wires = []
    pins = []

    def fresh():
        nonlocal n
        n += 1
        return n - 1

    def plug(name, x):
        if name in index:
            wires.append((index.pop(name), x))
        else:
            index[name] = x

    def twice(scope, mask=0, h=2):
        tests.extend([(scope, mask, h)] * 2)

    def tri(scope, mask):
        twice(scope, mask)
        for i, j in combinations(range(3), 2):
            equal_sign = ((mask >> (2-i)) ^ (mask >> (2-j))) % 2 == 0
            twice((scope[i], scope[j], fresh()), 4*equal_sign)

    for row in J:
        x = fresh()
        for edge in row:
            plug(edge, x)
    for row, mask in E:
        a, b, f = [tuple(fresh() for _ in range(3)) for _ in range(3)]
        tri(f, mask)
        signs = [int(bool(mask & z)) for z in (4, 2, 1)]
        for i, edge in enumerate(row):
            plug(edge, a[i])
            u, w, z, t, l, r = (fresh() for _ in range(6))
            j = (i+1) % 3
            tri((u, w, z), 4*signs[i]+2*signs[j]+1)
            wires.extend([(a[i], b[i]), (b[i], f[i]), (a[i], u),
                          (b[j], w), (t, z)])
            pins.extend([l, r])
            twice((l, r, t), 0, 0)
            twice((l, r, t), 1, 0)
            twice((l, r, t))
            twice((l, t, fresh()), 4)
            twice((r, t, fresh()), 4)
    assert not index
    for x, y in wires:
        scope = (x, y, fresh())
        twice(scope)
        tests.extend([(scope, mask, 2) for mask in (2, 3)])
    return n, tests, set(pins)


def check_mixed(E, J, ports, goal):
    n, rows, leaves = mixed(E, J, ports)
    q, j = len(E), len(J)
    e = 33*q+(3*(q+j)+len(ports))//2
    assert n == 27*q+j+len(ports)+e and len(rows) == 4*e-10*q
    if not ports:
        assert algebra_audit(n, rows) <= 20
    # Walsh expansion obtained directly from the pivot equations.
    terms = coefficients(equations(n, rows))
    assert terms.pop(()) == 4*(2*e-2*q)
    assert all(len(s) <= 2 and abs(c) == 4 for s, c in terms.items())
    assert {s[0] for s in terms if len(s) == 1} == leaves
    assert all(terms[x,] == 4 for x in leaves)
    pair = nx.Graph(s for s in terms if len(s) == 2)
    raw = nx.Graph(edge for scope, _, _ in rows for edge in combinations(scope, 2))
    assert len(pair) == n and pair.number_of_edges() == 2*e
    assert nx.is_connected(pair) and nx.is_bipartite(pair)
    assert nx.check_planarity(pair)[0] and nx.check_planarity(raw)[0]
    assert max(dict(pair.degree()).values()) == 3
    assert {i for i in pair if pair.degree(i) == 1} == leaves | set(range(len(ports)))
    # Eliminate every hidden bit by direct table joins, trying both pivots.
    constraints, peak = project(len(ports), n, rows)
    actual = {word for word in bits(len(ports)) if all(
        tuple(word[i] for i in s) in table for s, table in constraints.items())}
    assert actual == goal, (actual, goal)
    return n, len(rows), peak


def disk_checks():
    for mask in range(8):
        signs = tuple(map(int, f"{mask:03b}"))
        goal = {z for z in bits(3) if sum(a ^ b for a, b in zip(z, signs)) == 1}
        size = check_mixed([((0, 1, 2), mask)], [], [0, 1, 2], goal)
    print("eight signed disks (bits, windows, largest join)", size)
    graph = nx.Graph()
    exterior = swap(graph)
    for i in exterior:
        graph.add_node(i+12, typ="port")
        graph.add_edge(i, i+12)
    E, J, ends = read_network(graph)
    ext = [ends[i, i+12] for i in exterior]
    print("swap", check_mixed(E, J, ext, xor_ports()))
    graph = nx.complete_graph(4)
    counts = Counter()
    for q in range(1, 5):
        for i in graph:
            graph.nodes[i]["typ"] = "E" if i < q else "J"
        E, J, _ = read_network(graph)
        for mask in range(8):
            E[0] = E[0][0], mask
            goal = {() for x in bits(6)
                    if all(sum(x[a] ^ int(bool(k & b))
                               for a, b in zip(s, (4, 2, 1))) == 1 for s, k in E)
                    and all(x[a] == x[b] == x[c] for a, b, c in J)}
            check_mixed(E, J, [], goal)
            counts[bool(goal)] += 1
    print("closed K4 projections", dict(counts))


def walks(rot):
    seen = set()
    for a in rot:
        for b in rot[a]:
            if (a, b) in seen:
                continue
            u, v = a, b
            face = []
            while (u, v) not in seen:
                seen.add((u, v))
                face.append(u)
                u, v = v, rot[v][rot[v].index(u)-1]
            assert (u, v) == (a, b)
            yield face


def socket_rotations():
    # One K4 with one E vertex, replaced by its socket disk. Retain
    # cubic corners and center, suppress pendants but keep socket nodes.
    graph = nx.Graph()
    graph.add_edges_from([(0, 1), (1, 2), (2, 0)])
    for i in range(3):
        graph.add_edges_from([(i, i+3), (6, i+3),
                              (i+3, i+7), (i+7, (i+1) % 3+3)])
    best = 100
    planar = 0
    orders = {}
    for i in graph:
        a, *rest = graph[i]
        orders[i] = [(a, *seq) for seq in permutations(rest)]
    trials = 0
    for system in product(*orders.values()):
        trials += 1
        rotations = dict(zip(orders, system))
        faces = list(walks(rotations))
        if len(faces) != 2+graph.number_of_edges()-len(graph):
            continue
        planar += 1
        sockets = {7, 8, 9}
        hits = [set(face) & sockets for face in faces]
        best = min(best, min(k for k in range(1, len(faces)+1)
                             if any(set.union(*terms) == sockets
                                    for terms in combinations(hits, k))))
    assert best == 3 and planar
    print("socket rotations", trials, "plane", planar, "minimum", best)


def strip(formula):
    """Build the whole cubic plane graph, with an explicit rotation system."""
    v = max(abs(x) for clause in formula for x in clause)
    m = len(formula)
    assert {abs(x) for clause in formula for x in clause} == set(range(1, v+1))
    triples = []
    for i, clause in enumerate(formula):
        u = [v+1+i+t*m for t in range(3)]
        w = [v+1+i+(3+t)*m for t in range(3)]
        triples.extend([u]*3)
        for a, b, c in zip(u, clause, w):
            triples.extend([(a, -b, c)]*3)
    labels = [abs(x) for row in triples for x in row]
    wires = sorted(range(len(labels)), key=labels.__getitem__)
    G = nx.Graph()
    rot = {}
    rings = {}
    for name in range(1, v+6*m+1):
        ring = [i for i in wires if labels[i] == name]
        assert len(ring) >= 3
        G.add_nodes_from(ring, typ="J")
        nx.add_cycle(G, ring)
        rings[name] = ring
        for i, x in enumerate(ring):
            rot[x] = [ring[i-1], ring[(i+1) % len(ring)], None]
    inv = sum(a > b for a, b in combinations(wires, 2))
    tail = {i: i for i in wires}
    boxes = []

    def exterior(i, a, b):
        rot[i] = [a, None, b]

    def connect(i, j):
        G.add_edge(i, j)
        rot[i][rot[i].index(None)] = j

    for dest in range(len(wires)):
        i = wires.index(dest)
        while i > dest:
            left, right = wires[i-1:i+1]
            start = len(G)
            a, b, c, d = swap(G)
            t = start+2
            for first in (start+3, start+6, start+9):
                for z in range(3):
                    x = first+z
                    adj = (first+(z-1) % 3, first+(z+1) % 3)
                    exterior(x, *adj)
                    extra = set(G[x])-set(adj)
                    if extra:
                        rot[x][1], = extra
            rot[t] = [start+6, start+10, start+5]
            rot[a] = [start+9, tail[left], start+3]
            rot[b] = [start+4, tail[right], start+7]
            connect(tail[left], a)
            connect(tail[right], b)
            boxes.append((a, b, c, d))
            tail[left], tail[right] = c, d
            wires[i-1], wires[i] = right, left
            i -= 1
    assert inv == len(boxes)
    bottom = []
    for i, row in enumerate(triples):
        x = len(G)
        bottom.append(x)
        G.add_node(x, typ="E", mask=sum(b for b, a in zip((4, 2, 1), row) if a < 0))
        rot[x] = [tail[3*i+t] for t in range(3)]
        for y in rot[x]:
            connect(y, x)
    assert all(len(rot[i]) == 3 and set(rot[i]) == set(G[i]) for i in G)
    assert nx.is_connected(G) and not nx.has_bridges(G)
    assert not list(nx.articulation_points(G))
    q, j = 12*m+9*inv, 36*m+3*inv
    assert Counter(nx.get_node_attributes(G, "typ").values()) == {"E": q, "J": j}
    faces = list(walks(rot))
    assert len(faces) == 2+(q+j)//2
    junctions = {i for i in G if G.nodes[i]["typ"] == "J"}
    sub = G.subgraph(junctions)
    assert len(nx.cycle_basis(sub)) == v+6*m
    unmarked = [set(f) for f in faces if set(f) <= junctions]
    assert sorted(map(sorted, unmarked)) == sorted(map(sorted, rings.values()))
    f = len(faces)-len(unmarked)
    assert f == 2+18*m-v+6*inv

    # Collapse the verified four-port relations on actual external edges,
    # using the graph, independently of the permutation's labels.
    uf = nx.utils.UnionFind()
    for ring in rings.values():
        uf.union(*ring)
    for a, b, c, d in boxes:
        uf.union(a, c)
        uf.union(b, d)
    for x, y in G.edges:
        if x not in bottom and y not in bottom:
            if x < len(labels) or y < len(labels) or (
                    (x-len(labels))//12 != (y-len(labels))//12):
                uf.union(x, y)
    names = {uf[ring[0]]: name-1 for name, ring in rings.items()}
    assert len(names) == v+6*m
    tests = [(tuple(names[uf[y]] for y in G[x]), G.nodes[x]["mask"]) for x in bottom]
    projected = set()
    nae = False
    for assignment in bits(v+6*m):
        exact = True
        for row, mask in tests:
            value = sum(assignment[i] ^ int(bool(mask & z))
                        for i, z in zip(row, (4, 2, 1)))
            if value in (0, 3):
                break
            exact &= value == 1
        else:
            nae = True
            if exact:
                projected.add(assignment[:v])
    source = {x for x in bits(v) if all(any(x[abs(z)-1] == (z > 0) for z in C)
                                        for C in formula)}
    assert nae and projected == source
    print("strip", formula, "swaps", inv, "vertices", len(G),
          "cover", f, "solutions", len(source))


if __name__ == "__main__":
    assert __debug__
    for prime in (2, 3):
        legal_checks(prime)
        overlay(prime)
    disk_checks()
    socket_rotations()
    strip([(1, 1, 1)])
    strip([(1, 1, 1), (-1, -1, -1)])
    strip([(1, -2, 3), (-1, 2, 2)])
