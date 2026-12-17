"""Exact integer representation of planar, simple bipartite pair supports."""
import networkx as nx

from mod3_pin_matroid_degree_two import solve_matrix


def circulation(right_count, neighbors):
    supports = [tuple(sorted(set(ns))) for ns in neighbors]
    L = len(supports)
    graph = nx.Graph()
    graph.add_nodes_from(range(L + right_count))
    graph.add_edges_from((l, L+r) for l, ns in enumerate(supports) for r in ns)
    planar, embedding = nx.check_planarity(graph)
    if not planar:
        return supports, None
    face = {}
    seen = set()
    count = 0
    for u, v in embedding.edges():
        if (u, v) in seen:
            continue
        walk = embedding.traverse_face(u, v, seen)
        for a, b in zip(walk, walk[1:] + walk[:1]):
            face[a, b] = count
        count += 1
    dual = [[] for _ in range(count)]
    weights = {}
    for l, ns in enumerate(supports):
        for r in ns:
            edge = (l, r)
            weights[edge] = 0
            f, g = face[l, L+r], face[L+r, l]
            if f != g:
                dual[f].append((g, edge, -1))
                dual[g].append((f, edge, 1))
    visited = set()
    sizes = [1] * count
    for root in range(count):
        if root in visited:
            continue
        visited.add(root)
        order = [root]
        parent = {}
        for f in order:
            for g, edge, sign in dual[f]:
                if g not in visited:
                    visited.add(g)
                    parent[g] = (f, edge, sign)
                    order.append(g)
        for g in reversed(order[1:]):
            f, edge, sign = parent[g]
            weights[edge] = sign * sizes[g]
            sizes[f] += sizes[g]
    return supports, weights


def matrix(right_count, neighbors):
    supports, weights = circulation(right_count, neighbors)
    if weights is None:
        return supports, None
    shift = -min(0, min(weights.values(), default=0))
    a = [[0] * len(supports) for _ in range(right_count)]
    for (l, r), weight in weights.items():
        a[r][l] = 1 << (weight + shift)
    return supports, a


def solve(right_count, neighbors, triples, q_cap=3):
    d = len(neighbors) - right_count
    if d < 0 or d % 3 or d // 3 > len(triples):
        return "UNSAT", None
    if d // 3 > q_cap:
        return "UNKNOWN", None
    supports, a = matrix(right_count, neighbors)
    if a is None:
        return "UNKNOWN", None
    return solve_matrix(right_count, supports, triples, a)
