"""Audit Note 23 by comparing the entire projected Boolean relation.

Only the generators are shared with leaf_fields. This finite check knows
the IDs of the source variables. It does not read or count physical weights.
"""
from heapq import heappop, heappush
from itertools import product
from random import Random

import networkx as nx

from leaf_fields import mixed, pure


def words(n):
    return product((0, 1), repeat=n)


def legal(mask, charge):
    """Eliminate the private pivot directly in the defining equation."""
    signs = f"{mask:03b}"
    allowed = set()
    for word in words(3):
        value = sum(1 - x if s == "1" else x for s, x in zip(signs, word))
        if any((value + z) % 3 == charge for z in (0, 1)):
            allowed.add(word)
    return allowed


def project(q, n, tests):
    """Eliminate all free bits except the first q, by joins and projections."""
    tables = {}
    incident = [set() for _ in range(n)]
    heap = []

    def add(scope, relation):
        if scope in tables:
            tables[scope].intersection_update(relation)
        else:
            tables[scope] = relation
            for i in scope:
                incident[i].add(scope)

    def enqueue(i):
        if i >= q and incident[i]:
            degree = len(set().union(*incident[i]))
            heappush(heap, (degree, i))

    for scope, mask, charge in tests:
        add(scope, legal(mask, charge))
    for i in range(q, n):
        enqueue(i)

    eliminated = peak = 0
    while heap:
        size, pivot = heappop(heap)
        variables = set().union(*incident[pivot])
        if size != len(variables):
            continue  # stale entry
        assert pivot in variables and size <= 10
        peak = max(peak, size)
        remaining = tuple(sorted(variables - {pivot}))
        order = (pivot, *remaining)
        factors = []
        for scope in tuple(incident[pivot]):
            indices = tuple(order.index(i) for i in scope)
            factors.append((indices, tables.pop(scope)))
            for i in scope:
                incident[i].remove(scope)
        projection = {
            word[1:] for word in words(size)
            if all(tuple(word[i] for i in indices) in relation
                   for indices, relation in factors)
        }
        add(remaining, projection)
        eliminated += 1
        for i in remaining:
            enqueue(i)
    assert eliminated == n - q
    assert all(i < q for scope in tables for i in scope)
    return tables, peak


def join_graphs(blocks):
    graph = nx.disjoint_union_all(blocks)
    offset = 0
    for block in blocks[:-1]:
        offset += len(block)
        a, b = offset - 2, offset
        graph.remove_edge(a, a + 1)
        graph.remove_edge(b, b + 1)
        graph.add_edges_from(((a, b), (a + 1, b + 1)))
    return graph


def sources():
    rng = Random(519)
    cubes = [nx.cubical_graph() for _ in range(3)]
    p = nx.circular_ladder_graph(6)
    graphs = [nx.circular_ladder_graph(i) for i in (4, 6, 8, 10, 12)]
    graphs.extend((join_graphs(cubes), join_graphs([p, p]),
                   nx.disjoint_union_all([p, p]),
                   nx.disjoint_union_all([p, *cubes[:2]])))
    for graph in graphs:
        assert nx.check_planarity(graph)[0]
        color = nx.bipartite.color(graph)
        left = [i for i in graph if color[i]]
        right = [i for i in graph if not color[i]]
        rng.shuffle(left)
        rng.shuffle(right)
        yield [tuple(left.index(i) for i in rng.sample(list(graph[j]), 3))
               for j in right]


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    cases = checked = 0
    for source in sources():
        q = len(source)
        for length in (0, 2, 4, 6):
            n, tests = mixed(source, length) if length else pure(source)
            tables, peak = project(q, n, tests)
            total = 0
            for word in words(q):
                direct = all(sum(word[i] for i in row) == 1 for row in source)
                projected = all(tuple(word[i] for i in s) in relation
                                for s, relation in tables.items())
                assert direct == projected, (source, length, word)
                total += projected
                checked += 1
            cases += 1
            print("q, length (0 for pure), peak, solutions", q, length, peak, total)
    assert (cases, checked) == (36, 136512)
    print("reductions and source words checked", cases, checked)


if __name__ == "__main__":
    main()
