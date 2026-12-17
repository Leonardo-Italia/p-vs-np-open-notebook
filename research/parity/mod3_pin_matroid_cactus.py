"""A sign-consistent {0,±1} representation for bipartite cactus pair supports."""
import networkx as nx

from mod3_pin_matroid_degree_two import solve_matrix


def matrix(right_count, neighbors):
    supports = [tuple(sorted(set(ns))) for ns in neighbors]
    L = len(supports)
    graph = nx.Graph()
    graph.add_nodes_from(range(L+right_count))
    a = [[0]*L for _ in range(right_count)]
    for l, ns in enumerate(supports):
        for r in ns:
            a[r][l] = 1
            graph.add_edge(l,L+r)
    for block in nx.biconnected_component_edges(graph):
        if len(block)==1:
            continue
        degrees = {}
        for u,v in block:
            degrees[u] = degrees.get(u,0)+1
            degrees[v] = degrees.get(v,0)+1
        if any(d!=2 for d in degrees.values()):
            return supports,None
        l,r=min((min(u,v),max(u,v)-L) for u,v in block)
        a[r][l]=(-1)**(len(block)//2-1)
    return supports,a


def solve(right_count, neighbors, triples, q_cap=3):
    d=len(neighbors)-right_count
    if d<0 or d%3 or d//3>len(triples):
        return "UNSAT",None
    if d//3>q_cap:
        return "UNKNOWN",None
    support,a=matrix(right_count,neighbors)
    if a is None:
        return "UNKNOWN",None
    return solve_matrix(right_count,support,triples,a)
