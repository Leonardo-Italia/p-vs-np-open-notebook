"""Nonplanar positive-deficit pair support in the duplicated cubic core."""
from itertools import permutations
import networkx as nx

from mod3_pin_deficit import components, cubic, replay, solve as exact_deficit
from mod3_pin_matching import residual
from mod3_pin_matching_checks import physical
from mod3_pin_matroid_planar import matrix
from mod3_restricted_weights import decode_restricted


def build(k=1):
    # Subdivide each diagonal of K3,3 twice. The detour is L_i,R_{i+3},L_{i+3},R_i.
    local = [tuple(j for j in range(3) if j!=i)+(i+3,) for i in range(3)]
    local += [(i,i+3) for i in range(3)] + [(i+3,) for i in range(3)]
    neighbors = [tuple(6*b+r for r in adj) for b in range(k) for adj in local]
    triples = [tuple(9*b+i for i in (6,7,8)) for b in range(k) for _ in range(2)]
    triples += [(9*b+3,9*b+4,9*((b+1)%k)+5) for b in range(k)]
    ev = {(l,r):i for i,(l,r) in enumerate(
        (l,r) for l, row in enumerate(neighbors) for r in row)}
    left = [tuple([ev[l,r] for r in adj] +
                  [len(ev)+i for i,t in enumerate(triples) if l in t])
            for l,adj in enumerate(neighbors)]
    right = [tuple(v for (l,r),v in ev.items() if r==z) for z in range(6*k)]
    return left+right+right


def audit(rows,pins):
    assert cubic(rows)
    tag,(facts,clauses)=residual(rows,pins)
    assert tag=="RESIDUAL"
    [(_, (L,R,tri,pair_vars))]=list(components(rows,facts,clauses))
    assert (len(L),len(R),len(tri),len(pair_vars))==(9,6,3,18)
    li={l:i for i,l in enumerate(L)}
    ri={r:i for i,r in enumerate(R)}
    ns=[[] for _ in L]
    for v,(l,r) in pair_vars.items():
        if l not in li:
            l,r=r,l
        ns[li[l]].append(ri[r])
    assert matrix(len(R),ns)[1] is None
    graph=nx.Graph((l,len(L)+r) for l,adj in enumerate(ns) for r in adj)
    # Independent Kuratowski check here: strip leaves, suppress degree-two paths.
    keep=nx.k_core(graph,k=2)
    for u in list(keep):
        if keep.degree(u)==2:
            a,b=tuple(keep[u])
            assert not keep.has_edge(a,b)
            keep.remove_node(u)
            keep.add_edge(a,b)
    assert nx.is_isomorphic(keep,nx.complete_bipartite_graph(3,3))
    allowed=set()
    nmatch=0
    solution_live=set()
    solution_count=0
    candidate_holes={frozenset(li[l] for l in t) for t in tri.values()}
    for p in permutations(range(len(L)),len(R)):
        if all(r in ns[l] for r,l in enumerate(p)):
            allowed.update((l,r) for r,l in enumerate(p))
            nmatch+=1
            if frozenset(range(len(L)))-set(p) in candidate_holes:
                solution_live.update((l,r) for r,l in enumerate(p))
                solution_count+=1
    assert len(allowed)==len(pair_vars)
    assert solution_live==allowed
    status,w=exact_deficit(rows,pins,cap=1)
    assert status=="SAT" and replay(rows,pins,status,w)
    print("q",1,"right-saturating matchings",nmatch,
          "live pair edges",len(allowed),"solution pair patterns",solution_count,"decision",status)


def growth(k):
    rows=build(k)
    assert cubic(rows)
    tag,(facts,clauses)=residual(rows,{})
    assert tag=="RESIDUAL"
    [(_, (L,R,tri,pair_vars))]=list(components(rows,facts,clauses))
    assert (len(L),len(R),len(tri),len(pair_vars))==(9*k,6*k,3*k,18*k)
    graph=nx.Graph(pair_vars.values())
    parts=list(nx.connected_components(graph))
    assert len(parts)==k
    assert all(not nx.check_planarity(graph.subgraph(part))[0] for part in parts)
    # Two global triple regimes. In each, every remaining pair block is
    # independent; enumerate its perfect matchings and their edge union.
    live=set()
    R=set(R)
    for leaf_regime in (True,False):
        selected=[(v,t) for v,t in sorted(tri.items())
                  if v in (set(sorted(tri)[:2*k:2]) if leaf_regime else set(sorted(tri)[2*k:]))]
        assert len(selected)==k
        holes={l for _,t in selected for l in t}
        assert len(holes)==3*k
        for part in parts:
            right=sorted(R & part)
            left=sorted(part-R-holes)
            feasible=[p for p in permutations(left)
                      if all(graph.has_edge(l,r) for r,l in zip(right,p))]
            assert feasible
            for p in feasible:
                live.update(frozenset((l,r)) for r,l in zip(right,p))
    assert live=={frozenset(edge) for edge in pair_vars.values()}
    print("connected growth",k,"q",k,"nonplanar pair blocks",len(parts),
          "solution-live pair edges",len(live))


if __name__=="__main__":
    raw=build()
    audit(raw,{})
    _, (n,w)=physical(raw,())
    rows,pins=decode_restricted(n,reversed(list(w)))
    print("physical columns",n)
    audit(rows,pins)
    for k in (2,3,7):
        growth(k)
