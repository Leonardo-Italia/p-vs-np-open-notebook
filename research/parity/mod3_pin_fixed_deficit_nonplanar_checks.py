"""One triple needed, arbitrarily many independent nonplanarity obstructions."""
from collections import Counter
from itertools import combinations

import networkx as nx

from mod3_pin_deficit import components, cubic, replay, solve
from mod3_pin_matching import residual
from mod3_pin_matching_checks import physical
from mod3_restricted_weights import decode_restricted


def build(k):
    # Positive-deficit base, as in the q=1 cubic nonplanarity control.
    base = [(l,r) for l in range(3) for r in range(3) if l != r]
    base += [(l,l+3) for l in range(3)]
    base += [(l+3,r) for l in range(3) for r in (l,l+3)]
    base += [(l+6,l+3) for l in range(3)]
    edges=Counter(base)
    # Right and left numbering are each consecutive in their own part.
    tail=(6,3)
    for i in range(k):
        l0,r0=9+5*i,6+5*i
        module=[(l,r) for l in range(3) for r in range(3) if (l,r)!=(0,0)]
        module += [(0,3),(3,3),(3,4),(4,4),(4,0),(3,3),(4,4)]
        edges.update((l+l0,r+r0) for l,r in module)
        # One copy of the input port is sacrificial; one remains in the subdivision.
        h=(l0+3,r0+3)
        edges[tail]-=1
        edges[h]-=1
        edges[tail[0],h[1]]+=1
        edges[h[0],tail[1]]+=1
        tail=(l0+4,r0+4)
    copies=list(sorted(edges.elements()))
    triples=[(6,7,8),(6,7,8),(3,4,5)]
    left=[tuple([v for v,(j,r) in enumerate(copies) if j==l] +
                [len(copies)+i for i,t in enumerate(triples) if l in t])
          for l in range(9+5*k)]
    right=[tuple(v for v,(l,j) in enumerate(copies) if j==r) for r in range(6+5*k)]
    return left+right+right


def audit(rows,pins,k,raw_order=True):
    assert cubic(rows)
    tag,(facts,clauses)=residual(rows,pins)
    assert tag=="RESIDUAL"
    [(_, (L,R,tri,pair_vars))]=list(components(rows,facts,clauses))
    assert (len(L),len(R),len(tri),len(pair_vars))==(9+5*k,6+5*k,3,18+15*k)
    rs=set(R)
    g=nx.Graph(pair_vars.values())
    assert nx.is_connected(g)
    # Match after selecting each actual triple, forcing each incidence in turn.
    live=set()
    for holes in tri.values():
        for l,r in g.edges():
            if l in rs:
                l,r=r,l
            if l in holes:
                continue
            sub=g.copy()
            sub.remove_nodes_from(set(holes)|{l,r})
            m=nx.bipartite.hopcroft_karp_matching(sub,top_nodes=rs-{r})
            if len(m)==2*(len(R)-1):
                live.add(frozenset((l,r)))
    assert len(live)==g.number_of_edges()
    assert all(frozenset(pair) in live for pair in pair_vars.values())
    assert not nx.check_planarity(g)[0]
    if raw_order:
        # Coalesced blocks have disjoint Kuratowski certificates on disjoint node sets.
        pos={tuple(sorted(c)):i for i,c in enumerate(clauses)}
        lraw=tuple(pos[tuple(sorted(c))] for c in rows[:len(L)])
        rraw=tuple(pos[tuple(sorted(c))] for c in rows[len(L):len(L)+len(R)])
        for j in range(k+1):
            ll=lraw[:9] if not j else lraw[9+5*(j-1):9+5*j]
            rr=rraw[:6] if not j else rraw[6+5*(j-1):6+5*j]
            part=g.subgraph(ll+rr)
            assert not nx.check_planarity(part)[0]
    else:
        assert k==1
        found=False
        for e,f in combinations(list(g.edges()),2):
            h=g.copy()
            h.remove_edges_from((e,f))
            sides=list(nx.connected_components(h))
            if sum(not nx.check_planarity(h.subgraph(side))[0]
                                    for side in sides)>=2:
                found=True
                break
        assert found
    status,w=solve(rows,pins,cap=1)
    assert status=="SAT" and replay(rows,pins,status,w)
    print("q=1 modules",k,"pair nodes",len(g),"live simple edges",len(live),
          "pair variables",len(pair_vars),"status",status)


if __name__=="__main__":
    for k in (0,1,2,6):
        audit(build(k),{},k)
    _, (n,w)=physical(build(1),())
    rows,pins=decode_restricted(n,reversed(list(w)))
    print("physical columns",n)
    audit(rows,pins,1,raw_order=False)
