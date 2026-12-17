"""Replay contracted witnesses on cubic chains and compare with uncontracted matching."""
from random import Random

import networkx as nx

from mod3_pin_deficit import components, replay
from mod3_pin_fixed_deficit_nonplanar_checks import build
from mod3_pin_matching import residual
from mod3_pin_matching_checks import physical
from mod3_pin_pair_two_ports import decide, patch
from mod3_restricted_weights import decode_restricted


def chains(rows,pins,k):
    tag,(facts,clauses)=residual(rows,pins)
    assert tag=="RESIDUAL"
    [(_, (L,R,T,P))]=list(components(rows,facts,clauses))
    status,w,(size,steps)=decide(L,R,P,T)
    assert status=="SAT" and size<=15 and (steps>0)==(k>0)
    z=tuple(facts.get(v,int(v in w)) for v in range(len(rows)))
    assert replay(rows,pins,status,z)
    for forced_trip in T:
        # Exercise every triple complement, including the boundary-consuming regime.
        T1={forced_trip:T[forced_trip]}
        a=decide(L,R,P,T1)
        assert a[0]==decide(L,R,P,T1,reduce=False)[0]=="SAT"
        z=tuple(facts.get(v,int(v in a[1])) for v in range(len(rows)))
        assert replay(rows,pins,"SAT",z)
    print("modules",k,"nodes",len(L)+len(R),"remaining",size,"steps",steps)


def random_controls():
    rng=Random(1706)
    count=0
    # Deliberately plant a 2-port block, including both-state and one-state cases.
    for i in range(500):
        L=set(range(7));R=set(range(7,11))
        T={0:(0,1,2),1:(1,2,3),2:(0,2,4)}
        g=nx.Graph()
        g.add_nodes_from(sorted(L|R))
        for l in range(5):
            for r in range(7,9):
                if rng.randrange(2):g.add_edge(l,r)
        for l in (5,6):
            for r in (9,10):
                if rng.randrange(2):g.add_edge(l,r)
        g.add_edge(5,7);g.add_edge(4,9)
        P={v+len(T):edge for v,edge in enumerate(sorted((l,r) for l in L for r in g[l]))}
        status,w,st=decide(L,R,P,T)
        want,_,_=decide(L,R,P,T,reduce=False)
        assert status==want
        if w is not None:
            active=[l for j in w for l in (P[j] if j in P else T[j])]
            assert len(active)==len(set(active))==len(L|R)
        count+=bool(st[1])
    assert count>20
    print("random controls 500, contracted",count)
    # A perfect matching is impossible with both external edges selected here.
    g=nx.Graph([(0,2),(1,3),(0,5),(4,3)])
    edge,zero,two=patch(g,{0,1,4},{2,3,5},{0,1,2,3},set())
    assert edge==(4,5) and zero is not None and two is None


if __name__=="__main__":
    random_controls()
    for k in (0,1,2,6):
        chains(build(k),{},k)
    _, (n,w)=physical(build(1),())
    rows,pins=decode_restricted(n,reversed(list(w)))
    print("physical columns",n)
    chains(rows,pins,1)
