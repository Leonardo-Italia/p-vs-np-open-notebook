"""Brute-force checks and pin-compiled matching controls."""
from itertools import product
from random import Random

import networkx as nx
from integration import bipartite
from mod3_physical import compiled
from mod3_pin_decide import decide
from mod3_pin_matching import replay, residual, solve, solve_weights
from mod3_pinned_checks import preplanar
from mod3_restricted_checks import direct


def physical(rows, at):
    n = len(rows)
    g = nx.Graph((v, n+i) for i, row in enumerate(rows) for v in row)
    factors = []
    for _ in range(3):
        m = nx.bipartite.hopcroft_karp_matching(g, top_nodes=range(n))
        factors.append({v:m[v]-n for v in range(n)})
        g.remove_edges_from((v, m[v]) for v in range(n))
    p = bipartite(rows, factors, None)[0]
    return p, compiled(preplanar(p, {14*v+1:[0] for v in at}))


def main():
    rng = Random(1708)
    checked = {}
    for n in (3, 5, 6, 8, 9):
        for _ in range(90):
            rr = [tuple(rng.sample(range(n), 3)) for i in range(n)]
            pp = tuple(((i,), rng.choice((1,2))) for i in range(n) if rng.random()<.30)
            s, cert = solve(rr, pp)
            checked[s] = checked.get(s, 0) + 1
            if s != "UNKNOWN":
                truth = any(all(sum(z[v] for v in r)==1 for r in rr)
                            and all(mask & (1<<z[v]) for (v,),mask in pp)
                            for z in product((0,1), repeat=n))
                assert truth == (s=="SAT") and replay(rr, pp, s, cert)
    assert len(checked)==3
    print(checked)
    for k, expected in ((2, 2), (3, 0)):
        # K_{2,k}: left rows occur once, right rows twice after pins.
        if k == 3:
            rows = [(0,1,2),(3,4,5)] + [(i,i+3,p) for p in (6,7) for i in range(3)]
            at = (6,7)
        else:
            rows = [(0,1,4),(2,3,5),(0,2,4),(1,3,4),(0,2,5),(1,3,5)]
            at = (4,5)
        pins = tuple(((v,),1) for v in at)
        assert decide(rows,pins)[0]=="UNKNOWN"
        status, cert = solve(rows,pins)
        assert status==("SAT" if expected else "UNSAT") and replay(rows,pins,status,cert)
        if expected == 0:
            assert cert[0]=="barrier" and cert[1]
            assert not replay(rows,pins,"UNSAT",("barrier",tuple(range(10))))
            assert not replay(rows,pins,"UNSAT",("barrier",cert[1]+(cert[1][0],)))
        p,(n, weights)=physical(rows,at)
        assert direct(p,{14*v+1:[0] for v in at})==expected
        ws=list(weights)
        assert solve_weights(n, reversed(ws))[0]==status
        assert solve_weights(n, ((1<<i)|(1<<j) for i,j in ws))[0]==status
        print("Physical",k,n,expected,status,cert)
    old = [(1,2,4),(0,3,2),(3,1,0),(5,0,3),(4,5,1),(2,4,5)]
    assert solve(old, (((2,),1),))[0]=="UNKNOWN"
    assert solve_weights(3,(3,6))==("UNKNOWN",None)


if __name__=="__main__":
    main()
