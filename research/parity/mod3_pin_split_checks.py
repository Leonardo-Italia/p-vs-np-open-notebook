"""Brute-force checks and physical carry controls for a single split."""
from collections import Counter
from itertools import product
from random import Random

from integration import bipartite
from mod3_physical import compiled
from mod3_pin_matching import solve
from mod3_pin_matching_checks import physical
from mod3_pin_split import assumptions, check, decide, decide_weights
from mod3_pinned_checks import preplanar
from mod3_restricted_checks import direct
from mod3_restricted_weights import decode_restricted


def numeric(p, at, n, weights, k):
    assert direct(p, at)==k
    ws=list(weights)
    rows, pins=decode_restricted(n, reversed(ws))
    assert solve(rows,pins)[0]=="UNKNOWN"
    status, cert=decide_weights(n,reversed(ws))
    assert status==("SAT" if k else "UNSAT")
    def integers():
        return ((1<<i)|(1<<j) for i,j in ws)
    sd, cd=decide_weights(n, integers())
    assert sd==status and check(*decode_restricted(n, integers()), sd, cd)
    assert check(rows,pins,status,cert)
    if not k:
        v, a, b=cert[1]
        assert not check(rows,pins,status,("split",(len(rows),a,b)))
        assert not check(rows,pins,status,("split",(v,a,None)))
        assert not check(rows,pins,status,("split",(v,a)))
    print("Physical",n,k,status,cert)


def main():
    old=[(1,2,4),(0,3,2),(3,1,0),(5,0,3),(4,5,1),(2,4,5)]
    factors=[dict(enumerate(v)) for v in ((1,4,5,2,0,3),(2,0,1,3,4,5),(3,2,0,1,5,4))]
    p=bipartite(old,factors,None)[0]
    at={61:[0]}
    numeric(p,at,*compiled(preplanar(p,at)),0)
    good=[(0,1,4),(2,3,5),(0,2,4),(1,3,4),(0,2,5),(1,3,5)]
    bad=[(0,1,2),(3,4,5)]+[(i,i+3,v) for v in (6,7) for i in range(3)]
    p,(n,w)=physical(good,(4,))
    numeric(p,{57:[0]},n,w,2)
    p,(n,w)=physical(bad,(6,))
    numeric(p,{85:[0]},n,w,0)
    pins=(((6,),1),)
    assert solve(bad,assumptions(pins,7,0))[1][0]=="barrier"
    assert solve(bad,assumptions(pins,7,1))[1][0]=="propagation"
    rng=Random(1709)
    stats=Counter()
    for n in (3,5,6,8,9):
        for _ in range(100):
            rows=[tuple(rng.sample(range(n),3)) for i in range(n)]
            pp=tuple(((i,), rng.choice((1,2))) for i in range(n) if rng.random()<.25)
            s,c=decide(rows,pp)
            stats[s]+=1
            if s!="UNKNOWN":
                ok=any(all(sum(z[v] for v in r)==1 for r in rows) and
                       all(m & (1<<z[v]) for (v,),m in pp)
                       for z in product((0,1), repeat=n))
                assert ok==(s=="SAT") and check(rows,pp,s,c)
    print(dict(stats))
    assert decide_weights(3,(3,6))==("UNKNOWN",None)
if __name__=="__main__":
    main()
