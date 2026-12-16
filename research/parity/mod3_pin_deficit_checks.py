"""Brute-force cubic controls and signed-weight decoder checks."""
from collections import Counter
from itertools import product
from random import Random
import networkx as nx
from mod3_pin_deficit import solve, replay, solve_weights, components, cubic
from mod3_pin_matching import solve as old, residual
from mod3_pin_matching_checks import physical

def truth(rows,pins):
    return sum(all(sum(z[v] for v in r)==1 for r in rows) and
               all(mask&(1<<z[v]) for (v,),mask in pins)
               for z in product((0,1),repeat=len(rows)))

def fixture_builder(rng):
    # Six pair columns and four triple columns force q=1.
    while True:
        cols=list(range(6))+list(range(6,10))*3
        rng.shuffle(cols)
        L=[tuple(sorted(cols[3*j:3*j+3])) for j in range(6)]
        if len(set(L))!=6 or any(len(set(r))!=3 for r in L):continue
        R=[tuple(range(2*j,2*j+2)) for j in range(3)]
        if any(r in L for r in R):continue
        rows=L+[r+(p,) for p in (10,11) for r in R]
        assert cubic(rows)
        tag,d=residual(rows,(((10,),1),((11,),1)))
        c=list(components(rows,*d))
        if (len(c)==1 and len(c[0][1][0])==6 and len(c[0][1][1])==3):
            yield rows

def main():
    rng=Random(17015)
    totals=Counter(); found={}
    for _ in range(80):
        rows=next(fixture_builder(rng))
        pins=(((10,),1),((11,),1))
        expected=truth(rows,pins)
        status,cert=solve(rows,pins)
        assert old(rows,pins)[0]==solve(rows,pins,cap=0)[0]=="UNKNOWN"
        assert status==("SAT" if expected else "UNSAT") and replay(rows,pins,status,cert)
        totals[status]+=1
        found.setdefault(status,(rows,expected))
        if status=="UNSAT" and cert[2]:
            assert not replay(rows,pins,status,("hall",cert[1],cert[2][:-1]))
            assert not replay(rows,pins,status,("hall",cert[1],((),)+cert[2][1:]))
    print('q=1 brute',sorted(totals.items()),flush=True)
    broad=Counter()
    for n in (3,5,7,9,10):
        for i in range(90):
            cols=list(range(n))*3
            while True:
                rng.shuffle(cols)
                rows=[tuple(cols[3*j:3*j+3]) for j in range(n)]
                if cubic(rows):break
            pins=tuple(((j,),rng.choice((1,2))) for j in range(n) if rng.random()<.30)
            s,c=solve(rows,pins,cap=3)
            assert s!= "UNKNOWN" and s==("SAT" if truth(rows,pins) else "UNSAT")
            assert replay(rows,pins,s,c,cap=3)
            broad[s]+=1
    print('cubic brute',sorted(broad.items()),flush=True)
    for name in ('SAT','UNSAT'):
        rows,expected=found[name]
        _,(n,w)=physical(rows,(10,11))
        ww=list(w)
        s,c=solve_weights(n,reversed(ww))
        assert s==name
        assert solve_weights(n, ((1<<i)|(1<<j) for i,j in ww))[0]==s
        print(n, name,expected,'rows',rows,flush=True)

if __name__=="__main__":
    main()
