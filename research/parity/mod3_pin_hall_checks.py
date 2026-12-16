"""Check Hall preprocessing against the unpruned decision procedure."""
from collections import Counter
from random import Random
from mod3_pin_deficit import (components, cubic, filter_triples, pair_barrier,
                              replay, solve, solve_weights)
from mod3_pin_deficit_checks import fixture_builder, truth
from mod3_pin_deficit_connected import build, exact_count
from mod3_pin_matching import residual
from mod3_pin_matching_checks import physical

def check(rows,pins,expected=None):
    plain,old=solve(rows,pins,cap=3,prune=False)
    new,proof=solve(rows,pins,cap=3)
    assert new==plain and new!="UNKNOWN" and (expected is None or new==expected)
    assert replay(rows,pins,plain,old,cap=3)
    assert replay(rows,pins,new,proof,cap=3)
    return proof if new=="UNSAT" else ("SAT",)

def main():
    rng=Random(17018)
    kinds=Counter()
    for _ in range(80):
        rows=next(fixture_builder(rng))
        pins=(((10,),1),((11,),1))
        kinds[check(rows,pins,"SAT" if truth(rows,pins) else "UNSAT")[0]]+=1
    for n in (3,5,7,9,10):
        for _ in range(90):
            cols=list(range(n))*3
            while True:
                rng.shuffle(cols)
                rows=[tuple(cols[3*j:3*j+3]) for j in range(n)]
                if cubic(rows):break
            pins=tuple(((j,),rng.choice((1,2))) for j in range(n) if rng.random()<.30)
            kinds[check(rows,pins,"SAT" if truth(rows,pins) else "UNSAT")[0]]+=1
    # A right barrier can remain even when the global row-count test passes.
    L,R=(0,1,2,3),(4,5,6)
    pairs={0:(0,4),1:(0,5),2:(0,6),3:(1,4),4:(1,5),5:(1,6)}
    mode,S=pair_barrier(L,R,pairs)
    assert mode=="right-hall" and filter_triples(R,{},pairs,S,deficient=True)
    assert filter_triples(R,{},pairs,(),deficient=True) is False
    assert filter_triples(R,{},pairs,S+S,deficient=True) is None
    # Connected cubic core, q=1; the count alone cannot reject.
    rows=[(0,2,4),(1,5,6),(3,7,8),(9,12,13),(10,14,15),
          (11,15,16),(12,13,15),(12,14,16),(13,14,16)]
    rows.extend((2*j,2*j+1,17+2*(j//3)+s) for j in range(6) for s in (0,1))
    pins=tuple(((i,),1) for i in range(17,21))
    assert exact_count(rows,range(17,21))==0
    kind,i,S=check(rows,pins,"UNSAT")
    assert kind=="right-hall" and len(S)==4
    assert not replay(rows,pins,"UNSAT",(kind,i,S[:-1]))
    print("brute comparisons",sorted(kinds.items()),"plus connected right deficiency")
    for status in ("SAT","UNSAT"):
        for k in (1,2,8,32,64):
            rows,ps=build(status,k)
            pins=tuple(((p,),1) for p in ps)
            _,data=residual(rows,pins)
            [(_, (L,R,tri,pairs))]=list(components(rows,*data))
            mode,S=pair_barrier(L,R,pairs)
            kept=filter_triples(R,tri,pairs,S)
            assert mode=="tight" and len(kept)==3 and len(tri)==4+k
            cert=check(rows,pins,status)
            if status=="UNSAT":
                tag,i,T,proofs=cert
                assert tag=="hall-pruned" and T==S and len(proofs)==3
                for bad in ((tag,i,T+T,proofs),(tag,i,(-1,),proofs),
                            (tag,i,(),proofs),(tag,i,T,proofs[:-1])):
                    assert not replay(rows,pins,status,bad)
        print(status,64,len(tri),len(kept))
        rows,ps=build(status,1)
        _,(n,w)=physical(rows,ps)
        w=list(w)
        s,cert=solve_weights(n,reversed(w))
        assert s==status
        if status=="UNSAT":assert cert[0]=="hall-pruned" and len(cert[3])==3
        assert solve_weights(n, ((1<<i)|(1<<j) for i,j in w))[0]==status
        print("physical",status,n)

if __name__=="__main__":
    main()
