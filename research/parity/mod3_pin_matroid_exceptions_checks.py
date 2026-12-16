"""Cross-check exceptional-incidence specialization with exact cover."""
from collections import Counter
from itertools import combinations, product
from random import Random

from mod3_pin_matroid_degree_two import echelon
from mod3_pin_matroid_degree_two_checks import exact, matching, prism_chain
from mod3_pin_matroid_exceptions import decompose, solve


def synthetic():
    # Column 0 is mandatory, but locking its first neighbor kills a valid cover.
    ns=[(0,1,2),(0,),(1,),(2,),(),()]
    ts=[(2,4,5)]
    assert exact(3,ns,ts)
    assert not exact(3,[(0,),*ns[1:]],ts)
    assert solve(3,ns,ts)[0]=="SAT"
    # This mandatory column has to use its third entry, not either base edge.
    required=[(0,1,2),(0,),(1,),(),(),()]
    assert not exact(3, [(0,1),*required[1:]], [(3,4,5)])
    decision, _, runs = solve(3,required,[(3,4,5)])
    assert (decision,runs)==("SAT",2)
    assert solve(3,required,[(3,4,5)],extra_cap=0)==("UNKNOWN",None,0)
    # Independent exhaustive entire cube on all 2^3 column supports.
    allowed=[c for k in range(4) for c in combinations(range(3),k)]
    for ns in product(allowed,repeat=3):
        _,a,extras=decompose(3,ns)
        hit=False
        for bits in product((0,1),repeat=len(extras)):
            for (r,l), bit in zip(extras,bits,strict=True):a[r][l]=bit
            hit |= len(echelon(a,3)[1]) == 3
        assert hit==matching(3,ns)
    rng=Random(17023)
    seen=Counter()
    for q in range(4):
        for i in range(100):
            R=rng.randrange(3,6)
            L=R+3*q
            ns=[tuple(sorted(rng.sample(range(R),rng.randrange(4)))) for _ in range(L)]
            ts=[t for t in combinations(range(L),3) if rng.random()<.04]
            if i%4==0:
                ns[:R]=[tuple(sorted({r,*rng.sample(range(R),2)})) for r in range(R)]
                ts += [tuple(range(l,l+3)) for l in range(R,L,3)]
            decision,w,trials=solve(R,ns,ts,extra_cap=L)
            assert decision==("SAT" if exact(R,ns,ts) else "UNSAT")
            if w:
                ids,pairs=w
                cover=tuple(l for t in ids for l in ts[t])+pairs
                assert len(cover)==L and set(cover)==set(range(L))
                assert all(r in ns[l] for r,l in enumerate(pairs))
            seen[q,decision]+=1
    print("square supports",len(allowed)**3,"cover trials",sorted(seen.items()))


def fixture(k, required):
    ns,_=prism_chain(k)
    # Move one of L0's triple incidences to L3, and one pair from L3 to L0.
    ns[0]=tuple(sorted((*ns[0],ns[3][0])))
    ns[3]=ns[3][1:]
    pool=[3 if i==0 else i for i in range(9*k)]
    rng=Random(18394+k)
    for _ in range(1500):
        rng.shuffle(pool)
        tri=[tuple(sorted(pool[i:i+3])) for i in range(0,len(pool),3)]
        if (len(set(tri))<len(tri) or any(len(set(t))<3 for t in tri)
           ): continue
        if exact(6*k,ns,tri) != required: continue
        left=[]
        labels={(l,r):i for i,(l,r) in enumerate((l,r) for l,a in enumerate(ns) for r in a)}
        for l in range(len(ns)):
            left.append(tuple([labels[l,r] for r in ns[l]]+
                              [len(labels)+j for j,t in enumerate(tri) if l in t]))
        right=[tuple(v for (l,r),v in labels.items() if r==i) for i in range(6*k)]
        return left+right+right
    raise AssertionError("no fixture")


def physical_demo():
    from mod3_pin_deficit import components,cubic,replay,solve as exact_core
    from mod3_pin_deficit_connected import build
    from mod3_pin_matching import residual
    from mod3_pin_matching_checks import physical
    from mod3_restricted_weights import decode_restricted
    for positive in (True,False):
        rows, guard_positions = (fixture(1,True), ()) if positive else build('UNSAT',1)
        assert cubic(rows)
        _,(n,weights)=physical(rows,guard_positions)
        rows,pins=decode_restricted(n,reversed(list(weights)))
        tag,(facts,clauses)=residual(rows,pins)
        assert tag=="RESIDUAL"
        [(_, (L,R,tri,pair_vars))]=list(components(rows,facts,clauses))
        ri={r:i for i,r in enumerate(R)}
        adjacency={l:{} for l in L}
        for v,(l,r) in pair_vars.items():
            if l not in adjacency:l,r=r,l
            adjacency[l][ri[r]]=v
        ti=sorted(tri)
        li={l:i for i,l in enumerate(L)}
        neighbors=[sorted(adjacency[l]) for l in L]
        assert sum(max(0,len(a)-2) for a in neighbors)==(1 if positive else 3)
        status,w,trials=solve(len(R),neighbors,[tuple(li[l] for l in tri[t]) for t in ti])
        assert status==("SAT" if positive else "UNSAT")
        other,proof=exact_core(rows,pins)
        assert other==status and replay(rows,pins,other,proof)
        if w:
            tw,pw=w
            used={ti[i] for i in tw}|{adjacency[L[l]][r] for r,l in enumerate(pw)}
            z=tuple(facts.get(v,int(v in used)) for v in range(len(rows)))
            assert replay(rows,pins,status,z)
        print("physical",n,status,trials)


if __name__=="__main__":
    synthetic()
    physical_demo()
