"""Finite stable witnesses for matching versus two adaptive UP decisions."""
from itertools import product
from collections import Counter
import networkx as nx
from mod3_pin_failed_literal_separation import stable, closed, field_witness
from mod3_pin_matching import replay, solve, solve_weights
from mod3_pin_matching_checks import physical
from mod3_restricted_weights import decode_restricted

BASE=(6,1,4,1,3,5,6,5,2,4,3,0,3,4,0,2,5,6)

def case(k):
    right=[v+7*i for i in range(k) for v in BASE]
    for i in range(k):
        right[18*i]=6+7*((i-1)%k)
    rows=[tuple(range(3*v,3*v+3)) for v in range(6*k)]
    for j in range(7*k):
        r=tuple(v for v,u in enumerate(right) if u==j)
        for copy in (0,1):
            rows.append(r if len(r)==3 else r+(18*k+2*(j//7)+copy,))
    pins=tuple(range(18*k,20*k))
    assert Counter(v for r in rows for v in r)=={v:3 for v in range(len(rows))}
    return right,rows,pins

def up(rows, facts, *literals):
    """Ordinary exact-one propagation, starting from the given pins."""
    known=facts.copy()
    for q,b in literals:
        if known.setdefault(q,b)!=b:
            return None
    while True:
        n=len(known)
        for row in rows:
            ones=sum(known.get(q)==1 for q in row)
            rest=[q for q in row if q not in known]
            if ones>1 or not (ones or rest):
                return None
            if ones or len(rest)==1:
                known.update((q,1-ones) for q in rest)
        if n==len(known):
            return known

def survivor(rows,pins,a,j,b0=0):
    z={q:0 for q in pins}
    for b in (0,1):
        f=up(rows,z,(a,b0),(j,b))
        if f is not None:
            return b,f
    return None

def pad(k, first, second, f, templates):
    # Marked blocks 0 and second//18. Each omitted block receives the
    # status of the next marked block's outgoing seam (a link back).
    j=second//18
    blocks=[0] if j==0 else [0,j]
    _,whole,pins=case(k)
    facts={q:0 for q in pins}
    for i in range(k):
        if i in blocks:
            b=blocks.index(i)
            f0={q:f[q+18*b] for q in range(18) if q+18*b in f}
        else:
            c=1 if i<j else 0
            f0=templates[f.get(18*c)]
        facts.update((q+18*i,z) for q,z in f0.items() if q<18)
    assert facts[first]==0 and facts[second]==f[second%18+18*bool(j)]
    assert closed(whole,facts)

def main():
    cut=nx.Graph((i//3,6+j) for i,j in enumerate(BASE) if i)
    assert len(cut)==13 and nx.is_connected(cut)
    _,unit,unitpins=case(1)
    templates={None:{q:0 for q in unitpins},
               **{b:stable(unit,unitpins,0,b) for b in (0,1)}}
    assert all(f is not None and f.get(0)==b and closed(unit,f)
               for b,f in templates.items())
    checked=0
    for degree in (1,2):
        _,rows,pins=case(degree)
        for i,j in product(range(18),range(18*(1+int(degree==2)))):
            if degree==2 and j<18:
                continue
            b,f=survivor(rows,pins,i,j)
            assert closed(rows,f)
            for k in (3,6):
                loc=j%18+18*(k-1) if j>=18 else j
                pad(k,i,loc,f,templates)
            checked+=1
    print(checked,"base pairs, each independently checked for local stability",flush=True)
    for k in (1,2,3):
        right,rows,pins=case(k)
        pinspec=tuple(((q,),1) for q in pins)
        ans=solve(rows,pinspec)
        assert ans[0]=='UNSAT' and ans[1][0]=='barrier' and replay(rows,pinspec,*ans)
        if k==3:
            witness=field_witness(right,k)
            assert all(sum(witness[i] for i in r)%3==1 for r in rows)
            continue
        _,(n,w)=physical(rows,pins)
        w=list(w)
        rr,pp=decode_restricted(n,reversed(w))
        ans=solve_weights(n,reversed(w))
        assert ans[0]=='UNSAT' and ans[1][0]=='barrier' and replay(rr,pp,*ans)
        # The source numbering is not needed: test both first polarities
        # and every possible second split directly on the decoded system.
        zz={a[0]:0 for a,b in pp if b==1}
        assert len(zz)==2*k
        init=set(range(len(rr)))-set(zz)
        for i in init:
            assert any(all(j in f or any(up(rr,f,(j,c)) is not None for c in (0,1))
                           for j in init)
                       for b in (0,1) if (f:=up(rr,zz,(i,b))) is not None)
        print(k,n,len(init),'UNSAT, all depth-two adaptive UP trees fail',flush=True)

if __name__=="__main__":
    main()
