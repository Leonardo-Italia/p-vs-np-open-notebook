"""Boundary tests for Note 19. No original names enter the reader."""
from itertools import combinations,product
from residue import charges,member,solve,span,verify,Outside,eliminate
from residue_weights import read,run
from residue_build import build,ring


def tilted(n,b):
    system=ring(n,[b]+[0]*(n-1))
    system[0][0][0]=-1
    return system


def oracle(system,restricted):
    n=max(abs(v) for names,h in system for v in names)
    return any(all(sum((1 if j>0 else -1)*t[abs(j)-1] for j in names)%3==h
                   for names,h in system)
               for t in product(*((1,2) if i+1 in restricted else (0,1,2)
                                  for i in range(n))))


def signed_marginals(dom,factors):
    """Independent linear feasibility test for normalized F3 row weights.
    Each tuple carries a coefficient. Require sum one in each factor, and
    equal per-state marginals at all copies of each packet.
    """
    where={}
    columns=[]
    for i,(ids,rows) in enumerate(factors):
        for r in rows:
            columns.append((i,dict(zip(ids,r))))
        for j in ids:
            where.setdefault(j,i)
    mat=[]
    for i in range(len(factors)):
        mat.append([int(k==i) for k,_ in columns]+[1])
        for j in factors[i][0]:
            if where[j]==i:
                continue
            for a in dom[j]:
                mat.append([((int(k==i)-int(k==where[j]))*int(t.get(j)==a))%3
                            for k,t in columns]+[0])
    # Pivot by columns on the augmented coefficient array.
    top=0
    for c in range(len(columns)):
        q=next((j for j in range(top,len(mat)) if mat[j][c]),None)
        if q is None:
            continue
        mat[q],mat[top]=mat[top],mat[q]
        a=mat[top]
        for j in range(top+1,len(mat)):
            b=mat[j]
            if b[c]:
                t=a[c]*b[c]%3
                mat[j]=[(u-t*v)%3 for u,v in zip(b,a)]
        top+=1
    return all(not r[-1] for r in mat[top:])


def small():
    for n in (4,5,7):
        for b in (0,1):
            system=tilted(n,b)
            p=build(system,restrict=[1])
            _,dom,f=read(len(p),[(p[i-1],v) for i,v in enumerate(p)])
            assert oracle(system,{1})==bool(b)
            assert signed_marginals(dom,f) and member(dom,f)
            cert=solve(dom,f)
            assert verify(dom,f,cert)
            assert cert[0]==("YES" if b else "BLOCKED")
            print("one filter",n,b,cert[0],flush=True)
    # Six variables, nine equations. The final triple is repeated to
    # give its last variable three physical occurrences.
    for h in (1,2):
        sys=[((u,v,t),1) for u,v in combinations((1,2,3),2) for t in (4,5)]
        sys += [((4,5,6),h)]*3
        p=build(sys,restrict=range(1,7))
        _,dom,f=read(len(p),[(p[i-1],v) for i,v in enumerate(p)])
        assert oracle(sys,set(range(1,7)))==(h==2)
        assert signed_marginals(dom,f) and not member(dom,f)
        assert all(len(rows) in (1,3) for ids,rows in f)
        laws=charges(dom,f)
        cols=[tuple(d.get((j,1),0) for _,d,_ in laws)
              for j in range(len(dom)) if len(dom[j])==2]
        assert len(cols)==6 and len(span(cols))==5
        assert all(len(span([a,b]))==2 for a,b in combinations(cols,2))
        try:
            solve(dom,f)
        except Outside:
            pass
        else:
            raise AssertionError("expected a dependent residual system")
        assert member(dom,f,True)
        cert=run(len(p),[(p[i-1],v) for i,v in enumerate(p)],defect=True)
        assert verify(dom,f,cert)
        assert cert[0]==("YES" if h==2 else "EXHAUSTED")
        print("six filters",h,cert,"no additive refutation, residual defect 1")


def defect_checks():
    from random import Random
    from collections import Counter
    rng=Random(57119)
    stats=Counter()
    for _ in range(1200):
        m=rng.randrange(1,6)
        domains=[list(range(rng.randrange(2,5))) for _ in range(m)]
        eq=[(i,{(j,t):rng.randrange(3) for j in range(m) for t in domains[j][1:]},
             rng.randrange(3)) for i in range(rng.randrange(1,6))]
        def valid(ts):
            return all(sum(d.get((j,t),0) for j,t in enumerate(ts))%3==b for _,d,b in eq)
        tag,out=eliminate(domains,eq,3**15)
        assert (tag=="YES")==any(valid(ts) for ts in product(*domains))
        assert tag!="YES" or valid(out)
        stats[tag]+=1
    print("defect cross-checks",dict(stats))


def padding():
    from check import positive,solve as exact
    for cnf in ([(1,)],[(1,),(-1,)],[(1,2,-2),(-1,2),(-2,)]):
        n=max(abs(v) for c in cnf for v in c)
        triples=positive(n,cnf)
        initial=list(exact(triples))
        f,_,t=triples[0]
        a=1+max(max(r) for r in triples)
        base=[(t,a,a+1),(t,a,a+2),(t,a+1,a+2),(t,f,a+3)]+triples[1:]
        assert bool(initial)==bool(list(exact(base)))
        # A field solution, independently of satisfiability.
        vals={i:int(i>=n) for i in range(2*n)}
        vals.update({f:0,t:1,**{a+j:0 for j in range(4)}})
        for r in triples[1+n:]:
            if all(x not in vals for x in r):
                vals.update(zip(r,(1,0,0)))
            else:
                vals[r[2]]=(1-vals[r[0]]-vals[r[1]])%3
        expanded=list(base)
        for x in range(a+4):
            u=len(vals)
            expanded.extend([(x,u,u+1),(x,u,u+2),(x,u+1,u+3)]*3)
            vals.update({u:(1-vals[x])%3,u+1:0,u+2:0,u+3:(1-vals[x])%3})
        assert all(len(set(r))==3 and sum(vals[v] for v in r)%3==1 for r in expanded)
        sig={tuple(i for i,r in enumerate(expanded) if x in r) for x in vals}
        assert len(sig)==len(vals) and min(map(len,sig))>=3
    print("three signed padding controls")


def physical():
    from array import array
    from integration import planar,choose,physical as expand
    from residue_weights import cycle
    from residue_build import lift
    from mod3 import Unknown
    from mod3_weights import decode
    from mod3_pinned_weights import decode_pinned
    from mod3_restricted_weights import decode_restricted
    for b in (0,1):
        p=build(tilted(4,b),restrict=[1])
        q,_,_,k,_=planar(p,None,None)
        z=array('I',expand(q,None,None,choose(q),[],None))
        def stream():
            for j in range(len(z)-1,-1,-1):
                yield z[(j+37)%len(z)],z[(j+38)%len(z)]
        trace={}
        gs,dom,f=read(len(z),stream(),trace)
        answer=solve(dom,f)
        assert verify(dom,f,answer)
        assert member(dom,f) and signed_marginals(dom,f)
        assert answer[0]==("YES" if b else "BLOCKED")
        for decoder in (decode,decode_pinned,decode_restricted):
            try:
                decoder(len(z),stream())
            except Unknown:
                continue
            raise AssertionError("unexpected cubic acceptance")
        print("one filter physical",b,len(p),k,len(z),answer,flush=True)
        if b:
            order,mask=lift(gs,answer,trace)
            assert order==list(cycle(len(z),stream()))
            print("integer witness",sum(mask),flush=True)


if __name__=="__main__":
    import sys
    if not __debug__:
        raise RuntimeError("enable assertions")
    small()
    defect_checks()
    padding()
    if "--physical" in sys.argv:
        physical()
