"""Check that the fixed-scope gap survives cubic compilation (Note 18)."""
from itertools import product
from random import Random
from check import cubic, positive
from mod3 import quotient,propagator

def build(k,even=False):
    m=1<<k
    n=k+3*m+int(even)
    f=[]; tags=[]
    for j in range(m):
        guard=[(-1 if j>>i&1 else 1)*(i+1) for i in range(k)]
        a=k+1+3*j
        vs=list(range(a,a+3))
        if even and j==m-1: vs.append(k+3*m+1)
        for x,y in zip(vs,vs[1:]+vs[:1]):
            for edge in ((x,y),(-x,-y)):
                row=guard+list(edge)
                while len(row)>3:
                    n+=1
                    f.append([*row[:2],n]); tags.append(j)
                    row=[-n,*row[2:]]
                f.append(row); tags.append(j)
    return n,f,tags

def check(k,even,seed):
    n,f,tags=build(k,even)
    src=positive(n,f); raw=cubic(src)
    perm=list(range(len(raw)))
    rng=Random(seed);rng.shuffle(perm)
    rows=[tuple(perm[v] for v in r) for r in raw]
    q,outer=quotient(rows)
    kept=[r for s,r in zip(rows,q) if sum(v in outer for v in s)>=2]
    assert len(kept)==len(src)
    rep={}
    for s,r in zip(src,kept):
        for v,w in zip(s,r):
            assert rep.setdefault(v,w)==w
    assert len(set(rep.values()))==len(rep)
    conflicts,names=propagator(rows)
    assert names==set(rep.values())
    m=1<<k
    # Pins contain all names except auxiliaries/private bits of the active block.
    # An assignment to all other names that survives also witnesses ANY scope
    # missing the active block, by monotonicity of unit propagation.
    for j in range(m):
        vals={i+1:j>>i&1 for i in range(k)}
        own={}
        for g in range(m):
            for i in range(3): own[k+1+3*g+i]=g
        if even: own[k+3*m+1]=m-1
        for v in own:
            if own[v]!=j: vals[v]=0
        # Canonical link choice: true exactly when no earlier literal held.
        for row,g in zip(f,tags):
            if row[-1] > k+3*m+int(even):
                z=row[-1]
                vals[z]=int(not any(vals[abs(t)]==int(t>0) for t in row[:-1]))
                own[z]=g
        facts={2*n:0,2*n+1:1}
        for v,b in vals.items():
            facts[v-1]=b; facts[n+v-1]=1-b
        for ci,(row,g) in enumerate(zip(f,tags)):
            # Local exact-one models. For an inactive group, choose one model;
            # for active groups, intersect all models of this single clause.
            rr=list(row)+[row[-1]]*(3-len(row))
            loc=src[1+n+7*ci:1+n+7*(ci+1)]
            free=sorted(set(abs(t) for t in rr)-vals.keys())
            models=[]
            for bs in product((0,1),repeat=len(free)):
                d=vals|dict(zip(free,bs))
                pick=next((i for i,t in enumerate(rr) if d[abs(t)]==int(t>0)),None)
                if pick is None: continue
                ds={}
                for x in set(abs(t) for t in rr):
                    ds[x-1]=d[x];ds[n+x-1]=1-d[x]
                ds.update({u:int(i==pick) for i,u in enumerate(loc[0])})
                for a,b,c in loc[1:]: ds[c]=1-ds[a]-ds[b]
                assert all(sum(ds[x] for x in r)==1 for r in loc)
                models.append(ds)
            assert models
            for v,b in models[0].items():
                if all(d[v]==b for d in models): assert facts.setdefault(v,b)==b
        # Independent local closure check without propagator's giant mask.
        # Each retained row can locally extend to at least one model and
        # every unfixed variable can take both bits in this row.
        for r in src:
            u=set(r)-facts.keys()
            candidates=[dict(zip(sorted(u),bs)) for bs in product((0,1),repeat=len(u))]
            ext=[d for d in candidates if sum((facts[v] if v in facts else d[v]) for v in r)==1]
            assert ext and all({d[v] for d in ext}=={0,1} for v in u),(k,j,r)
        # All potentially unfixed names belong to j; each block is disjoint.
        for v in set(rep)-facts.keys():
            if v<2*n: assert own[v%n+1]==j
            else: assert tags[(v-2*n-2)//9]==j
        gscope=tuple(rep[i] for i in range(k))
        pivot=rep[k+3*j]
        assert not conflicts(gscope,1<<j)
        assert conflicts(gscope+(pivot,), (1<<j)|(1<<(j+m))) != (even and j==m-1)
    print(k,even,seed,len(rows),len(names),m,flush=True)

if __name__=='__main__':
    for k in range(1,5):
        for e in (False,True):
            for s in range(3): check(k,e,s)
