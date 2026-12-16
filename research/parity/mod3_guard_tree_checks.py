"""Unlabeled cubic tests for the biconditional guard tree."""
from random import Random
from copy import deepcopy
from check import cubic, positive
from mod3 import verify
from mod3_guard_tree import discover_tree

def sample(k,even,seed):
    n=k
    f=[]; gates=[]
    active=[-1,1]
    for depth in range(2,k+1):
        more=[]
        for p in active:
            for h in (-depth,depth):
                z=n+1;n=z
                f.extend([(-z,p),(-z,h),(z,-p,-h)])
                gates.append((p,h,z))
                more.append(z)
        active=more
    blocks=[]
    for j,p in enumerate(active):
        m=4 if even and j==len(active)-1 else 3
        v=list(range(n+1,n+1+m));n+=m
        blocks.append(v)
        for x,y in zip(v,v[1:]+v[:1]):
            f.extend([(-p,x,y),(-p,-x,-y)])
    if even:
        assignment={i:True for i in range(1,k+1)}
        lit=lambda x:assignment[abs(x)]==(x>0)
        for p,h,z in gates:
            assignment[z]=lit(p) and lit(h)
        for j,v in enumerate(blocks):
            for i,x in enumerate(v):assignment[x]=j==len(blocks)-1 and bool(i%2)
        assert all(any(lit(x) for x in c) for c in f)
    rng=Random(seed);mapping=list(range(1,n+1));rng.shuffle(mapping)
    mapping=[x*rng.choice((-1,1)) for x in mapping]
    f=[tuple(mapping[abs(x)-1]*(1 if x>0 else -1) for x in c) for c in f]
    rng.shuffle(f)
    rows=cubic(positive(n,f))
    rename=list(range(len(rows)));rng.shuffle(rename)
    rows=[tuple(rename[v] for v in r) for r in rows];rng.shuffle(rows)
    proof=discover_tree(rows)
    assert bool(proof)!=even,(k,even,seed)
    if proof:
        assert len(proof)==2**(k+1)-2 and max(len(r[1]) for r in proof)==4
        assert verify(rows,proof)
        assert not verify(rows,proof[1:])
        b=deepcopy(proof);b[-1][-1]=(b[-1][-1]+1)%3
        assert not verify(rows,b)
    print(k,even,seed,len(rows),len(proof) if proof else 0,flush=True)

def old_link_counterexample(k):
    from mod3_guarded_scope_checks import build
    n,f,tags=build(k,True)
    m=1<<k
    end=k+3*m+1
    # All selector bits true: the last (even) block is active.
    val={i:int(i<=k) for i in range(1,end+1)}
    val[k+1]=1  # satisfy the first positive edge of the inactive first block
    start=k+1+3*(m-1)
    val[start+1]=val[end]=1
    for c in f:
        if c[-1]>end:
            val[c[-1]]=int(not any(val[abs(t)]==int(t>0) for t in c[:-1]))
    # Set every helper on just the first (inactive) guarded clause to true.
    # Each consumed guard literal separately holds there when k>=3.
    for c in f[:k-1]:
        assert c[-1]>end
        val[c[-1]]=1
    assert tags[0]==0 and val[f[k-2][-1]]==1
    assert all(any(val[abs(x)]==int(x>0) for x in c) for c in f)
    print("old one-way link not indicator",k,len(f),flush=True)

if __name__=='__main__':
    for k in range(3,7):old_link_counterexample(k)
    for k in range(2,7):
        for e in (False,True):
            for s in range(3):sample(k,e,s)
