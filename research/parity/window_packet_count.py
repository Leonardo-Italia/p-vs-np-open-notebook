"""Count assignments of the exact *decoded packet tables*, not numerical subsets."""
from itertools import product
from math import prod
from collections import defaultdict

def count(dom, factors, retained=(), cap=1<<18):
    """Eliminate nonretained variables first, then the supplied retained order.

    All table multiplicities are initially Boolean (duplicate rows are not
    extra assignments). Return (None, peak) if the chosen bag hits the cap.
    """
    if any(not d for d in dom):return 0,0
    n=len(dom)
    assert len(set(retained))==len(retained) and set(retained)<=set(range(n))
    fixed={j:d[0] for j,d in enumerate(dom) if len(d)==1}
    F=[]
    for scope,rows in factors:
        idx=[i for i,j in enumerate(scope) if j not in fixed]
        pins=[(i,fixed[j]) for i,j in enumerate(scope) if j in fixed]
        F.append((tuple(scope[i] for i in idx),dict.fromkeys(
            (tuple(r[i] for i in idx) for r in rows if all(r[i]==v for i,v in pins)),1)))
    retained=[i for i in retained if i not in fixed]
    left=set(range(n))-set(retained)-fixed.keys()
    tail=iter(retained)
    peak=0
    # Scalars factor out; do not turn an omitted free variable into one choice.
    total=prod(T.get((),0) for s,T in F if not s)
    F=[(s,T) for s,T in F if s]
    if not total or any(not T for _,T in F):return 0,0
    for _ in range(n-len(fixed)):
        def bucket(v):
            fs=[(s,T) for s,T in F if v in s]
            S=sorted(set().union(*(s for s,_ in fs),{v}))
            return prod(len(dom[j]) for j in S),S,fs
        if left:
            v=min(left,key=lambda j:(len(dom[j]),bucket(j)[0],j))
            left.remove(v)
        else:v=next(tail)
        cost,S,fs=bucket(v)
        peak=max(cost,peak)
        if cost>cap:return None,peak
        if not fs:
            total*=len(dom[v])
            continue
        F=[(s,T) for s,T in F if v not in s]
        pos={j:i for i,j in enumerate(S)}
        filters=[(tuple(pos[j] for j in s),T) for s,T in fs]
        k=pos[v]; out=defaultdict(int)
        for z in product(*(dom[j] for j in S)):
            val=1
            for indices,T in filters:
                val*=T.get(tuple(z[i] for i in indices),0)
                if not val:break
            if val:out[z[:k]+z[k+1:]]+=val
        if not out:return 0,peak
        S.pop(k)
        if S:F.append((tuple(S),dict(out)))
        else:total*=out[()]
    assert not F
    return total,peak

def weights_count(n, weights, cap=1<<18):
    from residue import Outside
    from residue_weights import read
    from window_decide import systematic,recover
    try:
        _,dom,f=read(n,weights)
        if any(not rows for _,rows in f): return 0,0
        free,eq,cons,_,_=systematic(dom,f)
        if not cons:return 0,0
        return count(dom,f,recover(free,eq),cap)
    except Outside:
        return None,0
