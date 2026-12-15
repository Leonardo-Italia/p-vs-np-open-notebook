"""One-component affine obstruction for the guarded-triangle quotient."""
from itertools import product
from random import Random
from collections import defaultdict, deque
from check import positive, cubic
from mod3 import quotient
from mod3_guarded_scope_checks import build

def verify_no_up(rows, pin):
    near=defaultdict(list)
    for r in rows:
        for v in set(r):
            near[v].append(r)
    stack=deque(rows)
    facts=dict(pin)
    while stack:
        r=stack.popleft()
        free=tuple(sorted(set(r)-facts.keys()))
        ext=[dict(zip(free,b)) for b in product((0,1),repeat=len(free))
             if sum(facts[v] if v in facts else dict(zip(free,b))[v] for v in r)==1]
        if not ext: return False
        for v in free:
            b=ext[0][v]
            if all(e[v]==b for e in ext):
                facts[v]=b
                stack.extend(near[v])
    return True

def fixture(k,even,seed):
    n,f,tags=build(k,even)
    source=positive(n,f)
    wire=cubic(source)
    rr=Random(seed); rel=list(range(len(wire))); rr.shuffle(rel)
    rows=[tuple(rel[i] for i in r) for r in wire]
    q,outer=quotient(rows)
    kept=[r for s,r in zip(rows,q) if sum(v in outer for v in s)>=2]
    rep={}
    assert len(kept)==len(source)
    for s,r in zip(source,kept):
        for v,w in zip(s,r):assert rep.setdefault(v,w)==w
    assert len(set(rep.values()))==len(rep)
    m=1<<k;owner={i+k+1:i//3 for i in range(3*m)}
    if even:owner[k+3*m+1]=m-1
    end=k+3*m+int(even)
    clause_blocks=defaultdict(list)
    for i,(r,j) in enumerate(zip(f,tags)):
        if r[-1]>end:owner[r[-1]]=j
        clause_blocks[j].append(i)
    anchors={2*n:0,2*n+1:1,**{i:0 for i in range(k)},**{n+i:1 for i in range(k)}}
    common=anchors.copy()
    witness_count=0
    for j in range(m):
        words=[j^(1<<i) for i in range(k)]+[j^3]
        offset=[(j>>i)&1 for i in range(k)]
        c=sum(offset)-1
        coef=[(x-c*int(i<2))%3 for i,x in enumerate(offset)]+[c%3]
        assert sum(coef)%3==1
        combo=defaultdict(int)
        for word,a in zip(words,coef):
            assert word!=j
            vals={i+1:(word>>i)&1 for i in range(k)}
            vals.update({i:0 for i,h in owner.items() if h==j and i<=end})
            for ci in clause_blocks[j]:
                r=f[ci]
                if r[-1]>end:
                    vals[r[-1]]=int(not any(vals[abs(t)]==int(t>0) for t in r[:-1]))
            pin={2*n:0,2*n+1:1}
            for i,b in vals.items():
                pin[i-1]=b;pin[n+i-1]=1-b
            for ci in clause_blocks[j]:
                short=f[ci];r=short+[short[-1]]*(3-len(short))
                pick=next(i for i,t in enumerate(r) if vals[abs(t)]==int(t>0))
                sl=source[1+n+7*ci:1+n+7*(ci+1)]
                for i,u in enumerate(sl[0]):pin[u]=int(i==pick)
                for u,v,w in sl[1:]:pin[w]=1-pin[u]-pin[v]
                assert all(sum(pin[u] for u in row)==1 for row in sl)
            assert all(b in (0,1) for b in pin.values())
            assert verify_no_up(kept,{rep[v]:b for v,b in pin.items()})
            witness_count+=1
            for v,b in pin.items():combo[v]=(combo[v]+a*b)%3
        assert all(combo[v]==b for v,b in anchors.items())
        assert not ((set(common)&combo.keys())-anchors.keys())
        common.update(combo)
    assert set(common)==set(rep)
    assignment={rep[u]:b for u,b in common.items()}
    assert all(sum(assignment[v] for v in r)%3==1 for r in kept)
    print(k,even,seed,len(rows),len(rep),witness_count,sum(v==2 for v in assignment.values()),flush=True)
if __name__=='__main__':
    for k in (2,3,4):
        for even in (False,True):
            for seed in range(2):
                fixture(k,even,seed)
