"""Relabeled, clause-shuffled positive/SAT fixtures for proxy.py."""
from copy import deepcopy
from random import Random
from check import cubic, positive
from mod3 import discover, verify
from mod3_guarded_scope_checks import build
from mod3_guarded_proxies import discover_proxies

def fixture(even,seed):
    n,f,_=build(2,even)
    r=Random(seed)
    perm=list(range(1,n+1));r.shuffle(perm)
    mapping={i+1:v*r.choice((-1,1)) for i,v in enumerate(perm)}
    other=[[mapping[abs(i)]*(1 if i>0 else -1) for i in c] for c in f]
    r.shuffle(other)
    rows=cubic(positive(n,other))
    rename=list(range(len(rows)));r.shuffle(rename)
    rows=[tuple(rename[v] for v in row) for row in rows];r.shuffle(rows)
    yes=discover_proxies(rows)
    assert bool(yes)!=even,(even,seed)
    assert discover(rows) is None
    if yes:
        assert len(yes)==5 and verify(rows,yes)
        assert not verify(rows,yes[:-1])
        for i in range(len(yes)):
            p=deepcopy(yes); p[i][3]=(p[i][3]+1)%3
            assert not verify(rows,p)
    else:
        vals={1:1,2:1,3:0}
        # Explicit SAT witness for the unpermuted formula: exactly the
        # final block is active; the alternation there is 0,1,0,1.
        end=2+12+1
        vals.update({i:0 for i in range(3,end+1)})
        vals[13]=vals[15]=1
        for c in f:
            if c[-1]>end:vals[c[-1]]=int(not any(vals[abs(t)]==int(t>0) for t in c[:-1]))
        assert all(any(vals[abs(t)]==int(t>0) for t in c) for c in f)
    if yes and seed==0:
        from mod3 import quotient
        from mod3_guarded_affine_checks import verify_no_up
        q,outer=quotient(rows)
        retained=[b for a,b in zip(rows,q) if sum(i in outer for i in a)>=2]
        for _,scope,a,b in yes:
            for word in range(1<<len(scope)):
                pins={v:(word>>i)&1 for i,v in enumerate(scope)}
                if sum(c*pins[v] for c,v in zip(a,scope))%3!=b:
                    assert not verify_no_up(retained,pins)
    print(even,seed,len(rows),str(yes),flush=True)

if __name__=='__main__':
    for e in (False,True):
        for s in range(8):fixture(e,s)
