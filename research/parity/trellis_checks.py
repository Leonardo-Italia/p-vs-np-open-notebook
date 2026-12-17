"""Reproducible checks for Note 20. No instance labels enter the solver."""
from itertools import product
from random import Random

from residue import Outside, eliminate, laws, member, solve, verify
from residue_weights import read
from residue_build import build
from residue_boundary import signed_marginals


def prism(r,bad=False):
    """Directed rails and top-to-bottom rungs. z=2*x-1 on every edge."""
    assert r>=5 and (not bad or r%2==0)
    system=[]
    for i in range(r):
        for j in range(2):
            names=[j*r+1+i,-(j*r+1+(i-1)%r),(-1)**j*(2*r+1+i)]
            charge=(1 if 2*i<r else -1) if bad else (-1)**(i+j)
            shift=sum(1 if v>0 else -1 for v in names)
            system.append((names,(2*(charge+shift))%3))
    return system


def drawing(r,bad):
    s=prism(r,bad)
    return build(s[::2]+s[1::2],nonlinear=False,restrict=range(1,3*r+1))


def final_case(bad):
    from array import array
    from check import layout
    from mod3_physical import compiled
    from residue_build import lift
    from residue_weights import cycle,run as old_run
    from trellis import run,decide
    p=drawing(6,bad)
    n,stream=compiled(p)
    order=array("I",(v for u,v in stream))
    assert len(order)==n
    print("physical",bad,len(p),n,flush=True)
    layout(order)

    def edges():
        for i in range(n-1,-1,-1):
            yield order[(i+27)%n],order[(i+28)%n]

    # The two public entry points read independent copies of the same weights.
    old=old_run(n,edges(),defect=True)
    assert old==["UNKNOWN"]
    ans,info=run(n,edges())
    print("old",old,"new",ans[0],info,flush=True)
    assert ans[0]==("INFEASIBLE" if bad else "YES")
    assert (info["k"],info["g"],info["width"],info["plain"])==(7,1,3,6)
    assert info["field"] and max(info["states"])<=27
    trace={}
    gs,dom,f=read(n,edges(),trace)
    assert decide(dom,f)==(ans,info) and signed_marginals(dom,f)
    assert not member(dom,f,True)
    reference=eliminate(dom,laws(dom,f),3**7)
    assert reference[0]==("EXHAUSTED" if bad else "YES")
    print("old without cap",reference[0],"marginals feasible",flush=True)
    if not bad:
        assert verify(dom,f,ans)
        expanded,mask=lift(gs,ans,trace)
        assert expanded==list(cycle(n,edges()))
        print("checked integer witness and guards",sum(mask),flush=True)


def dense(r,bad):
    """Add the sum of all bottom rows to each top row, then split sums."""
    s=prism(r,bad)
    lower=s[1::2]
    shift=sum(h for _,h in lower)
    fresh=3*r
    out=[]
    for i,(names,h) in enumerate(s[::2]):
        q=names[:2]+[-(2*r+1+j) for j in range(r) if j!=i]
        while len(q)>3:
            fresh+=1
            out.append(([q[0],q[1],-fresh],0))
            q=[fresh]+q[2:]
        out.append((q,(h+shift)%3))
    return out+lower


def sample(r,bad,shear=False,seed=None):
    from trellis import decide
    s=dense(r,bad) if shear else prism(r,bad)
    rng=Random(seed or 20)
    if seed is not None:
        rng.shuffle(s)
        m=max(abs(y) for q,_ in s for y in q)
        perm=rng.sample(range(1,m+1),m)
        for row,_ in s:
            rng.shuffle(row)
            row[:]=[perm[abs(v)-1]*(1 if v>0 else -1) for v in row]
        restricted=perm[:3*r]
    else:
        restricted=range(1,3*r+1)
    p=build(s,nonlinear=False,restrict=restricted)
    weights=[(p[i-1],v) for i,v in enumerate(p)]
    rng.shuffle(weights)
    gs,dom,f=read(len(p),weights)
    assert sum(len(d)==2 for d in dom)==3*r
    assert sum(len(d)==4 for d in dom)==(r*(r-2) if shear else 0)
    assert len(f)==2*len(s)+3*r
    ans,info=decide(dom,f)
    assert info["field"] and info["k"]==r+1 and info["g"]==1
    assert info["width"]==3 and max(info["states"])<=27
    assert ans[0]==("INFEASIBLE" if bad else "YES")
    try:
        solve(dom,f,True)
    except Outside as exc:
        assert "dependent non-full" in str(exc)
    else:
        raise AssertionError("unexpected Note 19 decision")
    if r<=8:
        ref=eliminate(dom,laws(dom,f),3**(r+1))
        assert ref[0]==("EXHAUSTED" if bad else "YES")
        if ref[0]=="YES":
            assert verify(dom,f,ref)
    print("before drawing",r,bad,shear,seed,len(p),info["k"],info["plain"],
          info["width"],max(info["states"]),ans[0],flush=True)


def sums(vectors,d):
    """Independent finite sumset oracle."""
    values={(0,)*d}
    for row in vectors:
        values={tuple((x+y)%3 for x,y in zip(v,w)) for v in values for w in row}
    return values


def check_small():
    from collections import Counter
    from trellis import search,plan,run,decide,schedule
    from residue import span
    rng=Random(6725)
    stats=Counter()
    for _ in range(1200):
        m=rng.randrange(7)
        dom=[list(range(rng.randrange(1,5))) for _ in range(m)]
        eq=[(i,{(j,t):rng.randrange(3) for j,d in enumerate(dom) for t in d[1:]},
             rng.randrange(3)) for i in range(rng.randrange(7))]
        def valid(ts):
            return all(sum(d.get((j,t),0) for j,t in enumerate(ts))%3==b for _,d,b in eq)
        ans,info=search(dom,eq)
        assert (ans[0]=="YES")==any(valid(ts) for ts in product(*dom))
        assert ans[0]!="YES" or valid(ans[1])
        assert 0<=info["width"]<=info["k"]
        assert 0<=info["g"]<=info["k"]
        assert (eliminate(dom,eq,3**info["k"])[0]=="YES")==(ans[0]=="YES")
        stats[ans[0] if info["field"] else "linear failure"]+=1
    print("set sums",dict(stats))
    # Check cuts by enumerating intersections and the short-word span by
    # enumerating all ternary words, independently of projective collisions.
    for _ in range(160):
        d=rng.randrange(1,5)
        m=rng.randrange(1,5)
        blocks={j:list(span(tuple(rng.randrange(3) for _ in range(d))
                            for _ in range(1+j%2)).values()) for j in range(m)}
        cols=[v for b in blocks.values() for v in b]
        words=[x for x in product(range(3),repeat=len(cols))
               if sum(c!=0 for c in x)<=4 and
               all(sum(a*b for a,b in zip(x,row))%3==0 for row in zip(*cols))]
        # Add one generator at a time. The list already contains negatives.
        support={(0,)*len(cols)}
        for x in words:
            if x not in support:
                support=sums([support,[x,tuple(-c%3 for c in x),(0,)*len(cols)]],len(cols))
        info,_=plan(blocks)
        assert 3**(info["k"]-info["g"])==len(support)
        def field(ids):
            return sums([[tuple(a*t%3 for a in v) for t in range(3)]
                         for j in ids for v in blocks[j]],d)
        order=info["order"]
        assert sorted(order)==list(range(m))
        for i,w in enumerate(info["cuts"]):
            assert 3**w==len(field(order[:i]) & field(order[i:]))
    print("160 enumerated intersection and short-word checks")
    # Exercise a two-vertex split and the dense fallback as well as paths.
    for edges in [[(i,j) for i in range(2) for j in range(2,9)],
                  [(i,j) for i in range(6) for j in range(i)],
                  [(i,(i-1)//2) for i in range(1,31)]]:
        supp=[{j for j,e in enumerate(edges) if i in e} for i in range(max(map(max,edges))+1)]
        assert sorted(schedule(range(len(edges)),supp))==list(range(len(edges)))
    assert decide([],[])[0]==["YES",[]]
    assert decide([], [([],[])])[0]==["EMPTY"]
    assert run(4,[3,3])[0]==["UNKNOWN"]
    # A local relation whose additive hull fills the cube must be rejected.
    try:
        decide([[0,1]]*2,[([0,1],[(0,0),(0,1),(1,0)])])
    except Outside:
        pass
    else:
        raise AssertionError("accepted a hole")
    # A deliberate cap miss, followed by exact decision without a cap.
    dom=[[0,1]]*3
    eq=[(0,{(0,1):1,(1,1):1},1),(1,{(1,1):1,(2,1):1},1)]
    assert search(dom,eq,1)[0]==["UNKNOWN"] and search(dom,eq)[0][0]=="YES"


def direct_prism(all_charges=False):
    """Exhaust every assignment to the decoded non-singleton packets.
    Also count different completable syndromes across the bad order.
    """
    from residue import contributions
    from trellis import decide
    r=6
    for bad in (False,True):
        p=drawing(r,bad)
        # Integer weights in unrelated order before planarization.
        weights=[(1<<p[i-1])+(1<<v) for i,v in enumerate(p)]
        Random(44).shuffle(weights)
        _,dom,f=read(len(p),weights)
        L=laws(dom,f)
        rhs,cols=contributions(dom,L)
        ids=[j for j,d in enumerate(dom) if len(d)>1]
        assert len(ids)==3*r
        cut=ids[:2*r]
        valid=0
        syndromes=set()
        rows=[(s,set(t)) for s,t in f if len(t)>1]
        for t in product(*dom):
            if all(tuple(t[j] for j in s) in r0 for s,r0 in rows):
                valid+=1
                syndromes.add(tuple(sum(cols[j][t[j]][i] for j in cut)%3
                                    for i in range(len(rhs))))
        assert bool(valid)==(not bad)
        ans,info=decide(dom,f)
        assert (ans[0]=="YES")==bool(valid)
        assert bad or len(syndromes)>=2**(r//2)
        print("complete assignments and distinct cut sums",bad,valid,len(syndromes))
    # Directly enumerate every sign pattern on the same small graph via
    # its orientations. Record charges without using field elimination.
    charges=set()
    prism_rows=prism(r)
    for values in product((-1,1),repeat=3*r):
        b=[]
        for q,_ in prism_rows:
            c=sum((1 if i>0 else -1)*values[abs(i)-1] for i in q)
            if abs(c)!=1:
                break
            b.append(c)
        else:
            charges.add(tuple(b))
    assert tuple((-1)**(i+j) for i in range(r) for j in range(2)) in charges
    assert tuple(1 if i<r else -1 for i in range(2*r)) not in charges
    print("realizable nonzero charge patterns",len(charges))
    if all_charges:
        # Direct ternary relations on the 18 binary edge packets. Precompute
        # the two possible tables at each vertex, with no field solver.
        alternatives=[]
        for q,_ in prism_rows:
            ids=[abs(v)-1 for v in q]
            def net(t):
                return sum((1 if v>0 else -1)*(2*x-1) for v,x in zip(q,t))
            alternatives.append({c:(ids,[t for t in product((0,1),repeat=3)
                                         if net(t)==c]) for c in (-1,1)})
        stats=[0,0,0]
        for b in product((-1,1),repeat=2*r):
            f=[tables[c] for c,tables in zip(b,alternatives)]
            ans,info=decide([[0,1]]*(3*r),f)
            assert info["k"]==7 and info["width"]==3 and info["g"]==1
            assert info["field"]==(sum(b)%3==0)
            assert ans[0]==("YES" if b in charges else "INFEASIBLE")
            stats[0 if not info["field"] else 1+int(b in charges)]+=1
        print("all charges, linear failure, empty trellis, feasible",stats)



def skip_rail(r=12):
    """A limit of the four-column ordering rule, on actual pre-drawing weights."""
    from trellis import decide
    assert r>=12 and r%4==0
    s=[]
    for i in range(r):
        charge=1 if i%4<2 else -1
        s.append(([1+i,-(1+(i-1)%r),2*r+1+i],2*(charge+1)%3))
        s.append(([r+1+i,-(r+1+(i-2)%r),-(2*r+1+i)],2*(-charge-1)%3))
    p=build(s[::2]+s[1::2],nonlinear=False,restrict=range(1,3*r+1))
    _,dom,f=read(len(p),[(v,p[i-1]) for i,v in enumerate(p)])
    ans,info=decide(dom,f)
    assert info["field"] and info["k"]==info["g"]==r+1
    assert info["width"]==info["plain"]>=r-2 and info["cuts"][2*r]==r-2
    assert ans==["UNKNOWN"]
    answer,full=decide(dom,f,True)
    assert answer[0]=="YES" and verify(dom,f,answer)
    assert full["states"][2*r]>=2**(r//4)
    # Independently produce all prefixes in the explicit lower bound.
    words=set()
    for switches in product(range(2),repeat=r//4):
        top=[int(sw and j<2) for sw in switches for j in range(4)]
        bot=[int(not sw or j!=0) for sw in switches for j in range(4)]
        rungs=[int((j<2)^bool(sw and j%2==0)) for sw in switches for j in range(4)]
        x=top+bot+rungs
        assert all(sum((1 if v>0 else -1)*x[abs(v)-1] for v in q)%3==h for q,h in s)
        words.add(tuple(rungs))
    assert len(words)==2**(r//4)
    print("skip rail",r,info["k"],info["width"],full["states"][2*r],
          ans[0],answer[0],len(words))


if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument("--physical",action="store_true")
    ap.add_argument("--all-charges",action="store_true")
    args=ap.parse_args()
    if not __debug__:
        raise RuntimeError("enable assertions")
    if args.physical:
        for bad in (False,True):
            final_case(bad)
    else:
        check_small()
        skip_rail()
        direct_prism(args.all_charges)
        for r in (6,8,12,20):
            for bad in (False,True):
                sample(r,bad,False,700+r)
                if r<=8:
                    sample(r,bad,True,830+r)
