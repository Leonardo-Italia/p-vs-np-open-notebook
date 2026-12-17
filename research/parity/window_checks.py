"""Checks for the signed windows of Note 21. The solver sees no generator data."""
from itertools import product
from random import Random

from residue_build import build
from residue_weights import read
from residue import laws,eliminate,Outside,solve,verify
from residue_boundary import signed_marginals

def controls(q,yes):
    assert q>=1
    return [(0,0),(0,0),(1,2)]*q+[(int(yes),0),(2,2),(1,1),(0,1)]


def system(rows,seed=None):
    n=len(rows)
    eq=[]
    for i,(b,m) in enumerate(rows):
        x,y,z=[(1+(i+j)%n)*(-1 if (m>>(2-j))&1 else 1) for j in range(3)]
        t=2*n+1+i
        eq.append(([x,y,-t],0))
        eq.extend([([t,z,n+1+i],(b-m.bit_count())%3) for _ in range(2)])
    restrict=range(1,2*n+1)
    if seed is not None:
        rng=Random(seed)
        names=rng.sample(range(1,3*n+1),3*n)
        rng.shuffle(eq)
        for row,_ in eq:
            row[:]=[(1 if v>0 else -1)*names[abs(v)-1] for v in row]
            rng.shuffle(row)
        restrict=names[:2*n]
    return build(eq,nonlinear=False,restrict=restrict)


def packed_lift(gs,answer,trace,order):
    """Check a selected subset on the original pairs, with compact tile storage."""
    from check import table,SMALL,LARGE
    from integration import check_sum
    from residue_build import lift
    tiles,h=trace.pop("tiles")
    p,bits=lift(gs,answer,trace)
    carry=check_sum(p,bits)
    n=len(order)
    mask=bytearray(n)
    pos=order.index(0)
    step=1 if order[(pos+1)%n]<order[pos-1] else -1
    for i,v in enumerate(p):
        if v in (0,len(p)-1):
            u=0 if v==0 else n-1
            mask[u]=bits[v]
            assert order[pos]==u
            pos=(pos+step)%n
            continue
        lo,size=tiles[v-1]
        path=SMALL if size==16 else LARGE
        forward=i<=h
        t=v%2
        a,b=bits[p[i-1]],bits[v]
        if not forward:
            a,b=b,a
        a^=1-t
        b^=t
        w,=table((path,),1)[carry[v]^(1-t),carry[v+1]^t,a,b]
        if not forward:
            path=path[::-1]
        for j,u in enumerate(path):
            assert order[pos]==lo+u
            pos=(pos+step)%n
            mask[lo+u]=((w>>(j if forward else size-2-j))&1
                        if j<size-1 else b if forward else a)
    assert order[pos]==0
    lhs=bytearray((n+7)//8)
    rhs=bytearray(len(lhs))
    for i,v in enumerate(order):
        if mask[v]:
            u=order[(i+step)%n]
            lhs[v//8]|=1<<(v%8)
            rhs[u//8]|=1<<(u%8)
    assert int.from_bytes(lhs,'little')+int.from_bytes(rhs,'little')==2*((1<<n)-1)//3
    return sum(mask)


def physical(yes):
    from array import array
    from mod3_physical import compiled,tiles
    from window_decide import decide
    from trellis import decide as previous
    p=system(controls(1,yes))
    n,pairs=compiled(p)
    order=array('I',(v for u,v in pairs))
    assert len(order)==n
    print("drawing",yes,len(p),n,flush=True)
    # The reader checks simplicity, degree two, parity and the top pair.
    count=0
    for i,v in enumerate(order):
        u=order[i-1]
        if abs(u-v)==1:
            assert min(u,v)%2==1
            count+=1
    assert count==n//2-1
    def stream():
        for i in range(n-1,-1,-1):
            yield order[(i+53)%n],order[(i+54)%n]
    trace={} if yes else None
    gs,dom,f=read(n,stream(),trace)
    ans,info=decide(dom,f)
    assert ans[0]==("YES" if yes else "INFEASIBLE")
    assert info["field"] and info["k"]==7 and info["width"]==4
    assert signed_marginals(dom,f)
    total,shadows=table_oracle(dom,f)
    assert total==(7 if yes else 0) and bool(shadows)==yes
    print("direct table count and four-packet projections",total,shadows,flush=True)
    ref=eliminate(dom,laws(dom,f),3**7)
    assert ref[0]==("YES" if yes else "EXHAUSTED")
    old,oldinfo=previous(dom,f)
    assert old==["UNKNOWN"]
    uncapped,more=previous(dom,f,True)
    assert uncapped[0]==ans[0]
    print("decoded",info,"old",ref[0],oldinfo["width"],max(more["states"]),flush=True)
    if yes:
        assert verify(dom,f,ans)
        print("selected",packed_lift(gs,ans,trace,order),flush=True)
        del trace
    # Color the numerical path on the final cycle itself, checking both
    # pages by nesting. This invocation does not use the generator's colors.
    tiles(order)
    print("final pages checked",yes,flush=True)


def relation(rows):
    # Direct transition composition, independent of packet reduction.
    R={(j,j) for j in range(4)}
    for row in rows:
        R={(i,(u%2)*2+v) for i,u in R for v in (0,1)
           if row is None or (row[0]-((u*2+v)^row[1]).bit_count())%3!=2}
    return [''.join(str(int((i,j) in R)) for j in range(4)) for i in range(4)]


def finite():
    from itertools import combinations
    N=controls(1,False)
    A=N[:3]
    B=N[3:]
    C=controls(1,True)[3:]
    assert relation(A)==relation(A+A)==['1000','0110','0010','0111']
    assert relation(A+B)==relation(B)==['0111','1010','1000','1110']
    assert relation(A[1:]+C)==relation(A[1:]+A+C)==['1111','0111','1111','0111']
    for i,row in enumerate(relation(A[:1])):
        for j,t in enumerate(row):
            if t=='1':
                assert relation(A[1:]+C)[j][i]=='1'
    for q in (1,2,3):
        rows=controls(q,False)
        for j in range(len(rows)):
            M=relation(rows[:j]+[None]+rows[j+1:])
            assert any(M[i][i]=='1' for i in range(4))
    # No graph of possible hidden paths without loops and opposite pairs
    # has a directed triangle on each triple.
    best=0
    edges=list(combinations(range(4),2))
    for z in product((-1,0,1),repeat=6):
        pairs={e if sign>0 else e[::-1] for e,sign in zip(edges,z) if sign}
        score=sum(({(a,b),(b,c),(c,a)}<=pairs or {(a,c),(c,b),(b,a)}<=pairs)
                  for a,b,c in combinations(range(4),3))
        best=max(best,score)
    assert best==2
    print("30 deletions, transfer products, 729 oriented graphs, maximum",best)


def table_oracle(dom,f):
    """Exhaust every residual bit vector. Intersect extensions of each auxiliary
    directly in the read tables. No learned equations, no window indices.
    """
    from itertools import combinations
    binary=[j for j,d in enumerate(dom) if len(d)==2]
    aux=[j for j,d in enumerate(dom) if len(d)>2]
    assert len(binary)==14 and len(aux)==7
    tables=[]
    for scope,rows in f:
        if not any(j in aux for j in scope):
            assert len(scope)==1 and rows==[(dom[scope[0]][0],)]
            continue
        a,=[j for j in scope if j in aux]
        idx=[k for k,j in enumerate(scope) if j in binary]
        assert len(idx)==2
        extensions={}
        for t in rows:
            assert all(t[k]==dom[j][0] for k,j in enumerate(scope) if len(dom[j])==1)
            pair=tuple(t[k] for k in idx)
            extensions.setdefault(pair,set()).add(t[scope.index(a)])
        i,j=(binary.index(scope[k]) for k in idx)
        tables.append((a,i,j,extensions))
    good=[]
    for x in product(*(dom[j] for j in binary)):
        allowed={j:set(dom[j]) for j in aux}
        for a,i,j,E in tables:
            allowed[a].intersection_update(E.get((x[i],x[j]),()))
            if not allowed[a]:
                break
        else:
            good.append(x)
    shadows=[]
    target={0,7,11,13,14}
    for ids in combinations(range(14),4):
        words={sum(dom[binary[j]].index(x[j])<<i for i,j in enumerate(ids))
               for x in good}
        if any({u^w for w in words}==target for u in words):
            shadows.append(tuple(binary[j] for j in ids))
    return len(good),shadows


def source(rows):
    n=len(rows)
    return any(all((b-((4*x[i]+2*x[(i+1)%n]+x[(i+2)%n])^m).bit_count())%3!=2
                   for i,(b,m) in enumerate(rows))
               for x in product((0,1),repeat=n))


def scrambled():
    from window_decide import decide
    from trellis import decide as previous
    rng=Random(21031)
    for q in (1,2,4,8):
        for yes in (False,True):
            rows=controls(q,yes)
            r=len(rows)
            p=system(rows,rng.randrange(1000000))
            edges=[(v,p[i-1]) for i,v in enumerate(p)]
            rng.shuffle(edges)
            if q==1:
                edges=[(1<<u)+(1<<v) for u,v in edges]
            gs,d,f=read(len(p),edges)
            ans,stats=decide(d,f)
            assert ans[0]==("YES" if yes else "INFEASIBLE")
            assert stats["field"] and stats["k"]==r and stats["width"]==4
            assert len(stats["pivots"])==r and max(stats["states"])<=16
            try:
                solve(d,f,True)
            except Outside as exc:
                assert "dependent non-full" in str(exc)
            else:
                raise AssertionError("expected the defect budget to fail")
            if q==1:
                total,shadows=table_oracle(d,f)
                assert total==(7 if yes else 0) and bool(shadows)==yes
                assert signed_marginals(d,f)
                assert source(rows)==yes
            old,oi=previous(d,f)
            print("scrambled",r,yes,len(p),stats["width"],max(stats["states"]),
                  "Note 20",oi["width"],old[0],flush=True)


def fuzz():
    from window_decide import decide,run
    rng=Random(2176)
    assert decide([],[])[0]==["YES",[]]
    assert decide([], [([],[])])[0]==["EMPTY"]
    assert run(4,[(0,1),(1,0)])[0]==["UNKNOWN"]
    # Direct binary systems with arbitrary scopes, charges and signs.
    # Use their entire local tables, including rejected or singleton values.
    from residue import packets
    from collections import Counter
    stats=Counter()
    for _ in range(600):
        m=rng.randint(1,8)
        eq=[]
        for _ in range(rng.randint(1,8)):
            scope=rng.sample(range(m),rng.randint(1,min(m,5)))
            signs=[rng.choice((-1,1)) for j in scope]
            b=rng.randrange(3)
            allowed=[t for t in product(range(2),repeat=len(scope))
                     if sum(x*y for x,y in zip(t,signs))%3==b]
            eq.append((scope,allowed))
        expected=any(all(tuple(x[j] for j in scope) in allowed for scope,allowed in eq)
                     for x in product(range(2),repeat=m))
        _,d,f=packets(eq)
        try:
            ans,info=decide(d,f,budget=2**m)
        except Outside as e:
            assert str(e)=="expected two residual contributions"
            stats["outside"]+=1
            continue
        assert ans[0]!="UNKNOWN" and (ans[0]=="YES")==expected
        stats[ans[0]]+=1
    print("binary table checks",dict(stats))
    # Independent signed-window choices beyond the two special controls.
    stats=Counter()
    for _ in range(48):
        n=rng.choice((5,6,7,8,9,10))
        rows=[(rng.randrange(3),rng.randrange(8)) for j in range(n)]
        p=system(rows,rng.randrange(100000))
        ans,info=run(len(p),((v,p[i-1]) for i,v in enumerate(p)))
        assert ans[0]==("YES" if source(rows) else "INFEASIBLE")
        assert info["k"]==n and info["width"]==4 and info["field"]
        stats[ans[0]]+=1
    print("random signed windows",dict(stats))



def all_charges():
    """For fixed signs, test all 3**7 charges on direct four-bit tables."""
    from window_decide import decide
    from collections import Counter
    masks=[m for b,m in controls(1,False)]
    factors=[]
    n=len(masks)
    for i,m in enumerate(masks):
        f=[]
        ids=[i,(i+1)%n,(i+2)%n,n+i]
        for h in range(3):
            rows=[(a,b,c,d) for a,b,c,d in product(range(2),repeat=4)
                  if (((4*a+2*b+c)^m).bit_count()+d)%3==h]
            f.append((ids,rows))
        factors.append(f)
    stats=Counter()
    for charges in product(range(3),repeat=n):
        fs=[f[h] for f,h in zip(factors,charges)]
        answer,info=decide([[0,1]]*(2*n),fs)
        expected=source(list(zip(charges,masks)))
        assert answer[0]==("YES" if expected else "INFEASIBLE")
        assert info["field"] and info["k"]==n and info["width"]==4
        stats[answer[0]]+=1
    print("all 7-window charges",dict(stats))


if __name__=="__main__":
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument("--physical",choices=["yes","no","both"])
    opt=ap.parse_args()
    if not __debug__:
        raise RuntimeError("enable assertions")
    if opt.physical:
        if opt.physical!="no":
            physical(True)
        if opt.physical!="yes":
            physical(False)
    else:
        finite()
        all_charges()
        scrambled()
        fuzz()
