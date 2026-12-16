"""Small independent oracles for the observable residue class."""
from itertools import combinations,product,permutations
from random import Random
from collections import Counter
import json
from check import cubic,positive
from residue import Outside,packets,solve,verify,span,charges,member,eliminate
from residue_weights import read,run
from residue_stars import entrance
from residue_build import audit,build,ring


def brute(dom,factors):
    return any(all(tuple(r[j] for j in ids) in rows for ids,rows in factors)
               for r in product(*dom))


def integer_cases():
    from check import cycle,halves
    tested=ok=0
    for n in (6,8,10):
        for a in permutations(range(2,n,2)):
            for b in permutations(range(1,n,2)):
                if b[0]>b[-1]:
                    continue
                p=[v for t in zip((0,)+a,b) for v in t]
                weights=[(1<<u)+(1<<v) for u,v in cycle(p)]
                target=2*((1<<n)-1)//3
                if max(weights)>=target:
                    continue
                left=set(halves(weights[:n//2]))
                direct=any(target-x in left for x in halves(weights[n//2:]))
                proof=run(n,weights)
                assert proof[0] in ("YES","EMPTY") and (proof[0]=="YES")==direct
                assert run(n,weights[::-1],proof)
                tested+=1
                ok+=int(direct)
    print("small integer controls",tested,ok)


def compare(dom,factors):
    sat=brute(dom,factors)
    try:
        p=solve(dom,factors)
    except Outside:
        return "UNKNOWN"
    assert verify(dom,factors,json.loads(json.dumps(p)))
    assert (p[0]=="YES")==sat
    return p[0]


def finite():
    rng=Random(716)
    stats=Counter()
    for n in range(2,6):
        for _ in range(100):
            rel=[]
            for j in range(4):
                s=sorted(rng.sample(range(n),rng.randint(1,n)))
                rel.append((s,[t for t in product((0,1),repeat=len(s))
                               if rng.randrange(8)<5]))
            _,dom,f=packets(rel)
            assert brute([[0,1]]*n,rel)==brute(dom,f)
            stats[compare(dom,f)]+=1
    # Three pairwise disequalities on a triangle force a nonbinary solution.
    # Every pair of distinct columns is independent. Direct summands handle
    # a unique nonbinary solution via BLOCKED.
    dom=[[0,1]]*3
    f=[([i,j],[(0,1),(1,0)]) for i,j in combinations(range(3),2)]
    assert compare(dom,f)=="BLOCKED"
    print("finite tables",dict(stats))


def sums():
    rng=Random(9871)
    count=Counter()
    for _ in range(2000):
        m=rng.randrange(1,6)
        dom=[list(range(rng.randrange(1,5))) for _ in range(m)]
        rank_bound=rng.randrange(1,7)
        eq=[(i,{(h,t):rng.randrange(3) for h in range(m) for t in dom[h] if t},
             rng.randrange(3)) for i in range(rank_bound)]
        def ok(ts):
            return all(sum(a.get((h,t),0) for h,t in enumerate(ts))%3==b for _,a,b in eq)
        try:
            tag,values=eliminate(dom,eq)
        except Outside:
            count["UNKNOWN"]+=1
            continue
        count[tag]+=1
        assert (tag=="YES")==any(ok(t) for t in product(*dom))
        if tag=="YES":
            assert ok(values)
    print("independent set sums",dict(count))


def vector_test():
    # Arbitrary latent bijections to F3^2. Four constraints, one dependency.
    rng=Random(197)
    edge=list(combinations(range(4),2))
    letters=list(product(range(3),repeat=2))
    maps=[rng.sample(letters,9) for _ in edge]
    dom=[list(range(9)) for _ in edge]
    for charge in (0,1):
        f=[]
        for i in range(4):
            ids=[j for j,e in enumerate(edge) if i in e]
            def allowed(row):
                return all(sum((1 if i==edge[j][0] else -1)*maps[j][a][k]
                               for j,a in zip(ids,row))%3==int(i==k==0)*charge
                           for k in range(2))
            f.append((ids,[r for r in product(range(9),repeat=3) if allowed(r)]))
        assert len(charges(dom,f))==8
        p=solve(dom,f)
        assert verify(dom,f,p) and p[0]==("NO" if charge else "YES")
    print("permuted nine-state domains, dimension two, YES and NO")


def nonlinear():
    rng=Random(41102)
    results=Counter()
    for n in (4,5,7):
        for k in range(4):
            b=[rng.randrange(3) for _ in range(n-1)]
            b.append((k%2-sum(b))%3)
            system=ring(n,b)
            rng.shuffle(system)
            if k>=2:
                flip=[rng.choice([1,-1]) for _ in range(n)]
                system=[([x*flip[x-1] for x in r],b) for r,b in system]
            p=build(system)
            weights=[(1<<v)+(1<<p[i-1]) for i,v in enumerate(p)]
            rng.shuffle(weights)
            gs,d,f=read(len(p),weights)
            assert len(gs)==len(f)==n and all(len(g)==2 for g in gs)
            assert member(d,f)
            for ids,rel in f:
                assert len(ids)==3 and len(rel) in (21,22)
                assert len(span(tuple(v>>i&1 for v in r for i in range(2))+(1,)
                                for r in rel))==7
            oracle=any(all(sum((1 if j>0 else -1)*z[abs(j)-1] for j in row)%3==h
                           for row,h in system) for z in product(range(3),repeat=n))
            cert=run(len(p),weights)
            assert run(len(p),weights[::-1],cert)
            assert cert[0]==("YES" if oracle else "NO")
            assert oracle==brute(d,f)==(k%2==0)
            if not oracle:
                assert all(any(any(row) for row in t) for t in cert[1])
                cert[1][0][0][0]=(cert[1][0][0][0]+1)%3
                assert not verify(d,f,cert)
            else:
                cert[1][0]=5
                assert not verify(d,f,cert)
            results[int(oracle)]+=1
    print("nonlinear unwrapped integer cases, NO YES",results[0],results[1])
    # A genuinely different wiring for the same observable language.
    for b in (0,1):
        p=build(ring(4,[0,1,2,b]),nonlinear=False)
        assert run(len(p),[(x,p[j-1]) for j,x in enumerate(p)])[0]==("NO" if b else "YES")


def source(n,edges,charge,full,rng):
    # Independent tuple generator for the Note 16 control.
    port=[[] for _ in range(n)]
    conditions=[]
    for e,(a,b) in enumerate(edges):
        pair=[]
        for u in (a,b):
            t=tuple(range(1+6*e+3*len(pair),4+6*e+3*len(pair)))
            pair.append(t)
            port[u].append(t)
            conditions.append(([t],None))
        conditions.append((pair,0))
    conditions.extend(zip(port,charge))
    cnf=[]
    nv=6*len(edges)
    for group,h in conditions:
        for vals in product(list(product((0,1),repeat=3)),repeat=len(group)):
            valid=all(sum(v)==1 for v in vals)
            if h is None and valid:
                continue
            if h is not None and (not valid and not full or
                                  valid and sum(v.index(1) for v in vals)%3==h):
                continue
            clause=[(-x if a else x) for t,r in zip(group,vals) for x,a in zip(t,r)]
            rng.shuffle(clause)
            while len(clause)>3:
                nv+=1
                bit=rng.choice([-nv,nv])
                cnf.append((clause.pop(),bit,clause.pop()))
                clause.append(-bit)
                # Keep the usual chain, with previous link at the end.
            cnf.append(tuple(clause))
    rng.shuffle(cnf)
    raw=positive(nv,cnf)
    raw=[raw[0]]+[rng.sample(r,3) for r in rng.sample(raw[1:],len(raw)-1)]
    rows=cubic(raw)
    perm=rng.sample(range(len(rows)),len(rows))
    return [tuple(perm[x] for x in rng.sample(r,3)) for r in rng.sample(rows,len(rows))]


def old(full):
    rng=Random(1918)
    from mod3_independent import blinded_cubic,vectors
    for edges,b in [([(0,1),(2,3)],[0,1,0,2]),
                    ([(0,1),(2,3)],[0,0,1,2]),
                    ([(0,1),(1,0),(0,1)],[1,2]),
                    ([(0,1),(1,0),(0,1)],[1,1])]:
        r=blinded_cubic(len(b),edges,b,Random(71))
        _,dom,f=entrance(r,len(r))
        assert member(dom,f)
        assert (compare(dom,f)=="YES")==bool(vectors(len(b),edges,b))
    print("old disconnected and parallel controls 4")
    for n,allbits in [(2,False),(3,True),(4,False)]+([(4,True)] if full else []):
        edges=list(combinations(range(n),2))
        for z in [0,1]:
            b=[z]+[0]*(n-1)
            rows=source(n,edges,b,allbits,rng)
            gs,dom,f=entrance(rows,len(rows))
            proof=solve(dom,f)
            assert verify(dom,f,proof)
            assert member(dom,f)
            assert (proof[0]=="YES")== (z==0)
            if n==4:
                assert len(gs)==6 and len(f)==4
                assert all(len(d)==3 for d in dom)
            print("old core",n,allbits,z,len(rows),proof[0],flush=True)


if __name__=="__main__":
    import sys
    if not __debug__:
        raise RuntimeError("enable assertions")
    audit()
    integer_cases()
    finite()
    sums()
    vector_test()
    nonlinear()
    old("--full" in sys.argv)
