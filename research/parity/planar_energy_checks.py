"""Generators and independent finite checks for Note 22."""
from itertools import product,combinations
from random import Random
import networkx as nx
from planar_energy import decide,minimize,energy_graph,coefficients
from residue import Outside,verify
from residue_weights import read
from residue_build import build
from window_decide import systematic,schedule,recover


def controls(yes):
    masks=[0,0,0,3,3,0] if yes else [0,2,2,3,3,0]
    scopes=[(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(1,3,4)]
    return [(s,m) for s,m in zip(scopes,masks)]


def compile_rows(n,rows,seed=None):
    """Each mask has its high bit on the first position of the triple."""
    m=len(rows)
    system=[]
    for i,(s,mask) in enumerate(rows):
        a,b,c=[(j+1)*(-1 if mask&(4>>t) else 1) for t,j in enumerate(s)]
        p,t=n+i+1,n+m+i+1
        system.append(([a,b,-t],0))
        system.extend([([t,c,p],(2-mask.bit_count())%3) for _ in range(2)])
    restricted=range(1,n+m+1)
    if seed is not None:
        rng=Random(seed)
        perm=rng.sample(range(1,n+2*m+1),n+2*m)
        for row,_ in system:
            row[:]=[(1 if v>0 else -1)*perm[abs(v)-1] for v in row]
            rng.shuffle(row)
        rng.shuffle(system)
        restricted=perm[:n+m]
    return build(system,nonlinear=False,restrict=restricted)


def physical(yes):
    from array import array
    from mod3_physical import compiled,tiles
    from window_checks import packed_lift
    from residue_boundary import signed_marginals
    p=compile_rows(5,controls(yes))
    n,stream=compiled(p)
    order=array("I",(v for u,v in stream))
    assert len(order)==n
    print("drawn",yes,len(p),n,flush=True)
    count=0
    for i,v in enumerate(order):
        u=order[i-1]
        if abs(u-v)==1:
            assert min(u,v)%2==1
            count+=1
    assert count==n//2-1
    def weights():
        for j in range(n-1,-1,-1):
            yield order[(j+49)%n],order[(j+50)%n]
    trace={} if yes else None
    gs,dom,f=read(n,weights(),trace)
    ans,stats=decide(dom,f)
    print("from weights",stats,ans[0],flush=True)
    assert ans[0]==("YES" if yes else "INFEASIBLE")
    assert signed_marginals(dom,f)
    free,eq,field,words,data=systematic(dom,f)
    raw=nx.Graph(e for _,row,h in eq for e in combinations(row,2))
    assert field and len(free)==5 and raw.number_of_edges()==10
    assert not nx.check_planarity(raw)[0]
    counts=packet_oracle(dom,f)
    print("observable and packet counts",counts,flush=True)
    assert counts[0]==(8 if yes else 0)
    if yes:
        assert verify(dom,f,ans)
        print("selected",packed_lift(gs,ans,trace,order),flush=True)
        del trace
    tiles(order)
    print("outer pages verified",yes,flush=True)


def packet_oracle(dom,f):
    """Intersect actual auxiliary domains, with no learned identities."""
    binary=[j for j,d in enumerate(dom) if len(d)==2]
    aux=[j for j,d in enumerate(dom) if len(d)==4]
    assert (len(binary),len(aux))==(11,6)
    total=words=0
    for vals in product(*(dom[j] for j in binary)):
        x={j:d[0] for j,d in enumerate(dom) if len(d)==1}
        x.update(zip(binary,vals))
        options={j:set(dom[j]) for j in aux}
        for scope,table in f:
            if len(scope)==1:
                assert (x[scope[0]],) in table
                continue
            a,=[j for j in scope if j in aux]
            options[a]&={t[scope.index(a)] for t in table
                         if all(j==a or x[j]==v for j,v in zip(scope,t))}
        if all(options.values()):
            from math import prod
            total+=1
            words+=prod(map(len,options.values()))
    return total,words


def mesh(h,yes):
    """h even, side r=h^2. Grid labels precede the centers and four end variables."""
    assert h>=2 and not h%2
    r=h*h
    cell=lambda i,j: i*(r+1)+j
    start=(r+1)**2
    wire=start+r*r
    end=wire+2*r
    rows=[]
    for i in range(r):
        for j in range(r):
            a,b,c,d=cell(i,j),cell(i,j+1),cell(i+1,j+1),cell(i+1,j)
            t=start+i*r+j
            rows.extend([((t,a,b),0),((t,b,d),0),((t,d,a),0)])
            if i<r-1:
                rows.append(((b,c,d),0))
    for j in range(r):
        L,R,d=cell(r,j),cell(r,j+1),cell(0,j%h)
        a,b=wire+2*j,wire+2*j+1
        rows.extend([((L,a,b),0),((R,a,d),4),((R,b,d),2),((a,b,d),4)])
    for i,(s,m) in enumerate(controls(yes)):
        rows.append((tuple(end+j-1 if j else cell(r,r if i==0 else 0) for j in s),m))
    n=end+4
    assert n==2*r*r+4*r+5 and len(rows)==4*r*r+3*r+6
    assert len(set(frozenset(s) for s,m in rows))==len(rows)
    return n,rows


def equations(n,rows):
    return [(n+i,{j:2 if mask&(4>>k) else 1 for k,j in enumerate(s)},
             (2-mask.bit_count())%3) for i,(s,mask) in enumerate(rows)]


def valid(x,rows):
    return all(sum(x[j]^int(bool(mask&(4>>i))) for i,j in enumerate(s)) in (1,2)
               for s,mask in rows)


def control_checks():
    for yes in (False,True):
        rows=controls(yes)
        answers=[x for x in product((0,1),repeat=5) if valid(x,rows)]
        assert len(answers)==(8 if yes else 0)
        if not yes:
            assert all(any(valid(x,rows[:i]+rows[i+1:]) for x in product((0,1),repeat=5))
                       for i in range(6))
        extended=[]
        for x in answers:
            extended.append(x+tuple(2-sum(x[j]^int(bool(m&(4>>k))) for k,j in enumerate(s))
                                    for s,m in rows))
        if yes:
            assert {tuple(x[j] for j in (0,8,9)) for x in extended if not x[10]}=={
                (1,1,1),(1,0,0),(0,1,0),(0,0,1)}
        eq=equations(5,rows)
        G,off=energy_graph(range(5),eq)
        assert nx.check_planarity(G)[0] and nx.is_connected(G.subgraph(range(5)))
        split=[(p,{5 if i==0 and j==0 else j:c for j,c in row.items()},b)
               for i,(p,row,b) in enumerate(eq)]
        G,_=energy_graph(range(6),split)
        G.add_edge(0,5)
        assert nx.check_planarity(G)[0]
        altered=[((5,1,2),0)]+rows[1:]
        assert sum(valid(x,altered) and x[0]!=x[5] for x in product((0,1),repeat=6))==(
            8 if yes else 6)
        p=compile_rows(5,rows,123)
        weights=[(1<<v)+(1<<p[i-1]) for i,v in enumerate(p)]
        Random(444).shuffle(weights)
        gs,dom,f=read(len(p),weights)
        ans,info=decide(dom,f)
        assert info["minimum"]==int(not yes) and info["k"]==5
        assert packet_oracle(dom,f)==((8,30) if yes else (0,0))
        print("shuffled integers",yes,len(p),ans[0],info,flush=True)


def local_checks():
    wire=[((0,2,3),0),((1,2,4),4),((1,3,4),2),((2,3,4),4)]
    for t in product((0,1),repeat=5):
        L,R,a,b,d=t
        assert valid(t,wire)==(L!=R and a==b==R)
        violations=sum(not valid(t,[w]) for w in wire)
        assert 4*violations==4+((-1)**L-(-1)**R)*((-1)**a+(-1)**b)
    for i in range(4):
        for v in (0,1):
            assert any(valid((v,v)+t,wire[:i]+wire[i+1:]) for t in product((0,1),repeat=3))
    # Minimum weight contributed by the center and its three pivots.
    for v,a,b,t in product(range(3),repeat=4):
        if v:
            c=int(bool(a))+int(bool(b))
            w=sum(j%3!=0 for j in (t,t+v+a,t+v+b,t+a+b))
            assert w>=2-c/2
    print("link and wheel identities")

def mesh_checks(pre=False):
    for h in (2,4):
        for yes in (False,True):
            n,rows=mesh(h,yes)
            eq=equations(n,rows)
            x,stats=minimize(list(range(n)),eq)
            assert valid(x,rows)==yes and stats["minimum"]==int(not yes)
            assert stats["k"]==n
            assert not nx.check_planarity(nx.Graph(e for s,m in rows
                                                    for e in combinations(s,2)))[0]
            incidences=[{i for i,(s,m) in enumerate(rows) if j in s} for j in range(n)]
            assert len(set(map(frozenset,incidences)))==n
            assert min(map(len,incidences))>=2
            assert all(len(incidences[j])>=3 or any(s[-1]==j for s,m in rows)
                       for j in range(n))
            print("grid",h,yes,n,len(rows),stats["minimum"],flush=True)
            if pre and h==2:
                p=compile_rows(n,rows,6241)
                _,dom,f=read(len(p),((v,p[i-1]) for i,v in enumerate(p)))
                ans,st=decide(dom,f)
                free,actual,field,_,_=systematic(dom,f)
                assert field and len(free)==n and len(actual)==len(rows)
                assert st["minimum"]==int(not yes)
                w=max(map(len,schedule(recover(free,actual),actual)[0]))
                print("grid before drawing",yes,len(p),w,st,flush=True)


def distinguish():
    """Check the cut construction on 40 orders, without the energy solver."""
    h=4
    r=h*h
    n,rows=mesh(h,True)
    rng=Random(5400)
    cell=lambda i,j:i*(r+1)+j
    side=r-2
    interior={cell(i,j) for i in range(side) for j in range(side)}
    maps=[]
    for i in range(r):
        for j in range(r):
            t=(r+1)**2+i*r+j
            maps.append((t,(cell(i,j),cell(i,j+1),cell(i+1,j))))
    end=next(v for v in product((0,1),repeat=5) if v[0]==0 and valid(v,controls(True)))

    def witness(color,marks,bits):
        x=[0]*n
        for i in range(r):
            for j in range(r+1):
                x[cell(i,j)]=int((i-j-color)%3==2)
        for v,b in zip(marks,bits):
            x[v]=b
        for j in range(r+1):
            x[cell(r,j)]=j%2
        for t,rim in maps:
            x[t]=int(sum(x[j] for j in rim)<=1)
        for j in range(r):
            a=(r+1)**2+r*r+2*j
            x[a]=x[a+1]=x[cell(r,j+1)]
        x[-4:]=end[1:]
        assert valid(x,rows)
        return x

    for _ in range(40):
        order=list(range(n))
        rng.shuffle(order)
        left=set()
        for v in order:
            left.add(v)
            if len(left&interior)==side*side//2:
                break
        sets=[{} for _ in range(3)]
        for t,(a,b,d) in maps:
            for y in (b,d):
                if a in interior and y in interior and (a in left)!=(y in left):
                    v=y if (t in left)==(a in left) else a
                    i,j=divmod(v,r+1)
                    sets[(i-j)%3][v]=t
        color=max(range(3),key=lambda c:len(sets[c]))
        marks=sets[color]
        assert len(marks)*24>=side
        assert len(set(marks.values()))==len(marks)
        u=witness(color,marks,[0]*len(marks))
        v=witness(color,marks,[1]*len(marks))
        assert all(u[t]==1 and v[t]==0 and (j in left)!=(t in left)
                   for j,t in marks.items())
        assert not valid([u[j] if j in left else v[j] for j in range(n)],rows)
    print("40 splicing controls",flush=True)


def randomized():
    # Brute force over free bits. Compare all energies, including cancellation.
    rng=Random(22071)
    sat=no=outside=0
    for rep in range(800):
        n=rng.randrange(1,9)
        m=rng.randrange(16)
        eq=[]
        for i in range(m):
            if rep%3 and n>=3:
                scope=rng.sample(range(n),3)
                t={j:rng.choice((1,2)) for j in scope}
                b=(2-sum(v==2 for v in t.values()))%3
            else:
                t={j:rng.choice((1,2)) for j in rng.sample(range(n),rng.randrange(min(n,3)+1))}
                b=rng.randrange(3)
            eq.append((n+i,t,b))
        co=coefficients(eq)
        best=m+1
        for x in product((0,1),repeat=n):
            bad=sum((b-sum(a*x[j] for j,a in row.items()))%3==2 for _,row,b in eq)
            assert 8*bad==sum(w*(-1)**sum(x[j] for j in s) for s,w in co.items())
            best=min(bad,best)
        try:
            x,st=minimize(list(range(n)),eq)
        except Outside as exc:
            assert str(exc) in ("surviving cubic term","nonplanar interactions")
            outside+=1
            continue
        assert st["minimum"]==best
        no+=int(best>0)
        sat+=int(best==0)
    assert minimize([],[])[1]["minimum"]==0
    assert decide([],[])[0]==["YES",[]]
    assert decide([], [([],[])])[0]==["EMPTY"]
    print("exhaustive energy oracles",sat,no,outside,flush=True)


if __name__=="__main__":
    import argparse
    if not __debug__:
        raise RuntimeError("enable assertions")
    ap=argparse.ArgumentParser()
    ap.add_argument("--physical",choices=("yes","no","both"))
    ap.add_argument("--grid-weights",action="store_true")
    args=ap.parse_args()
    if args.physical:
        for flag,label in [(True,"yes"),(False,"no")]:
            if args.physical in (label,"both"):
                physical(flag)
    else:
        local_checks()
        control_checks()
        distinguish()
        randomized()
        mesh_checks(args.grid_weights)
