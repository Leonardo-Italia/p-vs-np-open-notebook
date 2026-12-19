"""Checks for the signed-window charge boundary in Note 23. Requires NetworkX."""
from array import array
from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from planar_energy import coefficients, decide, energy_graph
from residue import verify
from residue_boundary import signed_marginals
from residue_build import build
from residue_weights import read
from window_decide import systematic


def equations(n, rows):
    return [(n+i, {j:2 if mask & (4>>t) else 1 for t,j in enumerate(scope)},
             (charge-mask.bit_count())%3)
            for i,(scope,mask,charge) in enumerate(rows)]


def compile_triples(n, rows):
    triples=[]
    for i,(scope,mask,charge) in enumerate(rows):
        a,b,c=[(j+1)*(-1 if mask & (4>>t) else 1) for t,j in enumerate(scope)]
        p,t=n+i+1,n+len(rows)+i+1
        triples.append(([a,b,-t],0))
        triples.extend([([t,c,p],(charge-mask.bit_count())%3) for _ in range(2)])
    return triples


def compile_rows(n, rows):
    return build(compile_triples(n,rows),nonlinear=False,restrict=range(1,n+len(rows)+1))


def micro(yes,only_zero=False):
    if only_zero:
        return [((0,1,3),0,0),((0,1,3),1,0),((0,2,3),0,0),((0,2,3),7,0),
                ((0,1,2),0 if yes else 3,0)]
    r=[((0,1,2),0,0),((0,1,2),1,0)]
    if not yes:
        r.extend([((0,1,2),1,2),((0,1,2),3,2)])
    return r+[((0,1,3),1,2),((0,2,3),2 if yes else 0,2)]


def packet_oracle(dom,f):
    """Check decoder tables without resort to affine relations."""
    from math import prod
    bits=[j for j,d in enumerate(dom) if len(d)==2]
    aux=[j for j,d in enumerate(dom) if len(d)==4]
    assert len(bits)==len(aux)+4
    total=words=0
    for vals in product(*(dom[j] for j in bits)):
        x={j:d[0] for j,d in enumerate(dom) if len(d)==1}
        x.update(zip(bits,vals))
        options={j:set(dom[j]) for j in aux}
        for scope,table in f:
            if len(scope)==1:
                assert (x[scope[0]],) in table
                continue
            a,=[j for j in scope if j in aux]
            options[a]&={t[scope.index(a)] for t in table
                         if all(j==a or x[j]==v for j,v in zip(scope,t))}
        if all(options.values()):
            total+=1
            words+=prod(map(len,options.values()))
    return total,words


def check_micro(yes,full,only_zero=False):
    rows=micro(yes,only_zero)
    algebra_audit(4,rows)
    p=compile_rows(4,rows)
    if full:
        from mod3_physical import compiled, tiles
        from window_checks import packed_lift
        n,stream=compiled(p)
        order=array("I",(v for _,v in stream))
        assert len(order)==n
        print("drawn",yes,len(p),n,flush=True)
        count=0
        for i,v in enumerate(order):
            u=order[i-1]
            if abs(u-v)==1:
                assert min(u,v)%2==1
                count+=1
        assert count==n//2-1
        weights=((order[(j+49)%n],order[(j+50)%n]) for j in range(n-1,-1,-1))
    else:
        n=len(p)
        weights=[(1<<v)+(1<<p[i-1]) for i,v in enumerate(p)]
        Random(23).shuffle(weights)
    trace={} if full and yes else None
    gs,dom,f=read(n,weights,trace)
    free,eq,field,_,_=systematic(dom,f)
    assert field and signed_marginals(dom,f)
    if not full:
        k,tests=project_local(dom,f)
        assert k==4 and oracle(tests)==yes
    assert len(free)==4 and len(eq)==len(rows)
    assert all(len(a)==3 for _,a,_ in eq)
    if only_zero:
        co=coefficients(eq)
        assert [abs(w) for s,w in co.items() if len(s)==3]==[3]
        counts=packet_oracle(dom,f)
        from window_decide import decide as frontier
        ans,stats=frontier(dom,f)
        assert counts[0]==int(yes)
        assert ans[0]==("YES" if yes else "INFEASIBLE")
        print("pure",yes,n,stats["width"],counts,ans[0],flush=True)
    else:
        G,_=energy_graph(free,eq)
        assert nx.is_isomorphic(G,nx.cycle_graph(5))
        assert {d["weight"] for _,_,d in G.edges(data=True)}=={2}
        counts=packet_oracle(dom,f)
        assert counts[0]==int(yes)
        ans,stats=decide(dom,f)
        assert ans[0]==("YES" if yes else "INFEASIBLE")
        assert stats["minimum"]==int(not yes)
        print("read",yes,n,stats,counts,ans[0],flush=True)
    if yes:
        assert verify(dom,f,ans)
        if full:
            print("selected",packed_lift(gs,ans,trace,order),flush=True)
    if full:
        tiles(order)
        print("two pages checked",yes,flush=True)


def incidence(C):
    q=len(C)
    assert q and all(len(r)==len(set(r))==3 for r in C)
    G=nx.Graph((v,q+j) for j,row in enumerate(C) for v in row)
    assert set(G)==set(range(2*q)) and all(d==3 for _,d in G.degree)
    assert nx.check_planarity(G)[0]
    return G


def mixed(C,L):
    """Build ordered (scope, mask, charge) tests. Variable IDs start at zero."""
    assert L>=2 and not L%2
    q=len(C)
    components=list(nx.connected_components(incidence(C)))
    wires=[]
    triangles=[]
    pins=[]
    n=q

    def new():
        nonlocal n
        n+=1
        return n-1

    for j,row in enumerate(C):
        A,B,F=[[new() for _ in row] for _ in range(3)]
        triangles.append((tuple(F),0))
        for i,v in enumerate(row):
            u,w,z,t,a,b=(new() for _ in range(6))
            wires.extend([(v,A[i]),(A[i],B[i]),(B[i],F[i]),(A[i],u),
                          (B[(i+1)%3],w),(t,z)])
            triangles.append(((u,w,z),1))
            pins.append((a,b,t))

    joins=[]
    for i,comp in enumerate(components):
        idx=18*min(v-q for v in comp if v>=q)+5
        a,b=wires[idx]
        if i:
            mid=new()
            wires.extend([(a,mid),(joins[-1],mid)])
            a=mid
        if i+1<len(components):
            mid=new()
            wires.append((a,mid))
            joins.append(mid)
            a=mid
        wires[idx]=(a,b)

    rows=[]
    def twice(scope,mask):
        rows.extend([(scope,mask,2)]*2)

    def path(a,b,sign,wire=False):
        for step in range(L-1):
            t=new()
            if wire and not step:
                rows.extend([((a,b,t),2,2),((a,b,t),3,2)])
            twice((a,b,t),4 if sign==1 else 0)
            if step%2==0:
                a,sign=t,1
            else:
                b,sign=t,-sign

    for s,mask in triangles:
        twice(s,mask)
        for i,j in combinations(range(3),2):
            sign=-1 if (mask>>(2-i)^mask>>(2-j))&1 else 1
            path(s[i],s[j],sign)
    for a,b,t in pins:
        rows.extend([((a,b,t),0,0),((a,b,t),1,0)]*2)
        twice((a,b,t),0)
        path(a,t,1)
        path(b,t,1)
    for a,b in wires:
        path(a,b,-1,True)
    return n,rows


def algebra_audit(n,rows):
    """Incidences at both the window and mixer levels of Notes 20 and 21."""
    m=len(rows)
    I=[set() for _ in range(n)]
    J=[set() for _ in range(n+2*m)]
    for i,(s,mask,c) in enumerate(rows):
        assert len(set(s))==3
        for v in s:
            I[v].add(i)
        a,b,w=s
        for h,row in enumerate(((a,b,n+m+i),(n+m+i,w,n+i),(n+m+i,w,n+i))):
            for v in row:
                J[v].add(3*i+h)
    for table in (I,J):
        assert len(set(map(frozenset,table)))==len(table)
        assert min(map(len,table))>=2
    assert min(map(len,J[:n]))>=3
    return max(map(len,I))


def marked_faces(G,marks):
    ok,E=nx.check_planarity(G)
    assert ok
    seen=set()
    faces=[]
    for a,b in E.edges:
        if (a,b) not in seen:
            faces.append(set(E.traverse_face(a,b,seen))&marks)
    assert sum(map(len,faces))==len(marks)
    return sum(map(bool,faces))


def audit(C,L):
    n,rows=mixed(C,L)
    assert algebra_audit(n,rows)<=20
    q=len(C)
    c=nx.number_connected_components(incidence(C))
    e=36*q+3*(c-1)
    assert n==e*L-8*q-c+1 and len(rows)==2*e*L-10*q
    eq=equations(n,rows)
    co=coefficients(eq)
    assert co[()]==4*(e*L-2*q)
    assert all(len(s)<=2 and abs(w)==4 for s,w in co.items() if s)
    assert all(w==4 for s,w in co.items() if len(s)==1)
    G,_=energy_graph(range(n),eq)
    marks=set(G[-1])
    assert len(marks)==6*q
    assert not nx.check_planarity(G)[0]
    G.remove_node(-1)
    assert G.number_of_edges()==e*L and nx.is_connected(G)
    assert nx.is_bipartite(G) and max(dict(G.degree).values())==3
    assert marks=={v for v,d in G.degree if d==1}
    faces=marked_faces(G,marks)
    assert q+c+1<=faces<=3*q
    # Trace the maximal paths with internal degree two.
    H=nx.Graph()
    for a in G:
        if G.degree(a)==2:
            continue
        for b in G[a]:
            old=a
            length=1
            while G.degree(b)==2:
                old,b=b,next(v for v in G[b] if v!=old)
                length+=1
            assert length==L
            H.add_edge(a,b)
    assert H.number_of_edges()==e and nx.girth(H)==3
    assert all(not (set(H[v])&marks) for v in marks)
    raw=nx.Graph(pair for s,m,b in rows for pair in combinations(s,2))
    assert nx.check_planarity(raw)[0]
    return n,rows,faces


def allowed(mask,b):
    return {x for x in product(range(2),repeat=3)
            if (b-sum(t^(mask>>(2-i)&1) for i,t in enumerate(x)))%3!=2}


def oracle(rows):
    """Generic table search with projection propagation, no energy or gadget map."""
    domains={}
    by={}
    for s,m,c in rows:
        key=tuple(sorted(s))
        opts={tuple(t[s.index(j)] for j in key) for t in allowed(m,c)}
        by.setdefault(key,opts).intersection_update(opts)
        for v in s:
            domains[v]={0,1}
    near={i:[] for i in domains}
    for s in by:
        for i in s:
            near[i].append(s)

    order=sorted(domains,key=lambda i:(-sum(len(by[s])==2 for s in near[i]),-len(near[i]),i))

    def search(d,queue):
        todo=set(queue)
        while todo:
            s=todo.pop()
            opts=[x for x in by[s] if all(t in d[i] for i,t in zip(s,x))]
            if not opts:
                return None
            for j,i in enumerate(s):
                new={x[j] for x in opts}
                if new!=d[i]:
                    d[i]=new
                    todo.update(near[i])
        i=next((v for v in order if len(d[v])>1),None)
        if i is None:
            return {v:next(iter(d[v])) for v in d}
        for t in d[i]:
            sub=d.copy()
            sub[i]={t}
            ans=search(sub,near[i])
            if ans is not None:
                return ans
        return None

    ans=search(domains,by)
    if ans is not None:
        assert all(tuple(ans[v] for v in s) in allowed(m,c) for s,m,c in rows)
    return ans is not None


def pure(C):
    """Charge zero only. The uncancelled cubic supports form a matching."""
    q=n=len(C)
    rows=[]
    anchors={}
    def new():
        nonlocal n
        n+=1
        return n-1

    def wire(a,b):
        w=new()
        rows.extend([((a,b,w),0,0),((a,b,w),7,0)])

    def binary(a,b,mask):
        p,d=new(),new()
        rows.extend([((a,b,p),mask,0),((p,a,d),0,0),((p,a,d),2,0)])
        return p

    for j,row in enumerate(C):
        A,B,F=[[new() for _ in row] for _ in range(3)]
        left,right=new(),new()
        rows.append(((F[0],F[1],left),0,0))
        wire(left,right)
        binary(right,F[2],0)
        for i,v in enumerate(row):
            a,b=new(),new()
            wire(v,A[i])
            wire(A[i],B[i])
            wire(B[i],F[i])
            wire(A[i],a)
            wire(B[(i+1)%3],b)
            anchors[j]=binary(a,b,6)
    hubs=[anchors[min(v-q for v in comp if v>=q)]
          for comp in nx.connected_components(incidence(C))]
    for a,b in zip(hubs,hubs[1:]):
        wire(a,b)
    return n,rows


def pure_check(C,target):
    n,rows=pure(C)
    algebra_audit(n,rows)
    co=coefficients(equations(n,rows))
    triples=[s for s in co if len(s)==3]
    assert len(triples)==5*len(C)
    assert len(set().union(*triples))==3*len(triples)
    G=nx.Graph(pair for scope,_,_ in rows for pair in combinations(scope,2))
    H=nx.Graph(s for s in co if len(s)==2)
    for graph in G,H:
        assert len(graph)==n and nx.is_connected(graph) and nx.check_planarity(graph)[0]
    assert oracle(rows)==bool(target)


def distinct_check():
    """Affine intersections on one support, including equal-parity centers."""
    types=[allowed(m,0) for m in range(8)]
    def xor3(a,b,c):
        return tuple(x^y^z for x,y,z in zip(a,b,c))
    cnt=0
    for z in range(1,256):
        if z.bit_count()<2:
            continue
        rel=set.intersection(*(t for j,t in enumerate(types) if (z>>j)&1))
        assert all(xor3(a,b,c) in rel for a,b,c in product(rel,repeat=3))
        cnt+=1
    assert cnt==247
    for x,y,z in product(range(2),repeat=3):
        assert any((x,y,t) in types[0] and (t,z,1) in types[0]
                   for t in (0,1))==bool(x or y or z)
        assert ((x,y,z) in types[0]&types[7])==(x==y==z)
        assert ((x,y,z) in types[0]&types[2])==(x==z==1)
        assert ((x,y,1) in types[6])==(not(x and y))
    print("affine intersections",cnt)


def project_local(dom,f):
    """Read ternary tables directly, without computing a global field basis."""
    groups={j:[] for j,d in enumerate(dom) if len(d)==4}
    count=Counter()
    for s,opts in f:
        if len(s)==1:
            assert len(dom[s[0]])==1 and opts
            continue
        a,=[j for j in s if j in groups]
        groups[a].append((s,set(opts)))
        count.update(s)
    assert all(len(d) in (1,2,4) for d in dom)
    pivots={j for j,d in enumerate(dom) if len(d)==2 and count[j]==4}
    free=sorted(j for j,d in enumerate(dom) if len(d)==2 and j not in pivots)
    index={j:i for i,j in enumerate(free)}
    predicates={frozenset(allowed(m,h)):(m,h) for h in (0,2) for m in range(8)}
    rows=[]
    for a,tables in groups.items():
        neighbors=set().union(*(set(s) for s,t in tables))-{a}
        z,=neighbors&pivots
        assert sum(z in s for s,t in tables)==4
        pivots.remove(z)
        fixed={j for j in neighbors if len(dom[j])==1}
        args=sorted(neighbors-fixed-{z})
        assert len(args)==3 and len(tables)==6
        scope=(*args,a,z,*sorted(fixed))
        possible=set()
        for v in product(*(dom[j] for j in scope)):
            x=dict(zip(scope,v))
            if all(tuple(x[j] for j in s) in opts for s,opts in tables):
                possible.add(v[:3])
        m,h=predicates[frozenset(possible)]
        rows.append((tuple(index[j] for j in args),m,h))
    assert not pivots
    return len(free),rows


def source_weights():
    """Large controls before drawing. No compilation trace enters the reader."""
    from mod3_planar_pair_quotient import from_graph,exact
    for side in (4,6):
        C=from_graph(nx.circular_ladder_graph(side))
        for kind,(n,rows) in (("pure",pure(C)),("mixed",mixed(C,2))):
            p=compile_rows(n,rows)
            N=len(p)
            print("source generated",side,kind,N,flush=True)
            _,dom,f=read(N,((p[(j+76)%N],p[(j+77)%N]) for j in range(N-1,-1,-1)))
            k,got=project_local(dom,f)
            assert k==n and len(got)==len(rows)
            def profile(tests):
                co=coefficients(equations(k,tests))
                return Counter((len(s),abs(v)) for s,v in co.items())
            assert profile(rows)==profile(got)
            sat=oracle(got)
            assert sat==bool(exact(C))
            print("projected",k,len(got),sat,flush=True)


def paired_relations():
    """Complementary cubic signs on the same support leave two words."""
    table=[]
    for mask,charge in product(range(8),range(2)):
        scope=(0,1,2)
        p=coefficients(equations(3,[(scope,mask,charge)]))
        center=tuple((mask>>(2-i)&1)^charge for i in scope)
        assert abs(p[scope])==3
        table.append((center,p[scope],allowed(mask,charge)))
    count=0
    for (a,c,U),(b,d,V) in combinations(table,2):
        if c+d:
            continue
        assert U&V=={tuple(1-t for t in s) for s in (a,b)}
        assert sum(u!=v for u,v in zip(a,b)) in (1,3)
        count+=1
    assert count==64
    for mask in range(8):
        p=coefficients(equations(3,[((0,1,2),mask,2)]))
        assert not p.get((0,1,2))
    print("opposite pairs",count)


def field_guard():
    """Only consistent residual systems can be decided by their pivot penalties."""
    from window_decide import decide as frontier
    for pure_case in (False,True):
        rows=micro(True,pure_case)
        triples=compile_triples(4,rows)
        # Disagree on the two copies of the first window's second equation.
        names,h=triples[2]
        triples[2]=(names,(h+1)%3)
        p=build(triples,nonlinear=False,restrict=range(1,5+len(rows)))
        _,dom,f=read(len(p),((p[i-1],v) for i,v in enumerate(p)))
        free,eq,field,_,_=systematic(dom,f)
        assert not field and len(free)==4 and len(eq)==len(rows)
        assert all(len(r)==3 for _,r,_ in eq)
        zeros=0
        for word in product((0,1),repeat=len(free)):
            x=dict(zip(free,word))
            zeros+=all((b-sum(c*x[j] for j,c in r.items()))%3!=2
                       for _,r,b in eq)
        assert zeros==1 and packet_oracle(dom,f)==(0,0)
        for solve in (decide,frontier):
            ans,stats=solve(dom,f)
            assert ans==["INFEASIBLE"] and not stats["field"]
        print("inconsistent duplicate",pure_case,len(p),"spurious zeros",zeros)


def local():
    field_guard()
    distinct_check()
    paired_relations()
    for x,y,z in product(range(2),repeat=3):
        a,b,c=[(-1)**v for v in (x,y,z)]
        def bad(m,h=2):
            return int((x,y,z) not in allowed(m,h))
        assert 4*bad(0)==1+a*b+b*c+c*a
        assert 4*(bad(0,0)+bad(1,0)+bad(0))==4+a+b+a*c+b*c
        assert 2*(bad(2)+bad(3)+2*bad(0))==2+a*c+b*c
        assert 4*(bad(0,0)+bad(1,0))==3+a+b-a*b
        for sign in (-1,1):
            assert sign*a*b+4*bad(4 if sign==1 else 0)==1-sign*a*c+b*c
        assert all(w in allowed(0,2) for w in
                   [(x,y,z),(x,y,1),(y,z,1),(z,x,1)])==(x+y+z==1)
    for yes in (True,False):
        rows=micro(yes)
        algebra_audit(4,rows)
        small=[sum(tuple(x[j] for j in s) not in allowed(m,b) for s,m,b in rows)
               for x in product(range(2),repeat=4)]
        assert min(small)==int(not yes) and small.count(0)==int(yes)
        check_micro(yes,False)
        check_micro(yes,False,True)


def sectors(C):
    """Contracted drawing, independent minimum cover over available socket faces."""
    q=len(C)
    H=nx.Graph()
    sockets=[]
    for j,row in enumerate(C):
        u=q+7*j
        S=[u+t+1 for t in range(3)]
        for i,v in enumerate(row):
            h=u+i+4
            H.add_edges_from([(v,S[i]),(S[i],u),(h,S[i]),(h,S[(i+1)%3])])
            sockets.append(h)
    total=0
    for comp in nx.connected_components(H):
        ok,E=nx.check_planarity(H.subgraph(comp))
        assert ok
        index={h:set() for h in sockets if h in comp}
        seen=set()
        count=0
        for a,b in E.edges:
            if (a,b) not in seen:
                face=set(E.traverse_face(a,b,seen))
                for h in face&index.keys():
                    index[h].add(count)
                count+=1
        assert all(len(s)==2 for s in index.values())
        # Each socket may lie on either side. Disjoint star components
        # of this graph require exactly one center (either end on a lone edge).
        D=nx.Graph(tuple(p) for p in index.values())
        assert len(D)==count and D.number_of_edges()==len(index)
        assert all(min(D.degree(u),D.degree(v))==1 for u,v in D.edges)
        total+=nx.number_connected_components(D)
    c=nx.number_connected_components(H)
    assert total-(c-1)==q+c+1


def check(C,L,verbose=True):
    from mod3_planar_pair_quotient import exact
    from planar_energy import component
    n,rows,f=audit(C,L)
    sectors(C)
    target=exact(C)
    pure_check(C,target)
    # A decision comparison without a gadget map or an optimization solver.
    assert oracle(rows)==bool(target)
    G,_=energy_graph(range(n),equations(n,rows))
    G.remove_node(-1)
    _,cost,_=component(G)
    assert cost==4*(4*len(C))   # solver uses the 8U normalization
    if verbose:
        print("source, length, bits, rows, faces drawn, face optimum, "
              "unmarked cost, source solutions",
              len(C),L,n,len(rows),f,len(C)+1+nx.number_connected_components(incidence(C)),
              cost//4,target,flush=True)
    return bool(target)


def cases(exhaust):
    from mod3_planar_pair_quotient import from_graph
    a=from_graph(nx.circular_ladder_graph(4))
    b=from_graph(nx.circular_ladder_graph(6))
    c=((5,7,8),(1,3,9),(1,3,10),(0,2,6),(0,5,6),(3,4,8),
       (2,5,6),(0,2,4),(4,7,11),(1,9,10),(7,8,11),(9,10,11))

    def stack(*systems):
        out=[]
        for C in systems:
            t=len(out)
            out.extend(tuple(v+t for v in row) for row in C)
        return tuple(out)

    for C,L in ((a,2),(b,2),(a,8),(b,8),(c,2),(stack(b,b),2),(stack(b,a,b),2)):
        check(C,L)
    if exhaust:
        stats=Counter()
        for ts in combinations(tuple(combinations(range(6),3)),6):
            if Counter(v for t in ts for v in t)!=dict.fromkeys(range(6),3):
                continue
            C=tuple(tuple(i for i,t in enumerate(ts) if v in t) for v in range(6))
            g=nx.Graph((i,6+j) for j,t in enumerate(C) for i in t)
            if nx.check_planarity(g)[0]:
                stats[check(C,2,False)]+=1
        assert sum(stats.values())==60
        print("six-by-six",dict(stats))


if __name__=="__main__":
    import argparse
    if not __debug__:
        raise RuntimeError("enable assertions")
    p=argparse.ArgumentParser()
    p.add_argument("--physical",choices=("yes","no","both"))
    p.add_argument("--source-weights",action="store_true")
    p.add_argument("--all-six",action="store_true")
    p.add_argument("--pure",action="store_true")
    args=p.parse_args()
    if args.source_weights:
        source_weights()
    elif args.physical:
        for y,flag in ((True,"yes"),(False,"no")):
            if args.physical in ("both",flag):
                check_micro(y,True,args.pure)
    else:
        local()
        cases(args.all_six)
