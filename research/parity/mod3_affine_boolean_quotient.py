"""F3 affine coordinates and a small Boolean backdoor for exact-one quotients."""
from collections import Counter
from itertools import combinations, product
from random import Random
import networkx as nx
from mod3_planar_pair_quotient import exact, incidence, recover, triples_of
from mod3_pair_component_hardness import make_core

def affine(rows):
    names=sorted({v for r in rows for v in r})
    col={v:i for i,v in enumerate(names)}
    n=len(names)
    a=[[int(v in r) for v in names]+[1] for r in rows]
    p=[]
    for j in range(n):
        k=len(p)
        src=next((i for i in range(k,len(a)) if a[i][j]),None)
        if src is None:continue
        a[k],a[src]=a[src],a[k]
        a[k]=[v*a[k][j]%3 for v in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]:
                a[i]=[(x-a[i][j]*y)%3 for x,y in zip(a[i],a[k])]
        p.append(j)
    if any(row[-1] for row in a[len(p):]):return names,None,None
    free=sorted(set(range(n))-set(p))
    forms={j:(0,{j:1}) for j in free}
    for i,j in enumerate(p):
        forms[j]=(a[i][-1],{v:(-a[i][v])%3 for v in free if a[i][v]})
    return names,free,forms

def restrict(f,fix):
    a,d=f
    return (a+sum(b*fix[j] for j,b in d.items() if j in fix))%3,{j:b for j,b in d.items() if j not in fix}

def backdoor(forms):
    pending=[set(d) for _,d in forms.values() if len(d)>2]
    selected=[]
    while pending:
        cnt=Counter(j for row in pending for j in row)
        j=min(cnt,key=lambda i:(-cnt[i],i))
        selected.append(j)
        pending=[r-{j} for r in pending if len(r-{j})>2]
    return selected

def by_implication_graph(free,forms):
    g=nx.DiGraph()
    g.add_nodes_from((j,x) for j in free for x in (0,1))
    for a,d in forms:
        assert len(d)<=2
        js=list(d)
        for bits in product((0,1),repeat=len(js)):
            if (a+sum(d[j]*x for j,x in zip(js,bits)))%3!=2:continue
            bad=[(j,x) for j,x in zip(js,bits)]
            if not bad:return None
            if len(bad)==1:bad*=2
            (i,x),(j,y)=bad
            g.add_edge((i,x),(j,1-y));g.add_edge((j,y),(i,1-x))
    c=nx.condensation(g); mq=c.graph['mapping']
    if any(mq[j,0]==mq[j,1] for j in free):return None
    t={a:i for i,a in enumerate(nx.topological_sort(c))}
    return {j:int(t[mq[j,1]]>t[mq[j,0]]) for j in free}

def solve(rows,cap=0):
    names,free,F=affine(rows)
    if free is None:return "UNSAT-LINEAR",None,0,0
    S=backdoor(F)
    if len(S)>cap:return "UNKNOWN",None,len(free),len(S)
    rest=[j for j in free if j not in S]
    for v in product((0,1),repeat=len(S)):
        fix=dict(zip(S,v))
        p=by_implication_graph(rest,[restrict(f,fix) for f in F.values()])
        if p is None:continue
        z=p|fix
        x={names[j]:(a+sum(b*z[i] for i,b in d.items()))%3 for j,(a,d) in F.items()}
        assert set(x.values())<={0,1} and all(sum(x[v] for v in r)==1 for r in rows)
        return "SAT",x,len(free),len(S)
    return "UNSAT-BOOLEAN",None,len(free),len(S)

def ring(k):
    # b columns first, c columns next; a columns last.
    return tuple(tuple(sorted((i,2*k+i,c))) for i in range(k)
                 for c in (k+i,k+i,k+(i+1)%k))

def physical_check(C):
    from mod3_pin_matching_checks import physical
    from mod3_restricted_weights import decode_restricted
    raw=make_core(len(C),triples_of(C))
    _,(n,w)=physical(raw,())
    rows,pins=decode_restricted(n,reversed(list(w)))
    assert not pins
    r=recover(rows)
    # recover() preserves original global triple labels.
    assert Counter(map(frozenset,r))==Counter(map(frozenset,C))
    got=solve(r,0)
    assert got[0]==solve(C,0)[0]!="UNKNOWN"
    print("physical",n,got[0],got[2:],flush=True)

def main():
    stats=Counter(); neg=None
    for ts in combinations(tuple(combinations(range(6),3)),6):
        if Counter(v for t in ts for v in t)!=dict.fromkeys(range(6),3):continue
        C=tuple(tuple(i for i,t in enumerate(ts) if v in t) for v in range(6))
        s,_,d,h=solve(C)
        stats[s]+=1
        if s=="UNSAT-BOOLEAN" and neg is None:neg=C
        ss,_,_,_=solve(C,6)
        assert ss!="UNKNOWN" and (ss=="SAT")==bool(exact(C))
    print("unbranched",dict(sorted(stats.items())),flush=True)
    r=Random(170121)
    counts=Counter()
    for n in (6,9,12):
        accepted=0
        while accepted<120:
            a=list(range(n));b=a[:];r.shuffle(a);r.shuffle(b)
            if any(len({i,a[i],b[i]})!=3 for i in range(n)):continue
            C=tuple(tuple(sorted((i,a[i],b[i]))) for i in range(n))
            accepted+=1
            base,_,d,h=solve(C)
            done,_,_,_=solve(C,n)
            assert done!="UNKNOWN" and (done=="SAT")==bool(exact(C))
            counts[(base,h)]+=1
    print("sampled",sorted(counts.items()),flush=True)
    for k in (1,2,4,8,32,64):
        C=ring(k); assert nx.is_connected(incidence(C))
        status,_,d,h=solve(C)
        assert (status,d,h)==("SAT",k+1,0)
        if k<=4:assert exact(C)==2**k+1
        if k>=2:
            y={i:(i+k if i<k else i-k if i<2*k else i) for i in range(3*k)}
            Q=tuple(tuple(sorted(y[v] for v in row)) for row in C)
            assert solve(Q,0)[0]=='UNKNOWN' and solve(Q,1)[2:]==(k+1,1) and solve(Q,1)[0]=='SAT'
    print("ring tested through nullity 65",flush=True)
    physical_check(ring(2))
    if neg is not None:physical_check(neg)

if __name__=="__main__":
    main()
