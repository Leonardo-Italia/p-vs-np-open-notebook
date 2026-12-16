"""Decide cubic exact-one cores with bounded local selected-triple deficit."""
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
from mod3_pin_decide import verify
from mod3_pin_matching import residual

def components(rows, facts, clauses):
    # The caller checks global cubicity. Every free variable retains 3 original occurrences.
    count = Counter(tuple(sorted(v for v in r if v not in facts))
                    for r in rows if not any(facts.get(v)==1 for v in r))
    inc=defaultdict(list)
    for i,r in enumerate(clauses):
        for v in r: inc[v].append(i)
    for ids in inc.values():
        assert sum(count[clauses[i]] for i in ids)==3
    g=nx.empty_graph(len(clauses))
    for ids in inc.values():
        g.add_edges_from((ids[0],x) for x in ids[1:])
    for cc in sorted(nx.connected_components(g), key=min):
        groups={m:tuple(i for i in sorted(cc) if count[clauses[i]]==m) for m in (1,2,3)}
        variables=sorted({v for i in cc for v in clauses[i]})
        if groups[3]:
            assert len(cc)==1
            yield ("single",variables[0])
            continue
        L,R=groups[1],groups[2]
        tri={v:tuple(inc[v]) for v in variables if len(inc[v])==3}
        pairs={v:tuple(inc[v]) for v in variables if len(inc[v])==2}
        assert len(tri)+len(pairs)==len(variables)
        assert all(set(ix)<=set(L) for ix in tri.values())
        assert all(len(set(ix)&set(L))==len(set(ix)&set(R))==1 for ix in pairs.values())
        yield ("component",(L,R,tri,pairs))

def cases(L,R,tri,pairs,q):
    for ts in combinations(tri,q):
        remove={i for t in ts for i in tri[t]}
        if len(remove)!=3*q: continue
        left=tuple(i for i in L if i not in remove)
        edges={}
        leftset=set(left)
        for v,(i,j) in pairs.items():
            if j in leftset: i,j=j,i
            if i in leftset: edges[i,j]=v
        assert len(left)==len(R)
        yield ts,left,edges

def match(left,right,edges):
    g=nx.Graph()
    g.add_nodes_from(left+right)
    g.add_edges_from(edges)
    m=nx.bipartite.hopcroft_karp_matching(g,top_nodes=left)
    if all(u in m for u in left):
        return True,tuple(edges[u,m[u]] for u in left)
    U=set(left)-set(m)
    todo=list(U)
    while todo:
        u=todo.pop()
        for v in g[u]:
            # Reach a right vertex, then follow its matched edge to the left.
            if v in m and m[v] not in U:
                U.add(m[v]); todo.append(m[v])
    hall=tuple(sorted(U))
    assert hall_proves(left,edges,hall)
    return False,hall

def hall_proves(left,edges,hall):
    if not isinstance(hall,(tuple,list)) or len(set(hall))!=len(hall) or not set(hall)<=set(left):
        return False
    marked=set(hall)
    return len({v for u,v in edges if u in marked})<len(hall)

def cubic(rows):
    n=len(rows)
    return bool(n and all(len(r)==len(set(r))==3 for r in rows)
                and Counter(v for r in rows for v in r)=={v:3 for v in range(n)})

def pair_neighbors(R,pairs):
    neighbors={r:set() for r in R}
    for l,r in pairs.values():
        if l in neighbors:l,r=r,l
        neighbors[r].add(l)
    return neighbors

def pair_barrier(L,R,pairs):
    """Return a right Hall deficiency, or a tight set of mandatory left rows."""
    N=pair_neighbors(R,pairs)
    g=nx.Graph()
    g.add_nodes_from(L+R)
    g.add_edges_from((r,l) for r in R for l in N[r])
    m=nx.bipartite.hopcroft_karp_matching(g,top_nodes=L)
    uncovered=[r for r in R if r not in m]
    roots=uncovered or [l for l in L if l not in m]
    seen=set(roots)
    todo=roots[:]
    while todo:
        u=todo.pop()
        for v in g[u]:
            if v in m and m[v] not in seen:
                seen.add(m[v])
                todo.append(m[v])
    if uncovered:
        assert len(set().union(*(N[r] for r in seen)))<len(seen)
        return "right-hall",tuple(sorted(seen))
    S=tuple(sorted(r for r in R if m[r] not in seen))
    assert set().union(*(N[r] for r in S))==set(L)-seen
    return "tight",S

def filter_triples(R,tri,pairs,S,deficient=False):
    if (not isinstance(S,(tuple,list)) or not all(type(r) is int for r in S)
            or len(set(S))!=len(S) or not set(S)<=set(R)):
        return None
    N=pair_neighbors(R,pairs)
    U=set().union(*(N[r] for r in S))
    if deficient:
        return len(U)<len(S)
    if len(U)!=len(S):
        return None
    return {t:ids for t,ids in tri.items() if not U.intersection(ids)}

def solve(rows,pins,cap=1,*,prune=True):
    if not cubic(rows):return "UNKNOWN",None
    tag,data=residual(rows,pins)
    if tag=="UNSAT":return "UNSAT",("propagation",data)
    facts,clauses=data
    yes=set(); unknown=False
    for index,(kind,x) in enumerate(components(rows,facts,clauses)):
        if kind=="single":
            yes.add(x);continue
        L,R,tri,pairs=x
        delta=len(L)-len(R)
        q=delta//3
        if delta%3 or q<0 or q>len(tri):
            return "UNSAT",("count",index)
        if q>cap:
            unknown=True;continue
        mode,S=pair_barrier(L,R,pairs) if prune else ("tight",())
        if mode=="right-hall":
            return "UNSAT",("right-hall",index,S)
        remaining=filter_triples(R,tri,pairs,S)
        fail=[]
        for ts,left,edges in cases(L,R,remaining,pairs,q):
            ok,z=match(left,R,edges)
            if ok:
                yes.update(ts);yes.update(z);break
            fail.append(z)
        else:
            if len(remaining)<len(tri):
                return "UNSAT",("hall-pruned",index,S,tuple(fail))
            return "UNSAT",("hall",index,tuple(fail))
    if unknown:return "UNKNOWN",None
    z=tuple(facts.get(v,int(v in yes)) for v in range(len(rows)))
    assert verify(rows,pins,"SAT",z)
    return "SAT",z

def replay(rows,pins,status,proof,cap=1):
    if not cubic(rows):return False
    if status=="SAT":return verify(rows,pins,"SAT",proof)
    if status!="UNSAT" or not isinstance(proof,(tuple,list)) or len(proof)<2:return False
    if proof[0]=="propagation":return len(proof)==2 and verify(rows,pins,"UNSAT",proof[1])
    tag,data=residual(rows,pins)
    if tag!="RESIDUAL":return False
    for i,(kind,x) in enumerate(components(rows,*data)):
        if i!=proof[1] or kind!="component":continue
        L,R,tri,pairs=x
        delta=len(L)-len(R);q=delta//3
        impossible=bool(delta%3 or q<0 or q>len(tri))
        if proof[0]=="count":return len(proof)==2 and impossible
        if proof[0]=="right-hall" and len(proof)==3:
            return filter_triples(R,tri,pairs,proof[2],deficient=True) is True
        if impossible or q>cap:return False
        remaining=tri
        if proof[0]=="hall" and len(proof)==3:
            witnesses=proof[2]
        elif proof[0]=="hall-pruned" and len(proof)==4:
            remaining=filter_triples(R,tri,pairs,proof[2])
            if remaining is None:return False
            witnesses=proof[3]
        else:return False
        if isinstance(witnesses,(tuple,list)):
            certs=iter(witnesses); missing=object()
            for _,left,edges in cases(L,R,remaining,pairs,q):
                h=next(certs,missing)
                if h is missing or not hall_proves(left,edges,h):return False
            return next(certs,missing) is missing
        return False
    return False

def solve_weights(n,weights,cap=1):
    from mod3 import Unknown
    from mod3_restricted_weights import decode_restricted
    try: rows,pins=decode_restricted(n,weights)
    except Unknown:return "UNKNOWN",None
    tag,proof=solve(rows,pins,cap)
    if tag!="UNKNOWN":assert replay(rows,pins,tag,proof,cap)
    return tag,proof
