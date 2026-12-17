"""Recover the K3,2 quotient and test planar separator branching on small cores."""
from itertools import combinations, product
from collections import Counter
import networkx as nx
from mod3_pair_component_hardness import make_core
from mod3_pin_deficit import components
from mod3_pin_matching import residual

def recover(rows):
    tag,d=residual(rows,())
    assert tag=="RESIDUAL" and not d[0]
    clauses=[]
    for kind, (L,R,tri,pairs) in components(rows,*d):
        assert kind=="component"
        g=nx.Graph(pairs.values())
        for block in sorted(nx.connected_components(g),key=min):
            left=block&set(L)
            right=block&set(R)
            assert len(left)==3 and len(right)==2
            assert all(len(list(g.edges(x)))==2 for x in left)
            ts=tuple(sorted(t for t,ix in tri.items() for x in ix if x in left))
            assert len(ts)==len(set(ts))==3
            clauses.append(ts)
    return tuple(sorted(clauses))

def incidence(clauses):
    g=nx.Graph(((0,i),(1,v)) for i,row in enumerate(clauses) for v in row)
    nx.set_node_attributes(g,{u:u[0] for u in g},'side')
    return g

def primal(clauses):
    g=nx.Graph()
    g.add_nodes_from(v for row in clauses for v in row)
    g.add_edges_from(e for row in clauses for e in combinations(row,2))
    return g

def count_separator(clauses):
    # Small-input checker: minimum balanced separator by exhaustive search.
    # The asymptotic argument instead uses the polynomial Lipton–Tarjan finder.
    def run(C):
        if not C:return 1
        g=primal([r for r,_ in C])
        comps=list(nx.connected_components(g))
        if len(comps)>1:
            z=1
            for b in comps:z*=run([(r,d) for r,d in C if r[0] in b])
            return z
        n=len(g)
        for k in range(1,n+1):
            cut=next((set(s) for s in combinations(sorted(g),k)
                      if all(3*len(b)<=2*n for b in nx.connected_components(
                          g.subgraph(set(g)-set(s))))),None)
            if cut is not None:break
        total=0
        for bits in product((0,1),repeat=len(cut)):
            z=dict(zip(sorted(cut),bits)); reduced=[]
            for row,need in C:
                newrow=tuple(v for v in row if v not in cut)
                left=need-sum(z[v] for v in row if v in cut)
                if not 0<=left<=len(newrow):break
                if newrow:reduced.append((newrow,left))
            else:total+=run(reduced)
        return total
    return run([(r,1) for r in clauses])

def exact(clauses):
    vs=sorted({v for r in clauses for v in r}); p={v:i for i,v in enumerate(vs)}
    masks=[sum(1<<p[v] for v in r) for r in clauses]
    return sum(all((m&a).bit_count()==1 for a in masks) for m in range(1<<len(vs)))

def from_graph(g):
    colors=nx.bipartite.color(g)
    L=sorted(v for v,c in colors.items() if not c)
    R=sorted(v for v,c in colors.items() if c)
    ix={v:i for i,v in enumerate(L)}
    return tuple(tuple(sorted(ix[w] for w in g[v])) for v in R)

def triples_of(C):
    vv=sorted({v for r in C for v in r})
    return tuple(tuple(i for i,row in enumerate(C) if v in row) for v in vv)

def joined_cubes():
    g=nx.disjoint_union_all([nx.cubical_graph() for _ in range(3)])
    # In each embedding join the first face edge to the next cube.
    for l,r in [(0,8),(10,16)]:
        g.remove_edge(l,l+1);g.remove_edge(r,r+1)
        g.add_edges_from(((l,r+1),(l+1,r)))
    return g

def check(C,physical_run=False):
    G=incidence(C)
    assert nx.check_planarity(G)[0] and nx.check_planarity(primal(C))[0]
    if nx.is_connected(G) and any((0,i) not in set(nx.articulation_points(G)) for i in range(len(C))):
        expanded=nx.Graph()
        for i,row in enumerate(C):
            for j,v in enumerate(row):
                expanded.add_edge(('t',v),('l',i,j))
                for k in (0,1):expanded.add_edge(('l',i,j),('r',i,k))
        assert not nx.check_planarity(expanded)[0]
    rows=make_core(len(C),triples_of(C)); rec=recover(rows)
    assert nx.is_isomorphic(incidence(rec),G,node_match=lambda a,b:a['side']==b['side'])
    ans=exact(C)
    assert count_separator(rec)==ans
    if physical_run:
        from mod3_pin_matching_checks import physical
        from mod3_restricted_weights import decode_restricted
        _,(n,w)=physical(rows,())
        recovered,pins=decode_restricted(n,reversed(list(w)))
        assert not pins and count_separator(recover(recovered))==ans
        print("physical",n,"quotient assignments",ans,flush=True)
    return ans

def main():
    stats=Counter(); pos=None
    for ts in combinations(tuple(combinations(range(6),3)),6):
        if Counter(v for t in ts for v in t)!=dict.fromkeys(range(6),3):continue
        C=tuple(tuple(i for i,t in enumerate(ts) if v in t) for v in range(6))
        if nx.check_planarity(incidence(C))[0]:
            ans=check(C);stats[bool(ans)]+=1
            if ans and pos is None:pos=C
    assert pos is not None
    print("planar six-by-six",dict(sorted(stats.items())),flush=True)
    for k in (4,6,8,10,12):
        G=nx.circular_ladder_graph(k)
        assert nx.is_connected(G)
        C=from_graph(G); assert check(C)==exact(C)
    G=joined_cubes()
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    C=from_graph(G); assert len(C)==12
    ans=check(C)
    print("joined cube",len(C),ans,flush=True)
    check(pos,True)
    # Connected and n divisible by three: not the global cubic count obstruction.
    C0=((5,7,8),(1,3,9),(1,3,10),(0,2,6),(0,5,6),(3,4,8),
        (2,5,6),(0,2,4),(4,7,11),(1,9,10),(7,8,11),(9,10,11))
    assert nx.is_connected(incidence(C0))
    assert check(C0,True)==0

if __name__=="__main__":
    main()
