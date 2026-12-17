"""Lossless optional two-port contractions before bounded-deficit solving."""
from itertools import combinations

import networkx as nx


def matching(g, left, right):
    if len(left)!=len(right):
        return None
    h=g.subgraph(left|right)
    m=nx.bipartite.hopcroft_karp_matching(h,top_nodes=sorted(left))
    if len(m)!=len(left)+len(right):
        return None
    return tuple((l,m[l]) for l in sorted(left))


def patch(g, left, right, S, eligible):
    SL,SR=S&left,S&right
    if not SL or len(SL)!=len(SR) or not S.isdisjoint(eligible):
        return None
    outward=sorted((l,r) for l in SL for r in g[l] if r not in S)
    inward=sorted((l,r) for r in SR for l in g[r] if l not in S)
    if len(outward)!=1 or len(inward)!=1:
        return None
    (lb,ro),(lo,rb)=outward+inward
    zero=matching(g,SL,SR)
    two=matching(g,SL-{lb},SR-{rb})
    return (lo,ro), zero, None if two is None else two+tuple(outward+inward)


def shrink(left,right,edges,triples):
    L,R=set(left),set(right)
    g=nx.Graph()
    g.add_nodes_from(sorted(L|R))
    g.add_edges_from(sorted(set(edges)))
    eligible=set().union(*map(set,triples)) if triples else set()
    undo=[]
    while True:
        picked=None
        for e in sorted((l,r) for l in L for r in g[l]):
            h=g.copy()
            h.remove_edge(*e)
            for f in sorted(tuple(sorted(f)) for f in nx.bridges(h)):
                i,j=f
                if i not in L:
                    i,j=j,i
                if (i,j)<=e:
                    continue
                h.remove_edge(i,j)
                candidates=[set(z) for z in nx.connected_components(h)]
                h.add_edge(i,j)
                for S in sorted(candidates,key=lambda x:(len(x),sorted(x))):
                    z=patch(g,L,R,S,eligible)
                    if z is None:
                        continue
                    edge,zero,two=z
                    if zero is None or two is None:
                        continue # leave one-state/infeasible cuts unchanged
                    picked=(S,edge,zero,two)
                    break
                if picked is not None:
                    break
            if picked is not None:
                break
        if picked is None:
            break
        S,edge,zero,two=picked
        intro=not g.has_edge(*edge)
        g.remove_nodes_from(S)
        L-=S;R-=S
        if intro:
            g.add_edge(*edge)
        undo.append((edge if intro else None,zero,two))
    return L,R,g,undo


def lift(reduced,undo):
    chosen=set(reduced)
    for edge,zero,two in reversed(undo):
        if edge in chosen:
            chosen.remove(edge);chosen.update(two)
        else:
            chosen.update(zero)
    return chosen


def decide(left,right,pairs,triples,cap=3,*,reduce=True):
    """pairs and triples map variable identifiers to their endpoint tuples."""
    L,R=set(left),set(right)
    by_edge={}
    for v,(l,r) in sorted(pairs.items()):
        if l not in L:
            l,r=r,l
        by_edge.setdefault((l,r),v)
    q,residue=divmod(len(L)-len(R),3)
    if residue or q<0 or q>len(triples):
        return "UNSAT",None,(len(L)+len(R),0)
    if q>cap:
        return "UNKNOWN",None,(len(L)+len(R),0)
    if reduce:
        L,R,g,undo=shrink(L,R,by_edge,list(triples.values()))
    else:
        g=nx.Graph()
        g.add_nodes_from(sorted(L|R))
        g.add_edges_from(by_edge)
        undo=[]
    stats=(len(L)+len(R),len(undo))
    for ids in combinations(sorted(triples),q):
        holes=set().union(*(set(triples[v]) for v in ids))
        if len(holes)!=3*q:
            continue
        m=matching(g,L-holes,R)
        if m is None:
            continue
        original=lift(m,undo)
        return "SAT",set(ids)|{by_edge[e] for e in original},stats
    return "UNSAT",None,stats
