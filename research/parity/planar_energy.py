"""Exact decision from packets when the sum of violation indicators is planar quadratic."""
from collections import Counter
from itertools import combinations,product
import networkx as nx

from residue import Outside,lift,need,verify
from residue_weights import read,parse
from window_decide import systematic


def value(row,h,x):
    return (h-sum(a*x[j] for j,a in row.items()))%3


def coefficients(eq):
    """Walsh coefficients for eight times the number of violated pivot tests."""
    poly=Counter()
    for p,row,h in eq:
        ids=tuple(sorted(row))
        need(len(ids)<=3,"large pivot support")
        for bits in product((0,1),repeat=len(ids)):
            x=dict(zip(ids,bits))
            if value(row,h,x)!=2:
                continue
            for d in range(len(ids)+1):
                for s in combinations(ids,d):
                    poly[s]+=(8>>len(ids))*(-1)**sum(x[j] for j in s)
    return {s:w for s,w in poly.items() if w}


def energy_graph(free,eq):
    co=coefficients(eq)
    G=nx.Graph()
    G.add_nodes_from([*free,-1])  # node -1 fixes the common reference phase
    offset=co.pop((),0)
    for s,w in co.items():
        need(len(s)<=2,"surviving cubic term")
        i,j=s if len(s)==2 else (-1,s[0])
        G.add_edge(i,j,weight=abs(w),want=int(w>0))
        offset-=abs(w)
    return G,offset


def edge(i,j):
    return min(i,j),max(i,j)


def component(G):
    """Shortest paths between odd faces, then a general-graph perfect matching."""
    ok,E=nx.check_planarity(G)
    need(ok,"nonplanar interactions")
    E.check_structure()
    face={}
    nf=0
    for i,j in E.edges:
        if (i,j) in face:
            continue
        walk=E.traverse_face(i,j)
        for t,v in enumerate(walk):
            face[walk[t-1],v]=nf
        nf+=1
    dual=nx.Graph()
    dual.add_nodes_from(range(nf))
    odd=set()
    for i,j,data in G.edges(data=True):
        a,b=face[i,j],face[j,i]
        if a==b:
            continue
        if data["want"]:
            odd.symmetric_difference_update((a,b))
        w=data["weight"]
        if not dual.has_edge(a,b) or dual[a][b]["weight"]>w:
            dual.add_edge(a,b,weight=w,primal=edge(i,j))
    K=nx.Graph()
    K.add_nodes_from(odd)
    for a in sorted(odd):
        dist=nx.single_source_dijkstra_path_length(dual,a)
        for b in odd:
            if b>a:
                K.add_edge(a,b,weight=dist[b])
    pairs=nx.min_weight_matching(K,weight="weight")
    need(2*len(pairs)==len(odd))
    cost=0
    changed=set()
    for a,b in pairs:
        cost+=K[a][b]["weight"]
        path=nx.shortest_path(dual,a,b,weight="weight")
        for i,j in zip(path,path[1:]):
            changed.symmetric_difference_update([dual[i][j]["primal"]])
    root=-1 if -1 in G else min(G)
    x={root:0}
    for i,j in nx.bfs_edges(G,root):
        x[j]=x[i]^G[i][j]["want"]^int(edge(i,j) in changed)
    need(all((x[i]^x[j]^d["want"])==int(edge(i,j) in changed)
             for i,j,d in G.edges(data=True)))
    need(cost==sum(G[i][j]["weight"] for i,j in changed))
    return x,cost,len(odd)


def minimize(free,eq):
    G,offset=energy_graph(free,eq)
    x={}
    cost=odd=0
    for nodes in nx.connected_components(G):
        if len(nodes)==1:
            x[next(iter(nodes))]=0
            continue
        bits,c,t=component(G.subgraph(nodes))
        x.update(bits)
        cost+=c
        odd+=t
    x.pop(-1)
    violations=sum(value(row,h,x)==2 for _,row,h in eq)
    need(8*violations==offset+2*cost)
    return x,dict(k=len(free),tests=len(eq),edges=G.number_of_edges(),
                  odd_faces=odd,offset=offset,cost=cost,minimum=violations)


def decide(dom,factors):
    if any(not rows for _,rows in factors):
        return ["EMPTY"],{}
    free,eq,field,words,data=systematic(dom,factors)
    if not field:
        return ["INFEASIBLE"],dict(field=False)
    x,stats=minimize(free,eq)
    if stats["minimum"]:
        return ["INFEASIBLE"],stats
    for j,row,h in eq:
        x[j]=value(row,h,x)
    out=[None]*len(dom)
    for j,t in x.items():
        out[j]=words[j][t]
    rhs,cols,J,log=data
    ans=list(lift(rhs,cols,J,out,log))
    need(verify(dom,factors,ans))
    return ans,stats


def run(n,weights):
    try:
        _,dom,f=read(n,weights)
        return decide(dom,f)
    except (Outside,ValueError,TypeError,OverflowError):
        return ["UNKNOWN"],{}


if __name__=="__main__":
    import argparse
    import json
    ap=argparse.ArgumentParser()
    ap.add_argument("input")
    args=ap.parse_args()
    with open(args.input,encoding="ascii") as f:
        n=int(next(f))
        ans,info=run(n,parse(f))
    print(json.dumps(dict(answer=ans,stats=info)))
    raise SystemExit(int(ans[0]=="UNKNOWN"))
