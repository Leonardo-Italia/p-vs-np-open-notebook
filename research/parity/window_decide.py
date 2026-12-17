"""A binary frontier after the exact packet projections of Notes 19 and 20."""
from collections import Counter
from itertools import combinations

from residue import (Outside, contributions, laws, lift, need, project,
                     reduce_vec, span, verify)
from residue_weights import parse, read


def systematic(dom,factors):
    """Use one of the two actual quotient choices as a column per packet."""
    rhs,cols=contributions(dom,laws(dom,factors))
    J,_,H,log=project(dom,cols,rhs)
    target=reduce_vec(rhs,H)
    zero=(0,)*len(rhs)
    vectors={}
    words={}
    for j in J:
        table={reduce_vec(x,H):t for t,x in cols[j].items()}
        need(len(table)==2 and zero in table,"expected two residual contributions")
        first=table.pop(zero)
        (vectors[j],last),=table.items()
        words[j]=(first,last)
    uses=Counter(j for scope,_ in factors for j in scope)
    basis=[]
    free=[]
    P={}
    for j in sorted(J,key=lambda j:(uses[j],j)):
        if any(reduce_vec(vectors[j],P)):
            basis.append(j)
            P=span(vectors[u] for u in basis)
        else:
            free.append(j)
    # Append -I. Reducing (v,0) leaves its coordinates after the leading block.
    r=len(basis)
    rows=span(vectors[j]+tuple(2*int(i==t) for t in range(r))
              for i,j in enumerate(basis))

    def coordinates(v):
        y=reduce_vec(v+(0,)*r,rows)
        return y[:len(v)],y[len(v):]

    residual,b=coordinates(target)
    A={j:coordinates(vectors[j])[1] for j in free}
    eq=[(p,{j:A[j][i] for j in free if A[j][i]},b[i])
        for i,p in enumerate(basis)]
    return free,eq,not any(residual),words,(rhs,cols,J,log)


def recover(free,eq):
    """Walk components of degree <=2 in the repeated co-occurrence graph."""
    pairs=Counter(pair for _,row,_ in eq for pair in combinations(sorted(row),2))
    adj={j:set() for j in free}
    for (i,j),c in pairs.items():
        if c>=2:
            adj[i].add(j)
            adj[j].add(i)
    if any(len(v)>2 for v in adj.values()):
        return sorted(free)
    left=set(free)
    order=[]
    while left:
        j=min(left,key=lambda i:(len(adj[i]),i))
        while True:
            order.append(j)
            left.remove(j)
            nxt=adj[j]&left
            if not nxt:
                break
            j=min(nxt)
    return order


def schedule(order,eq):
    pos={j:i for i,j in enumerate(order,1)}
    ends=[[] for _ in range(len(order)+1)]
    last=dict(pos)
    for p,row,h in eq:
        t=max((pos[j] for j in row),default=0)
        ends[t].append((p,row,h))
        for j in row:
            last[j]=max(last[j],t)
    live=[[j for j in order if pos[j]<=i<last[j]] for i in range(len(order)+1)]
    return live,ends


def decide(dom,factors,budget=None):
    if any(not rows for _,rows in factors):
        return ["EMPTY"],{}
    free,eq,field,words,data=systematic(dom,factors)
    order=recover(free,eq)
    live,ends=schedule(order,eq)
    w=max(map(len,live))
    stats=dict(k=len(order),width=w,field=field,order=order,
               pivots=[p for p,_,_ in eq])
    if not field:
        return ["INFEASIBLE"],stats
    if budget is None:
        budget=1+sum(map(len,dom))
    if 2**w>budget:
        return ["UNKNOWN"],stats

    def evaluate(row,h,t):
        return (h-sum(c*t[j] for j,c in row.items()))%3

    layers=[{():None} if all(h!=2 for p,row,h in ends[0]) else {}]
    for i,j in enumerate(order,1):
        layer={}
        for key in layers[-1]:
            t=dict(zip(live[i-1],key))
            for value in (0,1):
                t[j]=value
                if all(evaluate(row,h,t)!=2 for p,row,h in ends[i]):
                    layer[tuple(t[v] for v in live[i])]=key,value
        layers.append(layer)
        if not layer:
            break
    stats["states"]=list(map(len,layers))
    if not layers[-1]:
        return ["INFEASIBLE"],stats
    t={}
    key=()
    for i in reversed(range(1,len(order)+1)):
        key,t[order[i-1]]=layers[i][key]
    for p,row,h in eq:
        t[p]=evaluate(row,h,t)
    out=[None]*len(dom)
    for j,value in t.items():
        out[j]=words[j][value]
    rhs,cols,J,log=data
    answer=list(lift(rhs,cols,J,out,log))
    need(verify(dom,factors,answer),"invalid packet assignment")
    return answer,stats


def run(n,weights):
    try:
        _,dom,factors=read(n,weights)
        return decide(dom,factors)
    except (Outside,ValueError,TypeError,OverflowError):
        return ["UNKNOWN"],{}


if __name__=="__main__":
    import argparse
    import json
    parser=argparse.ArgumentParser()
    parser.add_argument("input")
    args=parser.parse_args()
    with open(args.input,encoding="ascii") as stream:
        n=int(next(stream))
        answer,stats=run(n,parse(stream))
    print(json.dumps(dict(answer=answer,stats=stats)))
    raise SystemExit(int(answer[0]=="UNKNOWN"))
