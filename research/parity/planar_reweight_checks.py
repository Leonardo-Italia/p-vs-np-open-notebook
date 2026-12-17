"""Finite exact checks for the positive-penalty extension of Note 22."""
from collections import Counter
from itertools import combinations, product
from random import Random
from math import gcd

import networkx as nx
from planar_energy import coefficients, component, value
from planar_energy_checks import compile_rows, mesh
from residue import verify, Outside, lift
import residue_weights
from window_decide import systematic


def row_polys(eq):
    return [coefficients([row]) for row in eq]


def penalty(free, eq, weights):
    if len(eq) != len(weights) or not all(type(w) is int and w >= 1 for w in weights):
        raise ValueError("one positive integer penalty per pivot")
    terms = Counter()
    for poly, w in zip(row_polys(eq), weights):
        for m, c in poly.items():
            terms[m] += w*c
    G = nx.Graph()
    G.add_nodes_from([-1, *free])
    offset = terms.get((), 0)
    for m,c in terms.items():
        if not m or not c:
            continue
        if len(m) > 2:
            raise Outside("cubic")
        i,j = m if len(m) == 2 else (-1,m[0])
        G.add_edge(i,j,weight=abs(c),want=int(c>0))
        offset -= abs(c)
    if not nx.check_planarity(G)[0]:
        raise Outside("nonplanar")
    x,cost = {},0
    for ns in nx.connected_components(G):
        if len(ns) == 1:
            x[next(iter(ns))] = 0
        else:
            sub, w, _ = component(G.subgraph(ns))
            x.update(sub)
            cost += w
    x.pop(-1)
    result = sum(w for (_,row,h),w in zip(eq,weights) if value(row,h,x)==2)
    assert 8*result == offset+2*cost
    return result,x,G


def rebalance_one(free,eq):
    """Polynomial subset of the fixed-support LP: change at most one row."""
    weights = [1]*len(eq)
    try:
        return weights,penalty(free,eq,weights)
    except Outside:
        pass
    ps = row_polys(eq)
    for m,c in coefficients(eq).items():
        if not m:
            continue
        for j,p in enumerate(ps):
            a=p.get(m,0)
            if a*(a-c)>0:
                q=abs(a)
                num=abs(a-c)
                d=gcd(num,q)
                weights=[q//d]*len(eq)
                weights[j]=num//d
                try:
                    return weights,penalty(free,eq,weights)
                except Outside:
                    pass
    raise Outside("no certified one-row reweighting")


def windows(n, spec):
    eq=[]
    for i,(scope,mask) in enumerate(spec):
        row={j:2 if mask&(4>>l) else 1 for l,j in enumerate(scope)}
        eq.append((n+i,row,(2-mask.bit_count())%3))
    return eq


def direct(spec,bits,ws):
    ans=0
    for (scope,mask),w in zip(spec,ws):
        u={bits[j] ^ ((mask>>(2-k))&1) for k,j in enumerate(scope)}
        ans+=w*(len(u)==1)
    return ans


def main():
    pos=list(zip([(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(1,3,4)], [2,0,0,0,0,0]))
    neg=list(zip(combinations(range(5),3),[1,0,3,1,3,2,0,3,0,3]))
    for expected,spec in [(10,pos),(0,neg)]:
        eq=windows(5,spec)
        assert len(coefficients(eq)) == 11
        for j,w in enumerate(([2,1,1,1,1,1] if expected else [1,1,2,1,1,1,1,1,1,1], None)):
            if w is None:
                w,(v,x,G)=rebalance_one(range(5),eq)
            else:
                v,x,G=penalty(range(5),eq,w)
            a=[direct(spec,b,w) for b in product((0,1),repeat=5)]
            assert a.count(0)==expected and v==min(a)
            if j==0:
                assert not G.has_edge(0,1)
        p=compile_rows(5,spec,seed=22092+expected)
        _,dom,fs=residue_weights.read(len(p),((p[i-1],p[i]) for i in range(len(p))))
        ff,ee,ok,words,data=systematic(dom,fs)
        assert ok and len(ff)==5
        ww,(vv,xx,gg)=rebalance_one(ff,ee)
        assert bool(vv)==(not expected)
        if expected:
            for i,row,b in ee:
                xx[i]=value(row,b,xx)
            out=[None]*len(dom)
            for i,b in xx.items():
                out[i]=words[i][b]
            rhs,cols,J,log=data
            assert verify(dom,fs,list(lift(rhs,cols,J,out,log)))
        print("pre-drawing reordered", expected,len(p),vv,gg.number_of_edges())

    for h in (2,4):
        for yes in (True,False):
            n,rows=mesh(h,yes)
            translated={0:0,1:n,2:n+1,3:n+2,4:n+3}
            spec=rows+[(tuple(translated[i] for i in s),m) for s,m in pos]
            eq=windows(n+4,spec)
            try:
                penalty(range(n+4),eq,[1]*len(eq))
            except Outside as e:
                assert str(e)=="nonplanar"
            else:
                assert False
            ws=[1]*len(eq)
            ws[len(rows)]=2
            val,x,g=penalty(range(n+4),eq,ws)
            assert val==(not yes)
            print("joined mesh",h,yes,n+4,len(eq),g.number_of_edges(),val)

    random=Random(23871)
    counts=Counter()
    for _ in range(600):
        n=random.randrange(3,8)
        spec=[(t,random.randrange(8)) for t in random.sample(list(combinations(range(n),3)),random.randrange(min(12,n*(n-1)*(n-2)//6)+1))]
        eq=windows(n,spec)
        try:
            w,(v,x,g)=rebalance_one(range(n),eq)
        except Outside:
            counts["not certified"]+=1
            continue
        brute=[direct(spec,b,w) for b in product((0,1),repeat=n)]
        assert v==min(brute) and direct(spec,x,w)==v
        counts["weighted" if max(w,default=1)>1 else "unweighted"]+=1
    print("exhaustive controls",dict(counts))


if __name__=="__main__":
    main()
