"""Physical stress tests for the residue algorithm. NetworkX for small drawings.
No constructor below is imported by the weights-only solver or checker.
"""
from collections import defaultdict,Counter
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"decision"))
from sharp import PIN,SWAP,PLUS,MINUS,ZERO,FILTER,rows,TRIPLES
from check import CROSS,SMALL,LARGE
from residue_weights import CAP

FAN = ((4,5,2,1),(0,3))
CTRL = ((6,1,10,3),(2,7),(8,5,0,11,4,9))


def mixer(b):
    return list(zip((1,2,1,2,1),(PLUS,PLUS,ZERO,MINUS,(MINUS,ZERO,PLUS)[b%3])))


def audit():
    assert rows(FAN) == {((i,i),(i,i)) for i in range(2)}
    assert rows(FILTER[0])=={((0,),(0,))}
    assert len(rows(CTRL))==6
    for g in (PLUS,MINUS,ZERO,CTRL):
        assert len(set(zip(*(a+b for a,b in rows(g)))))==2*len(g)
    assert {(x,y,u,v) for x,y,u,v in product(range(2),repeat=4)
            if ((x,y,u),(x,v,y)) in rows(CTRL)} == {
                (x,y,int(x==y),int(x==y)) for x,y in product(range(2),repeat=2)}
    for b in range(3):
        states = {(x,x) for x in TRIPLES}
        for j,g in mixer(b):
            new = set()
            for x,s in states:
                for u,v in rows(g):
                    if (s[0],s[j]) == u:
                        t = list(s)
                        t[0], t[j] = v
                        new.add((x,tuple(t)))
            states=new
        assert states=={(x,y) for x in TRIPLES for y in TRIPLES if (sum(y)-sum(x))%3==b}
    def edges(paths,s):
        return {tuple(sorted((s+i,s+j))) for p in paths for i,j in zip(p,p[1:])}
    checks=0
    for A in [(CROSS,),PIN,SWAP,(CAP,),(SMALL,),(LARGE,)]:
        u=sum(map(len,A))
        for B in ([(SMALL,),(LARGE,)] if u in (16,22) else
                  [CTRL,FAN,FILTER[0],PLUS,ZERO,MINUS,SWAP,PIN,(CAP,),(CROSS,)]):
            v=sum(map(len,B))
            for s in range(1-v,u):
                if not s and A==B:
                    continue
                e,f=edges(A,0),edges(B,s)
                assert (any(s<=a<b<s+v for a,b in e-f) or
                        any(0<=a<b<u for a,b in f-e) or
                        max(Counter(a for t in e|f for a in t).values())>2)
                checks+=1
    print("mixer supports 22 21 21, equality fan, overlap exclusions",checks)


def build(system,nonlinear=True,restrict=()):
    """Rows are triples of signed one-based names and a right side in F3."""
    parts=[]
    nxt={}
    n=0
    def put(g):
        nonlocal n
        ids = []
        for p in g:
            ids.append(len(parts))
            parts.append([n+v for v in p])
        n+=sum(map(len,g))
        return ids
    def link(a,b):
        assert a not in nxt
        nxt[a]=b
    pins=[]
    def add(g):
        ids=put(g)
        pins.append((ids[0],put(PIN)[0]))
        return ids
    sources=defaultdict(list)
    sinks=defaultdict(list)
    for names,rhs in system:
        assert len(set(map(abs,names)))==len(names)==3 and all(names)
        private={}
        for sign in (1,-1):
            legs=[[],[],[]]
            for j,g in mixer(sign*rhs):
                a,b=add(g)
                legs[0].append(a)
                legs[j].append(b)
            for x,path in zip(names,legs):
                for a,b in zip(path,path[1:]):
                    link(a,b)
                if not nonlinear:
                    sources[sign*x].append(path[-1])
                    sinks[-sign*x].append(path[0])
                elif sign*x>0:
                    sources[abs(x)].append(path[-1])
                    private[abs(x)]=path[0]
                else:
                    sinks[abs(x)].append(path[0])
                    private[-abs(x)]=path[-1]
        if nonlinear:
            for x in map(abs,names):
                a,b,c=add(CTRL)
                sources[x].append(a)
                sinks[x].append(a)
                sources[-x].append(c)
                sinks[-x].append(b)
                link(private[-x],c)
                link(b,private[x])
    for x in sorted(set(restrict)):
        assert nonlinear and x>0 and sources[-x]
        mark,=add(FILTER[0])
        link(sources[-x][0],mark)
        sources[-x][0]=mark
    for x in sorted(sources):
        assert len(sources[x])==len(sinks[x])>=(3 if nonlinear else 2)
        ring=[]
        for a,b in zip(sources[x],sinks[x]):
            u,v=add(FAN)
            link(a,u)
            link(u,b)
            ring.append(v)
        for i,v in enumerate(ring):
            link(ring[i-1],v)
    for u,pin in pins:
        nxt[pin],nxt[u]=nxt[u],pin
    assert sorted(nxt)==sorted(nxt.values())==list(range(len(parts)))
    seen=set()
    roots=[]
    for v in range(len(parts)):
        if v in seen:
            continue
        roots.append(v)
        while v not in seen:
            seen.add(v)
            v=nxt[v]
    u=roots[0]
    for v in roots[1:]:
        a,b=put(SWAP)
        nxt[a],nxt[b]=nxt[v],nxt[u]
        nxt[u],nxt[v]=a,b
    p=[]
    k=0
    while True:
        p+=parts[k]
        k=nxt[k]
        if not k:
            break
    assert sorted(p)==list(range(n)) and n%6==0
    assert all((v-p[i-1])%2 for i,v in enumerate(p))
    j=p.index(n-1)+1
    return p[j:]+p[:j]


def ring(n,b):
    return [([1+(i+j)%n for j in range(3)],b[i]) for i in range(n)]


def lift(groups,answer,trace):
    """Undo the table projections using only data saved by the weights reader.
    Re-expand all paths, compare with numerical addition and with the guards.
    """
    from bisect import bisect_left
    from check import table
    from integration import check_sum,physical
    assert answer[0]=="YES"
    bits={x:t>>i&1 for group,t in zip(groups,answer[1]) for i,x in enumerate(group)}
    for scope,choices in trace.get("clusters",[]):
        bits.update(choices[tuple(bits[x] for x in scope)])
    assigned={e:bits.get(r,0) for e,r in trace["alias"].items()}
    for weights,internal,target,possible,scope in trace["cells"]:
        w=possible[target-sum(weights[x]*assigned[x] for x in scope)]
        assigned.update({e:w>>j&1 for j,e in enumerate(internal)})
    p,skipped,ren,q=trace["unwrap"]
    base=bytearray(len(q))
    for i,v in enumerate(q):
        u=q[i-1]
        base[u]=assigned[min(v,u)*len(q)+max(v,u)]
    carry=check_sum(q,base)
    expanded=bytearray(len(p))
    for v,u in ren.items():
        expanded[v]=base[u]
    pos={v:i for i,v in enumerate(p)}
    # At every skipped path, its two ends carry the preceding surviving
    # selector signal. The crossing receives the carry of its numerical gap.
    signal=base[q[-1]]
    boundary=bytearray(len(p))
    for v in p:
        if v in ren:
            signal=base[ren[v]]
        else:
            boundary[v]=signal
    ordered=sorted(ren)
    for s,path in skipped:
        c=carry[bisect_left(ordered,s)]
        a=boundary[s]
        mask,=table((path,),s%2)[c,c,a,a]
        fwd=p[(pos[s+path[0]]+1)%len(p)]==s+path[1]
        if not fwd:
            path=path[::-1]
        for j,v in enumerate(path[:-1]):
            expanded[s+v]=mask>>(j if fwd else len(path)-2-j)&1
        expanded[s+path[-1]]=a
    cc=check_sum(p,expanded)
    if "tiles" not in trace:
        return p,expanded
    tiles,h=trace["tiles"]
    forward=set(p[1:h+1])
    paths={0:(0,),len(p)-1:(0,)}
    for v,(lo,l) in enumerate(tiles,1):
        block=SMALL if l==16 else LARGE
        paths[v]=block if v in forward else block[::-1]
    order=[lo+r for v in p for lo in [0 if v==0 else
           1+sum(l for _,l in tiles) if v==len(p)-1 else tiles[v-1][0]]
           for r in paths[v]]
    return order,physical(p,expanded,cc,paths,[],[])


def final_tests():
    from array import array
    from copy import deepcopy
    from integration import planar,choose,physical
    from residue_weights import read,cycle,matcher
    from residue import solve,verify,span,member
    for b in (0,1):
        p=build(ring(4,[0,1,2,b]))
        q,_,_,k,_=planar(p,None,None)
        z=array('I',physical(q,None,None,choose(q),[],None))
        def stream():
            # Change both traversal direction and starting vertex.
            for j in range(len(z)-1,-1,-1):
                yield z[(j+37)%len(z)],z[(j+38)%len(z)]
        trace={}
        gs,dom,factors=read(len(z),stream(),trace)
        result=solve(dom,factors)
        assert verify(dom,factors,result)
        assert member(dom,factors)
        assert result[0]==("YES" if not b else "NO")
        core=trace["unwrap"][-1]
        has=matcher(core)
        assert not any(has(s,g) for s in (0,2) for g in (PIN,SWAP))
        # Note 18 would require a gap pin after the first core pair.
        from mod3_weights import decode,Unknown
        from mod3_pin_decide import decide_weights
        assert decide_weights(len(z),stream())==("UNKNOWN",None)
        try:
            decode(len(z),stream())
        except Unknown:
            pass
        else:
            raise AssertionError("unexpected Note 18 acceptance")
        for ids,rows_ in factors:
            assert len(ids)==3
            assert len(span([tuple(v>>i&1 for v in r for i in range(2))+(1,)
                             for r in rows_]))==7
        print("physical",b,len(p),k,len(z),result,flush=True)
        if not b:
            order,mask=lift(gs,result,trace)
            assert order==list(cycle(len(z),stream()))
            print("exact integer witness and guards verified",sum(mask),flush=True)
        else:
            bad=deepcopy(result)
            bad[1][0][0][1]=(bad[1][0][0][1]+1)%3
            assert not verify(dom,factors,bad)


def old_physical():
    from mod3_physical import compiled,layout_rows,chain,bipartite,tseitin
    from check import positive,cubic
    from residue_weights import run
    from random import Random
    for b in (0,1):
        f=tseitin(2,[(0,1)],[0,b],full=False)
        rows,m=layout_rows(cubic(positive(*chain(*f,Random(123)))))
        p=bipartite(rows,m,None)[0]
        n,weights=compiled(p)
        ans=run(n,weights)
        print("old physical",n,b,ans,flush=True)
        assert ans[0]==("YES" if not b else "EMPTY")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    import argparse
    ap=argparse.ArgumentParser()
    ap.add_argument("--physical",action="store_true")
    ap.add_argument("--old-physical",action="store_true")
    opt=ap.parse_args()
    audit()
    if opt.physical:
        final_tests()
    if opt.old_physical:
        old_physical()
