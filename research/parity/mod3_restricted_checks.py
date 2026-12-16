"""Compare the decoder with direct numerical carry search before planarization."""
from array import array
from collections import Counter, defaultdict, deque
from itertools import product
from check import PIN,SWAP,layout
from mod3_physical import layout_rows,bipartite,compiled
from mod3_pinned_checks import preplanar
from mod3_restricted_weights import decode_restricted,profiles

def direct(p,pins):
    n=len(p);pos={v:i for i,v in enumerate(p)}
    idx=[];near=defaultdict(list)
    for i in range(n):
        j=pos[i]
        row=(j,(j-1)%n,n+i,n+i+1)
        idx.append(row)
        for v in row:near[v].append(i)
    choices=[[t for t in product((0,1),repeat=4) if sum(t[:3])==(i&1)+2*t[3]] for i in range(n)]
    base={n:0,2*n:0}
    for i,bs in pins.items():
        for b in bs:
            if n+i in base and base[n+i]!=b:return 0
            base[n+i]=b
    visits=0
    def dfs(facts,queue):
        nonlocal visits
        visits+=1
        assert visits<50000
        while queue:
            i=queue.popleft()
            row=idx[i]
            opts=[t for t in choices[i] if all(facts.get(v,x)==x for v,x in zip(row,t))]
            if not opts:return 0
            for k,v in enumerate(row):
                if v not in facts:
                    b=opts[0][k]
                    if all(t[k]==b for t in opts):
                        facts[v]=b
                        queue.extend(near[v])
        if len(facts)==2*n+1:return 1
        i=max((i for i in range(n) if any(v not in facts for v in idx[i])),
              key=lambda j:sum(x in facts for x in idx[j]))
        v=next(x for x in idx[i] if x not in facts)
        return sum(dfs(facts|{v:b},deque(near[v])) for b in (0,1))
    return dfs(base,deque(range(n)))

def test():
    source=[(0,1,2)]*3+[(3,4,5)]*3
    r,m=layout_rows(source)
    p=bipartite(r,m,None)[0]
    assert len(p)==96,len(p)
    swap=72
    for template in [(PIN,),SWAP]:
        tr=profiles(template)
        ff=[]
        for i in range(13):
            ff.append(tuple(tr[x][i] for x in sorted(tr)))
        assert ff== ([(0,0)]*3+[(0,1),(0,0),(1,0)]+[(0,0)]*5+[(1,1),(0,0)]
                      if template==(PIN,) else
                      [(0,0,0,0)]*3+[(0,0,1,1),(0,0,0,0),(1,1,0,0),
                       (0,0,0,0),(0,1,0,1),(0,1,0,1),(1,1,1,1),
                       (0,1,0,1),(0,1,0,1),(0,0,0,0)])
        print("profiles",ff,flush=True)
    tests=[{}, {2:[1]}, {72:[1]}, {3:[0]}, {3:[1]}, {12:[1]}, {5:[0]}, {5:[1]}, {7:[0]},
           {1:[0],3:[0]}, {swap+1:[0]}, {swap+1:[1]}, {swap+10:[1]},
           {swap+2:[1],swap+4:[1]}, {swap+11:[0,1]}, {swap+5:[0]}, {swap+5:[1]},
           {swap+5:[0],swap+11:[1],1:[1]}]
    for at in tests:
        count=direct(p,at)
        n,w=compiled(preplanar(p,at))
        q=array('I',(u for u,v in w));layout(q)
        pairs=((q[k],q[(k+1)%n]) for k in range(n-1,-1,-1))
        rows,extra=decode_restricted(n,pairs)
        assert Counter(map(frozenset,rows))==Counter(map(frozenset,r))
        got=sum(all(sum(a[x] for x in z)==1 for z in rows)
                and all(mask>>(sum(a[x]<<j for j,x in enumerate(scope)))&1
                        for scope,mask in extra) for a in product((0,1),repeat=len(rows)))
        assert count==got,(at,extra,count,got)
        print(n,at,extra,count,flush=True)

if __name__=='__main__':test()
