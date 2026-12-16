"""Independent boundary tables, overlap tests and physical replays."""
from array import array
from collections import Counter
from itertools import product
from check import PIN,SWAP,CROSS,table,layout
from mod3 import Unknown
from mod3_physical import layout_rows,bipartite,compiled
from mod3_pinned_weights import PIN_ONE,decode_pinned
from mod3_weights import CAP,decode

def overlap_and_tables():
    data=[(PIN,),SWAP,(CROSS,),(CAP,),(PIN_ONE,)]
    def edge(p,d):
        return {tuple(sorted((u+d,v+d))) for a in p for u,v in zip(a,a[1:])}
    tested=0
    for a,b in product(data,repeat=2):
        n=sum(map(len,a));m=sum(map(len,b));aa=edge(a,0)
        for k in range(1-m,n):
            if a==b and not k:continue
            u,v=aa,edge(b,k);both=u|v
            exact=(u=={e for e in both if all(0<=i<n for i in e)}
               and v=={e for e in both if all(k<=i<k+m for i in e)})
            assert not exact or max(Counter(i for e in both for i in e).values())>2
            tested+=1
    for phase in (0,1):
        for required,path in [(phase,CAP),(1-phase,PIN_ONE)]:
            v=table((path,),phase)
            assert {k:len(rows) for k,rows in v.items()}==dict.fromkeys(((required,required,0,0),(required,required,1,1)),1)
    print("overlaps",tested,flush=True)

def preplanar(p,at):
    # Insert each pin at a gap, on the selector arc leaving the preceding column.
    before={}; spans={}; shift=0
    for i in range(len(p)):
        for pin in at.get(i,()):
            spans.setdefault(i-1,[]).append((i+shift,PIN_ONE if pin^(i&1) else CAP))
            shift+=12
        before[i]=i+shift
    result=[]
    for v in p:
        result.append(before[v])
        z=before[v]
        for lo,path in spans.get(v,[]):
            order=path if (lo+path[0]-z)%2 else path[::-1]
            result.extend(lo+x for x in order)
            z=result[-1]
    assert len(result)==len(p)+shift
    assert all((u-v)%2 for u,v in zip(result,result[1:]+result[:1]))
    return result

def verify_fixture():
    source=[(0,1,2)]*3
    r,m=layout_rows(source)
    p=bipartite(r,m,None)[0]
    for at,k in (({},3),({1:[1]},1),({1:[0]},2),({1:[1],15:[1]},0),
                 ({1:[0,1]},0),({3:[0]},None),({29:[1]},1)):
        n,weights=compiled(preplanar(p,at))
        q=array('I',(u for u,v in weights))
        layout(q)
        def sparse():
            for i in range(n-1,-1,-1):
                yield q[(i+11)%n],q[(i+12)%n]
        if n<200000:
            def dense():
                for x,y in sparse():yield (1<<x)|(1<<y)
        if k is None:
            try:decode_pinned(n,sparse())
            except Unknown:pass
            else:raise AssertionError("unhandled gap accepted")
            print("unsupported",n,flush=True)
            continue
        rows,pins=decode_pinned(n,sparse())
        assert Counter(map(frozenset,rows))==Counter(map(frozenset,r))
        assert pins==tuple(sorted({((j-1)//14,b) for j,bs in at.items() for b in bs}))
        witnesses=sum(all(sum(a[x] for x in z)==1 for z in rows) and all(a[x]==b for x,b in pins)
            for a in product((0,1),repeat=len(rows)))
        assert witnesses==k
        if at:
            try:decode(n,sparse())
            except Unknown:pass
            else:raise AssertionError("ordinary decoder accepted")
        else: assert decode(n,sparse())==rows
        if n<200000:assert decode_pinned(n,dense())==(rows,pins)
        print(n,at,pins,witnesses,flush=True)

if __name__=='__main__':
    overlap_and_tables()
    verify_fixture()
