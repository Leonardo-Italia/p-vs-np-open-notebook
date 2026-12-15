"""Exact degree-two closure on full shared-matching compiler outputs."""
from affine_probe import add, close, reduced
from check import cubic, solve
from integration import bipartite, choose, physical, planar, split
from time import perf_counter

def scope(q):
 n=len(q);p={v:i for i,v in enumerate(q)}
 def s(i):return 1+i%n
 def c(i):return n+i if 0<i<n else -1
 col=[(c(i),s(p[i]-1),s(p[i]),c(i+1)) for i in range(n)]
 for i,v in enumerate(col):
  yield v,tuple(r for r in range(16) if (r&7).bit_count()==(i%2)+2*(r>>3)
        and all(x!=-1 or not(r>>j&1) for j,x in enumerate(v)))
 for i in range(1,n-1,2):
  u,v=col[i],col[i+1]
  assert len(set(u)&set(v))==2
  allv=tuple(dict.fromkeys(u+v)); ids={x:j for j,x in enumerate(allv)}
  rows=[]
  for r in range(1<<len(allv)):
   v3=lambda *w:sum(r>>ids[x]&1 for x in w)
   if v3(*u[:3])==1+2*v3(u[3]) and v3(*v[:3])==2*v3(v[3]): rows.append(r)
  yield allv,tuple(rows)

def product(a,b):
    ans=set()
    for x in a:
        for y in b:
            term=tuple(sorted({x,y}-{0}))
            if term in ans: ans.remove(term)
            else: ans.add(term)
    return ans

def form(a):
    return {() if x==0 else (x,) for x in a}

def cancellation(q,D):
    n=len(q)
    pos={x:i for i,x in enumerate(q)}
    red=[frozenset()]+[reduced(D,{i}) for i in range(1,2*n)]
    rows={}
    affine={}
    def selectors(i):
        return {1+(pos[i]-1)%n, 1+pos[i]}
    def carry(i):
        return red[n+i] if 0<i<n else red[0]
    def polynomials():
        for i in range(1,n-1,2):
            left=selectors(i)
            right=selectors(i+1)
            a=red[next(iter(left-right))]
            b=red[next(iter(right-left))]
            c=carry(i)
            yield product(a,c)^form(a^c^b^{0})
            yield product(a,b)
            yield product(b,c)
        c=carry(n-1)
        a,b=map(red.__getitem__,selectors(n-1))
        yield product(c,a)
        yield product(c,b)
        yield product(a,b)
    for f in polynomials():
        while f:
            k=max(f,key=lambda x:(len(x),x))
            if len(k)<2:
                add(affine,{m[0] if m else 0 for m in f})
                break
            if k not in rows:
                rows[k]=f
                break
            f^=rows[k]
    return len(rows),affine

def compile_rows(src):
    rows=cubic(src)
    p,_,_=bipartite(rows,split(rows),None)
    q,_,_,_,old=planar(p,None,None)
    return physical(q,None,None,choose(q),[old[14*i] for i in range(len(rows))],None)

def run(src, expected_count, expected_n, expected):
    t0=perf_counter()
    assert len(list(solve(cubic(src)))) == expected_count
    print('source count',expected_count,flush=True)
    q=compile_rows(src)
    n=len(q)
    assert n == expected_n
    print('columns',n,flush=True)
    D=close(list(scope(q)),status=True)
    trace=[]
    for _ in range(len(expected)):
        try:
            r,A=cancellation(q,D)
        except ValueError as e:
            raise AssertionError('unexpected refutation') from e
        print('dim',2*n-1-len(D),'quad rank',r,'new affine rank',len(A),
              'seconds',round(perf_counter()-t0,2),flush=True)
        trace.append((2*n-1-len(D),r,len(A)))
        if not A:
            assert trace == expected
            return
        for row in A.values(): add(D,row)
    raise AssertionError('closure did not stabilize')

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    run([(3,3,4),(0,0,0)], 0, 118854,
        [(59426,144997,33282),(26144,72504,5929),(20215,60438,208),
         (20007,59814,104),(19903,59502,104),(19799,59398,0)])
    run([(3,3,4),(0,1,2)], 3, 132078,
        [(66038,161197,36918),(29120,80802,6559),(22561,67440,244),
         (22317,66708,122),(22195,66342,122),(22073,66220,0)])
