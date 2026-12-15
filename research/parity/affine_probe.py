from integration import choose, planar, bipartite, physical, split
from check import cubic, solve
from time import perf_counter

def scope(q):
 n=len(q);p={v:i for i,v in enumerate(q)}
 def s(i):return 1+i%n
 def c(i):return n+i if 0<i<n else -1
 col=[(c(i),s(p[i]-1),s(p[i]),c(i+1)) for i in range(n)]
 for i,v in enumerate(col):
  yield v,tuple(r for r in range(16) if (r&7).bit_count()==(i%2)+2*(r>>3)
        and all(x!=-1 or not(r>>j&1) for j,x in enumerate(v)))

def full_scopes(q):
 n=len(q)
 base=list(scope(q))
 yield from base
 # Adjacency in either factor direction; a shared edge can be both.
 adj={(i,i+1) for i in range(n-1)} | {tuple(sorted((a,b))) for a,b in zip(q,(*q[1:],q[0]))}
 for i,j in sorted(adj):
  (u,us),(v,vs)=base[i],base[j]
  vv=tuple(dict.fromkeys(u+v)); pp={x:k for k,x in enumerate(vv)}
  shared=set(u)&set(v)
  nd=lambda w,r:sum(((r>>k)&1)<<pp[x] for k,x in enumerate(w))
  a={r:nd(u,r) for r in us};b={r:nd(v,r) for r in vs}
  mask=sum(1<<pp[x] for x in shared)
  rows=tuple(x|y for x in a.values() for y in b.values() if not((x^y)&mask))
  assert len(set(rows))==len(rows)
  yield vv,rows


def reduced(D,row):
 row=set(row); free=set()
 while row:
  k=max(row)
  if k in D:row.symmetric_difference_update(D[k])
  else: row.remove(k);free.add(k)
 return frozenset(free)

def add(D,r):
 r=reduced(D,r)
 if r=={0}: raise ValueError('inconsistent')
 if r: D[max(r)]=r

def close(S, pins=(), status=False):
 D={}
 for x,b in pins:add(D,{x,0} if b else {x})
 rounds=0
 while True:
  nr=len(D);rounds+=1
  for vs,rs in S:
   opts=[frozenset()]; a=[]
   for v in vs:
    f=reduced(D,{v}) if v>=0 else frozenset()
    a.append(f);opts.extend(g^f for g in tuple(opts))
   deps=[(j,int(bool(r))) for j,r in enumerate(opts) if not r or r=={0}]
   keep=[x for x in rs if all((x&j).bit_count()%2==r for j,r in deps)]
   if not keep:raise ValueError('empty scope')
   b=keep[0]; diff=[b^x for x in keep[1:]]
   for j,r in enumerate(opts):
    if r and r!={0} and all(not((j&x).bit_count()%2) for x in diff):
     add(D,r^{0} if (j&b).bit_count()%2 else r)
  if status:print('round',rounds,'rank',len(D),flush=True)
  if len(D)==nr:return D

def run(src, expected_count, expected_n, expected_rank):
    rows = cubic(src)
    assert len(list(solve(rows))) == expected_count
    p, _, _ = bipartite(rows, split(rows), None)
    q, _, _, _, old = planar(p, None, None)
    x = physical(q, None, None, choose(q),
                 [old[14*i] for i in range(len(rows))], None)
    assert len(x) == expected_n
    # Feed only the physical selector cycle to the closure, not the
    # gadget blocks, source roles, or original variable projections.
    s = list(full_scopes(x))
    d = close(s)
    assert len(d) == expected_rank
    print(f"source count {expected_count}, columns {len(x)}, "
          f"scopes {len(s)}, affine rank {len(d)}, "
          f"residual dimension {2*len(x)-1-len(d)}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    run([(3,3,4),(0,0,0)], 0, 118854, 178281)
    run([(3,3,4),(0,1,2)], 3, 132078, 198117)
