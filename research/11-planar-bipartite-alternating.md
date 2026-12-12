# Alternating Subset Sum with a planar bipartite column graph

The alternating single-cycle problem remains **NP-complete for decision and #P-complete for exact counting when the union of the numerical path and the selection cycle is both planar and bipartite**. The map in this note is parsimonious. This is stronger than imposing [planarity](09-planar-alternating.md) or [bipartiteness](10-bipartite-alternating.md) separately, but it does not resolve P vs NP. The proof uses a new eighteen-column crossing block; its finite arithmetic and embedding certificates are executable below.

## A bipartite crossover

In a block with selection path \(p=(p_0,\dots,p_{n-1})\), write \(q_0,\dots,q_n\) for the selection bits, including the two terminals, and \(c,d\) for the carry in and out. Its equation, with local target \(U\), is
\[
 c+\sum_j(q_j+q_{j+1})2^{p_j}=U+2^n d .
\]
Use the path with relative numerical positions
\[
 p=(14,17,16,5,10,9,6,7,8,15,12,13,0,11,4,3,2,1).
\]
For \(n=18\) and alternating target starting at zero, \(U=174762\). The full nonzero table has \(c=d\) and \(q_0=q_n=b\), with one word each:

| \(c\) | \(b\) | Selection word \(q_0\ldots q_n\) |
|---:|---:|---|
| 0 | 0 | 0100011110011111000 |
| 0 | 1 | 1001000011111100011 |
| 1 | 0 | 0110000011111011000 |
| 1 | 1 | 1111011110001000011 |

Complementing every bit gives the opposite phase, still with the same transparent boundary signature. The selection path alternates index parity, so its union with the numerical path is bipartite. The block has a disk embedding with ports in alternating order \(C_i,S_i,C_o,S_o\). For verification, attach the four ports to a rim in that order and add one hub adjacent to all four rim vertices as in [Note 09](09-planar-alternating.md#the-local-crossover). The checker verifies a plane rotation system of this augmented graph. In any such embedding the block lies in the wheel face incident to all four rim vertices, since the block is connected. Removing the wheel gives the required disk. Reversing the selection traversal swaps its terminal labels without changing the table, and reflecting the disk supplies either orientation of these alternating port placements.

The same checker verifies these optional twelve-column straight pins, each starting with target zero:

| Required carry \(c=d\) | Selection path |
|---:|---|
| 0 | \(2,3,4,1,8,7,10,9,0,11,6,5\) |
| 1 | \(2,7,8,1,0,11,4,5,10,9,6,3\) |

They transmit the selection bit with unique completion and disallow all other carry settings. Both have a disk embedding with order \(C_i,S_i,S_o,C_o\); complement the arithmetic phases as above and reverse the selection traversal when required.

## Compose with the bipartite compiler

Take an already alternating instance with \(N\) columns and a bipartite union graph, such as the output of Note 10. Since the numerical path fixes the colors, every selection edge joins opposite numerical parities. Use the two-layer drawing of [Note 09](09-planar-alternating.md#planarize-an-arbitrary-input-cycle): the numerical path is \(y\)-monotone, the selector is an \(x\)-monotone path with its closing edge outside the rectangle, and intersections of distinct edges occur only between the two layers. Shared edges are separated in a narrow neighborhood, without new intersections. After a general-position perturbation, disks around the \(K\le(N-1)^2\) crossings are disjoint.

Replace each crossing by the new disk. Each opened numerical gap receives its blocks in numerical traversal order, and each old selection edge receives them in selector traversal order. The eighteen inserted numerical positions are consecutive and even in number, so old target bits and old column parities are unaffected. Choose the local phase from the numerical gap. At a selection edge whose starting old vertex has parity \(\gamma\), orient each inserted selector path to begin on parity \(1-\gamma\) and end on parity \(\gamma\); both orientations are available. Consequently the portions of the old edge between disks, and the final link to its other old endpoint, all join opposite colors. Reflection supplies the required alternating disk order for either selector orientation. This ensures global bipartiteness as well as local bipartiteness.

For completeness, one may impose any given set of \(h\) internal carry values on the input. Insert the corresponding straight pins at the beginning of their numeric gaps, before any crossing disks. Place each near the preceding old vertex between the outgoing numerical ray and an adjacent selector ray. If the selector ray points away from the old vertex, the two inputs lie at the same end of the parallel strip, and the pin starts its selector traversal on an even relative column. If it points toward the old vertex, the selector output lies next to the numerical input, and reversing the pin's selector traversal both fits this placement and gives the opposite parity. Thus the geometric choice and the coloring constraint agree. Put one final zero pin at the numerical high end in the same way, along an outgoing numerical leaf at the last old vertex. It starts at phase zero, since the old target ends at one. Its relative indices 10 and 11 are not adjacent in its selection path, so the two highest columns are not a selection edge. Every resulting weight is strictly below the alternating target as in Notes 09 and 10; the extended selection graph is still a simple cycle and all weights are distinct.

Every old carry and selection value travels unchanged through its sequence of replacement blocks, with a unique continuation in each disk; any added pins enforce exactly the chosen carry values. Contracting the disks recovers the original witness, with the same carry values. This proves a bijection on numerical subsets without leaving any prescriptions in the output. The new width is \(M=N+18K+12h+12\). The drawings and the explicitly written integers are polynomial in size. Taking \(h=0\) and composing with the parsimonious cubic reduction of Note 10 proves the two hardness assertions. This compilation has quadratic worst-case column overhead, and does not claim an unrestricted transfer of treewidth or minor structure.

## Checks

A seeded search tested 25,000,000 parity-alternating path orders of length 18, using a page-color feasibility filter and a local carry search. The displayed example is a positive certificate only; there is no minimality claim. Independent exhaustive weighted evaluation verifies the three templates at both phases and their wheel embeddings. The script below additionally checks bipartite parity, planar embeddings, the weight restrictions, and integer sums on 320 compiled instances up to 2,642 columns. It examines 85,936 original subsets and tests all 46 valid ones as exact integer lifts. Independent meet-in-the-middle search on six unprofiled numerical outputs matches the original prescribed counts, including two positive cases. A separate integration run took twelve outputs of the Note 10 compiler and checked 39 exact lifts up to 1,434 columns.

<details>
<summary>Executable arithmetic and drawing checks (Python 3 + NetworkX)</summary>

~~~python
from itertools import product
import networkx as nx
X=(14,17,16,5,10,9,6,7,8,15,12,13,0,11,4,3,2,1)
P0=(2,3,4,1,8,7,10,9,0,11,6,5)
P1=(2,7,8,1,0,11,4,5,10,9,6,3)
def arith(p,s):
 n=len(p);t=sum((s^(i%2))<<i for i in range(n));rows={}
 for k in range(1<<(n+1)):
  v=sum(((k>>i&1)+(k>>(i+1)&1))<<j for i,j in enumerate(p))
  for c in (0,1):
   d,u=divmod(c+v,1<<n)
   if u==t:rows.setdefault((c,d,k&1,k>>n),[]).append(k)
 return rows
for p,req in [(X,None),(P0,0),(P1,1)]:
 n=len(p)
 assert all((a^b)&1 for a,b in zip(p,p[1:]))
 g=nx.Graph()
 g.add_edges_from(zip(range(n-1),range(1,n)))
 g.add_edges_from(zip(p,p[1:]))
 ports=[0,p[0],n-1,p[-1]]
 rim=[n+i for i in ([0,1,2,3] if req is None else [0,1,3,2])]
 g.add_edges_from((n+i,x) for i,x in enumerate(ports))
 g.add_edges_from(zip(rim,rim[1:]+rim[:1]))
 g.add_edges_from((n+4,x) for x in rim)
 ok,emb=nx.check_planarity(g);assert ok
 emb.check_structure()
 for s in (0,1):
  A=arith(p,s)
  assert A.keys()=={(c,c,b,b) for c,b in product((0,1),repeat=2) if req is None or c==req^s}
  assert all(len(q)==1 for q in A.values())
  if not s:
   print(p,{k:format(q[0],f'0{n+1}b')[::-1] for k,q in sorted(A.items())},flush=True)
  # Cache uniquely selected local word, including for reversed traversal.
  for (c,d,l,r),w in A.items():
   WW=tuple(w[0]>>j&1 for j in range(n+1))
   globals().setdefault("W",{})[p,s,c,d,l,r]=WW
   W[p[::-1],s,c,d,r,l]=WW[::-1]
 if req is None:print('X rotation:',emb.get_data(),flush=True)
from random import Random
from fractions import Fraction
from itertools import product
from collections import Counter
import math
def cross(A,B):return A[0]*B[1]-A[1]*B[0]
def sub(A,B):return (A[0]-B[0],A[1]-B[1])
rng=Random(967023)
def planarize(O,P):
 n=len(O)
 assert all((a^b)&1 for a,b in zip(O,O[1:]+O[:1]))
 pos={v:i for i,v in enumerate(O)};Q=[]
 for i in range(n):
  while True:
   p=(pos[i],(n*n+1)*i+rng.randrange(n*n+1))
   if all(cross(sub(u,v),sub(p,v)) for j,u in enumerate(Q) for v in Q[:j]): break
  Q.append(p)
 blocks=[];gap=[[] for _ in range(n+1)];edges=[[] for _ in range(n)]
 def put(i,e,u,v,p,s):
  # Each even block ends with the color of the previous old selector.
  if (s^(p[0]&1))==(O[e]&1):p=p[::-1]
  assert (s^(p[0]&1))!=(O[e]&1)
  k=len(blocks);blocks.append((i,e,p,s));gap[i].append((u,k));edges[e].append((v,k))
 for i in range(1,n):
  a,b=Q[i-1:i+1]
  for e in range(n-1):
   x,y=O[e:e+2]
   if len({x,y,i-1,i})!=4:continue
   c,d=Q[x],Q[y];ab=sub(b,a);cd=sub(d,c);ac=sub(c,a);z=cross(ab,cd)
   if z:
    u=Fraction(cross(ac,cd),z);v=Fraction(cross(ac,ab),z)
    if 0<u<1 and 0<v<1:put(i,e,u,v,X,i%2)
 # Install each numerical boundary pin adjacent to a selected ray at the
 # preceding old vertex. Perturb coincident selector and carry rays on
 # opposite sides at their two endpoints.
 for k in list(sorted(P))+[n]:
  s=k%2;i=k-1; j=pos[i];R={}
  for e,i2 in [((j-1)%n,O[(j-1)%n]),(j,O[(j+1)%n])]:
   D=sub(Q[i2],Q[i]) if e<n-1 else ((-1,0) if j==0 else (1,0))
   R[e]=(D,2 if e==(j-1)%n else -1)
  A=sub(Q[i-1],Q[i]) if i else (0,-1)
  B=sub(Q[i+1],Q[i]) if i+1<n else (0,1)
  vv=sorted([((math.atan2(D[1],D[0])+(1e-8 if z<0 else -1e-8))%(2*math.pi),e) for e,(D,z) in R.items()]+
            [(math.atan2(A[1],A[0])%(2*math.pi),-2),(math.atan2(B[1],B[0])%(2*math.pi),-1)])
  ii=next(z for z,(_,e) in enumerate(vv) if e==-1)
  e=next(vv[(ii+z)%4][1] for z in (-1,1) if vv[(ii+z)%4][1]>=0)
  p=P0 if P.get(k,0)==s else P1
  put(k,e,-1,R[e][1],p,s)
 N=0;originals=[];idx={}
 for k in range(n+1):
  for _,j in sorted(gap[k]):
   p,s=blocks[j][-2:];idx[j]=N;assert N%2==s;N+=len(p)
  if k<n: originals.append(N);assert N%2==k%2;N+=1
 order=[]
 for e,x in enumerate(O):
  order.append(originals[x])
  for _,j in sorted(edges[e]):order.extend(idx[j]+v for v in blocks[j][-2])
 assert sorted(order)==list(range(N)) and N%2==0
 pairs=list(zip(order,order[1:]+order[:1]))
 assert all((a^b)&1 for a,b in pairs)
 g=nx.Graph()
 g.add_edges_from(zip(range(N-1),range(1,N)));g.add_edges_from(pairs)
 ok,emb=nx.check_planarity(g);assert ok,(O,P)
 emb.check_structure()
 t=2*((1<<N)-1)//3;w=[(1<<a)+(1<<b) for a,b in pairs]
 assert len(set(w))==N and all(x<t for x in w)
 assert N==n+18*sum(len(b[-2])==18 for b in blocks)+12*(len(P)+1)
 return blocks,edges,t,w
def sat(O,P,m):
 n=len(O);slots=[(m>>i)&1 for i in range(n)];deg=[0]*n
 for e,v in enumerate(O):deg[v]+=slots[e-1]+slots[e]
 c=0;C=[0]
 for i in range(n):
  z=deg[i]+c-i%2
  if z not in (0,2):return
  c=z//2;C.append(c)
  if i+1 in P and P[i+1]!=c:return
 if not c:return C
checked=accepted=trials=largest=0
for k in range(320):
 n=2*rng.randint(2,5) if k<280 else 2*rng.randint(6,19)
 ev=list(range(0,n,2));od=list(range(1,n,2));rng.shuffle(ev);rng.shuffle(od)
 O=[x for q in zip(ev,od) for x in q];P={i:rng.randrange(2) for i in range(1,n) if rng.randrange(3)==0}
 B,E,t,w=planarize(O,P);checked+=1;largest=max(largest,len(w))
 if k>=280:continue
 for m in range(1<<n):
  C=sat(O,P,m);trials+=1
  if C is None:continue
  out=[]
  for e in range(n):
   d=m>>e&1
   for _,j in sorted(E[e]):
    i,_,p,s=B[j];out.extend(W[p,s,C[i],C[i],d,d][:-1])
   out.append(d)
  if len(out)!=len(w) or sum(x*b for x,b in zip(w,out))!=t:raise AssertionError((O,P,m))
  accepted+=1
print(dict(checked=checked,largest=largest,trials=trials,accepted=accepted))
def half(w):
 a=[0]
 for x in w:a += [s+x for s in a]
 return a
cases=positive=0
for O,P in [([0,1,2,3],{}),([0,3,2,1],{}),([0,1,2,3],{2:0}),
            ([0,1,2,3],{2:1}),([0,1,2,3,4,5],{}),([0,1,2,3,4,5],{2:0})]:
 B,E,t,w=planarize(O,P);assert len(w)<=30
 a=len(w)//2;D=Counter(half(w[:a]))
 z=sum(D[t-y] for y in half(w[a:]))
 assert z==sum(sat(O,P,m) is not None for m in range(1<<len(O)))
 cases+=1;positive+=z>0
print(dict(unprofiled=cases,positive=positive))
~~~

</details>
