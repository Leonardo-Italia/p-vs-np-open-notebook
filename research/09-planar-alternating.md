# Alternating Subset Sum with a planar column graph

The alternating single-cycle problem of [Note 01](01-alternating-target.md) remains NP-complete for decision and #P-complete under parsimonious reductions for counting when the **union of the numerical path and the selection cycle is planar**. The construction below replaces a crossing between a carry and a selection edge by a twelve-column block. It uses quadratic, rather than linear, column overhead. It is an executable proof draft, not an independently reviewed or fully formalized theorem. The seven local tables are [verified in Lean](#lean-coverage).

## The local crossover

Let \(p=(p_0,\ldots,p_{n-1})\) be the selection path through a block of \(n\) consecutive numerical columns. In selection order the two terminal selections and the \(n-1\) internal selections are \(q_0,\ldots,q_n\). For incoming and outgoing carry \(c,d\), respectively, the exact condition is
\[
 c+\sum_{j=0}^{n-1}(q_j+q_{j+1})2^{p_j}=U+2^n d .
\]
Here \(U\) is the alternating local target with least significant bit \(s\). The weighted equality characterizes the binary carry chain uniquely, using the [column and composition lemmas of Note 01](01-alternating-target.md#the-carry-equation). Write \(C_i,S_i,C_o,S_o\) for the numerical and selection input and output ports.

A transparent block accepts exactly the four boundary settings \((c,b,c,b)\) in port order \(C_i,S_i,C_o,S_o\), each with one extension. A pin additionally requires \(c=b_0\) for its specified carry \(b_0\), without restricting the selection. The following finite tables work. A pin's listed carry is for \(s=0\).

| Block | Selection order \(p\) | Carry required | Disk boundary order |
|---|---|---|---|
| even transparent | \(3,1,0,2,7,5,4,6\) | none | \(C_i,S_i,S_o,C_o\) |
| odd transparent | \(1,2,3,7,6,5,4,9,0,10,8\) | none | \(C_i,S_i,S_o,C_o\) |
| crossing | \(1,2,6,7,0,8,5,3,11,4,10,9\) | none | \(C_i,S_i,C_o,S_o\) |
| odd aligned pin | \(3,0,1,2,5,6,4\) | 0 | \(C_i,S_i,S_o,C_o\) |
| odd opposed pin | \(1,0,3,4,2,5,8,7,6\) | 1 | \(C_i,S_i,S_o,C_o\) |
| even aligned pin | \(1,3,2,4,0,5,6,9,8,7\) | 0 | \(C_i,S_i,S_o,C_o\) |
| even opposed pin | \(1,0,3,4,2,6,5,8,9,7\) | 1 | \(C_i,S_i,S_o,C_o\) |

For the crossing, \(s=0\) gives \(U=2730\); the only selection words, listed for \((c,b)=(0,0),(0,1),(1,0),(1,1)\), are
\[
 0000111010000,\quad 1100111000011,\quad
 0000100011110,\quad 1101101111011 .
\]
Checking all selection words against the weighted equation verifies absence of additional boundary settings. Complement every bit to get the opposite phase, since the total possible contribution at a column is two selection bits and one input carry. Reflecting a disk reverses its port order, and reversing the selection path exchanges \(S_i,S_o\) while leaving the signature unchanged. Thus either geometric orientation of the straight pairing is available.

For the disk check, augment each template's union of paths by a four-spoke wheel. Attach its four rim vertices to the associated ports by one edge each, and put the rim in the required order. The augmented graph is planar iff the block can be drawn in a disk with the given four external connections. For the reverse implication, the internals of the template are connected and lie in a single face of the embedded wheel after it is restricted to that subgraph. Only the rim face of the wheel touches all four rim vertices; each other face is triangular. Remove the hub to obtain the prescribed disk drawing. Shared edges of the two paths can be drawn as parallel edges in a narrow neighborhood, without altering the embedding condition. The checker below verifies embeddings and rotations. An arithmetic crossover does not give two vertex-disjoint opposite routes: alternating ports exclude that geometrically.

## Planarize an arbitrary input cycle

Start from \(N\ge3\) distinct columns with any target bits, a simple selection cycle, and optionally prescribed binary carries at some internal numerical boundaries. Draw the old column in the \(j\)-th selection position at \(x=j\); choose strictly increasing \(y\)-coordinates in numerical order. Connect consecutive numerical vertices by straight segments (a \(y\)-monotone path). Connect consecutive selection vertices by straight segments (an \(x\)-monotone path), and close it outside the enclosing rectangle, leaving the first vertex toward smaller \(x\) and the last toward larger \(x\). Each layer is individually embedded. Use rational perturbations with no three old points collinear, separating a shared edge into parallel curves within a sufficiently narrow tube. For example, choose each \(y\) from a disjoint interval in numerical order with more than \(\binom N2\) grid points, avoiding the ordinates of lines through pairs already chosen. This gives polynomial bit and construction bounds; separate shared edges locally without introducing any unrelated crossings. Every new intersection is an isolated crossing between one numerical and one selection edge, with at most \((N-1)^2\) such crossings.

Replace each intersection by a crossing block. Its columns appear consecutively in the numerical path, and the same block appears consecutively on the selection path when it reaches that crossing. Within an old numerical gap the numerical order is the order of its intersections along the numerical segment; within each selection edge use its own traversal order. The crossing block has even length, so it leaves the phase of the alternating string unchanged. No relationship between the two traversal orders is required.

At the beginning of each old internal numerical gap, place a straight block if needed for parity or to pin its carry. It fits in a sector near the old endpoint bounded by the outgoing numerical ray and an adjacent selector ray. Of the three other rays at that vertex only one is numerical, so at least one of the two neighbors is a selector. A disk in that sector cuts two short parallel segments with noninterleaved ports. Choose the numerical length odd if the old bits agree, even if they differ; if the old bits differ and no carry is specified, no straight block is needed. The phase \(s\) of the straight block is the complement of the preceding old bit; choose the appropriate aligned or opposed pin, or a transparent block of the requisite parity. Every crossing later in that gap starts in the phase of the next old target bit. Because all crossing blocks are even, reaching that next target bit still has the right phase.

If the first old target bit is one, add an odd straight prefix starting at zero along a short incoming numerical leaf at the first vertex. If that first vertex also needs a first-gap gadget, its two numerical rays can be matched to distinct adjacent selector rays in their circular order. This holds both when the two kinds of rays alternate and when the two numerical rays are consecutive. The two sectors can therefore be used independently. At the final vertex append a straight suffix starting with the complement of the final old bit: use the odd transparent block after zero and the even transparent block after one. The final target bit is then one. These endpoint operations preserve the required carry zero. The two most significant columns are not consecutive in the suffix's selection order, for either suffix and either traversal direction; thus the largest pair never occurs as a weight. The resulting even-width target is \(2(2^M-1)/3\), and every weight is at most \(2^{M-1}+2^{M-3}\), strictly smaller than the target for \(M\ge8\). The output cycle remains simple and all weights distinct.

Every old selection bit and every old carry is transmitted undisturbed through its chain of replacements. Chosen pins impose exactly the prescribed values, and every valid old setting has a unique internal completion in every disk. Conversely, contract each disk to its transmitted values and recover the original column equations and pins. The carry chain is unique for each numerical subset, so this is a bijection of subsets, not merely of feasible boundary states. The output needs no prescribed carries or auxiliary constraints. The overall width satisfies
\[
 M\le N+12(N-1)^2+11(N-1)+22 .
\]
Its explicit integers have polynomial total bit length. In particular, composing with Note 01 proves both hardness statements, including the usual membership bounds. This result is consistent with the separator upper bounds for planar instances: quadratic expansion does not turn a \(2^{O(\sqrt M)}\) bound into a subexponential bound in the original \(N\). Unlike [the treewidth-preserving construction](06-run-cutwidth.md#alternating-compilation-with-controlled-treewidth), the planar construction does not preserve the old graph as a minor in general.

## Lean coverage

[CrossoverBlocks](../lean/OpenNotebook/CrossoverBlocks.lean) states the block equation literally: `portSum p q` is $\sum_j(q_j+q_{j+1})2^{p_j}$, `alternatingTarget s n` is the alternating target with least significant bit $s$, and `blockCount p U c d l r` counts the internal words $q_1\ldots q_{n-1}$ accepted with terminals $q_0=l$, $q_n=r$. `portSum_eq` rewrites the sum as terminal and internal edge weights, and `subsetCount_eq` proves that the pruned recursion used for evaluation equals the exhaustive count.

- `evenTransparent_table`, `oddTransparent_table` and `planarCrossing_table` prove that in both phases exactly the settings $(c,b,c,b)$ are accepted, each with one completion.
- The four pin theorems prove the same with the additional condition that the carry is the listed value in phase $0$ and its complement in phase $1$.
- `planarCrossing_words` checks the four displayed selection words of the crossing, and `suffixes_top_not_adjacent` checks that the two highest columns of either suffix are not consecutive in its selection order. The bound $2^{M-1}+2^{M-3}<2(2^M-1)/3$ for even $M\ge6$ is `top_weight_lt_target` of [Note 10](10-bipartite-alternating.md#lean-coverage).

[BlockInsertion](../lean/OpenNotebook/BlockInsertion.lean) and [InsertionChains](../lean/OpenNotebook/InsertionChains.lean) prove the arithmetic step of the composition for inserted blocks. An instance is a list of selection edges $(u,v)$ of weight $2^u+2^v$ with a target $T$, and `solutionCount` counts its selections with sum $T$ ([Instances](../lean/OpenNotebook/Instances.lean)). `insertEdges g p a b rest` inserts the $n$ columns of a block at the numerical gap $g$, moves the old columns at or above $g$ up by $n$, and routes the selection edge $(a,b)$ through the path $p$. `insertTarget` places the local target $U$ between the low $g$ target bits and the rest.

- `insert_count`: suppose $p$ is a permutation of the block columns and $U<2^n$. Suppose the old endpoints below $g$ weigh less than $2^{g+1}$, and the block accepts exactly the settings $(c,b,c,b)$ whose carry $c$ is allowed, each with one completion. Then the inserted instance has as many solutions as the old instance has solutions whose binary carry across $g$ is allowed. The proof splits the sum at both ends of the block (`split_gap`, `core_count`).
- `transparent_insert` and `pin_insert` specialize this to the transparent blocks and the crossing, which preserve the count, and to the pins, which keep exactly the solutions whose carry across the gap is the listed value, complemented in phase $1$. `transparent_templates` and `pin_templates` prove the hypotheses for every template of this note and of [Note 11](11-planar-bipartite-alternating.md#lean-coverage).
- `insert_degree` proves that an insertion keeps every column an endpoint of at most two edges, and `lowTotal_le` that this bounds the endpoints below every gap. `chain_count` concludes that any sequence of transparent insertions, each at any edge and any gap, preserves the count.
- `insertTarget_bits` identifies the inserted target with the bit string of the low target bits, the block bits and the high target bits. `insert_alternating` proves that a block of even length whose first bit is the target bit at its position keeps an alternating target alternating. This is the phase argument for the crossing blocks.
- `triangle_insert_check` evaluates one small insertion directly, independently of the theorems.

[CarryTracking](../lean/OpenNotebook/CarryTracking.lean) combines the insertions with prescribed carries, as the planarization of an input with prescribed carries at some internal gaps requires.

- `insert_carry`: on every solution of the inserted instance the two terminal bits of the routed edge agree, and the carry across the image of any old gap equals the old carry. An old gap at or below the block keeps its position; a gap above it moves up by the block length.
- `insert_constrained` is the insertion theorem for the count with prescribed carries at any list of gaps, and `constrainedCount_perm` shows that reordering the edges changes no such count.
- `carryChain_count`: for any sequence of transparent insertions and pins, each at any edge and any gap, where each pin discharges the prescription at its gap, the count with the prescribed carries equals the plain count of the final instance. Degrees stay at most two. This covers the crossing blocks, the straight blocks at the beginning of the gaps and the endpoint blocks, whose gaps are $0$ and the top gap. `triangle_pin_chain` checks one pin step by direct evaluation.

Not formalized: the disk embeddings and the wheel criterion; the geometric planarization of the input cycle, with its crossing count and the choice of the insertions, which is what makes the output planar; the parity bookkeeping of the whole construction, beyond the phase lemma for single blocks; the width bound; the minimality search; and the size lower bound for crossing bundles.

## Verification

The arithmetic search enumerated path orders up to reversal, keeping distinct attachment vertices. For widths 4 through 11, it found 833 transparent paths before the embedding test (8, 3, 241, and 581 at widths 8 through 11). None has the crossing port order in a disk. Width 12 gives the explicit example above. This finite minimality check concerns the specified straight numerical interval with distinct attachment vertices and one selection path; the hardness proof needs only the positive certificate, not minimality.

The independent checker below exhausts both phases of all seven local tables, checks wheel planarity using [NetworkX's documented embedding test](https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.planarity.check_planarity.html), and verifies layouts on 360 instances up to 1,226 output columns. All 73 valid original assignments among 49,984 examined subsets in the small instances extended to exact integer sums. A separate meet-in-the-middle search on 16 unprofiled outputs of up to 34 columns independently recovered their exact old prescribed counts, including ten zero-count cases. The finite checks support, but do not replace, the composition argument.

<details>
<summary>Executable template and composition checks (Python 3 + NetworkX)</summary>

~~~python
from random import Random
from fractions import Fraction
from itertools import product
import networkx as nx
W8=(3,1,0,2,7,5,4,6)
W11=(1,2,3,7,6,5,4,9,0,10,8)
X12=(1,2,6,7,0,8,5,3,11,4,10,9)
P7=(3,0,1,2,5,6,4)
P9=(1,0,3,4,2,5,8,7,6)
P10a=(1,3,2,4,0,5,6,9,8,7)
P10b=(1,0,3,4,2,6,5,8,9,7)
W={}
def weighted_table(p,s):
 n=len(p); t=sum((s^(i%2))<<i for i in range(n)); out={}
 for q in product(range(2),repeat=n+1):
  z=sum((q[i]+q[i+1])<<j for i,j in enumerate(p))
  for c in range(2):
   d,u=divmod(z+c,1<<n)
   if u==t: out.setdefault((c,d,q[0],q[-1]),[]).append(q)
 return out
for p,b in [(W8,None),(W11,None),(X12,None),(P7,0),(P9,1),(P10a,0),(P10b,1)]:
 n=len(p); g=nx.Graph()
 g.add_edges_from(zip(range(n-1),range(1,n)))
 g.add_edges_from(zip(p,p[1:]))
 port=[0,p[0],n-1,p[-1]]
 rim=[n+i for i in ([0,1,2,3] if p==X12 else [0,1,3,2])]
 g.add_edges_from((n+i,x) for i,x in enumerate(port))
 g.add_edges_from(zip(rim,rim[1:]+rim[:1]))
 g.add_edges_from((n+4,x) for x in rim)
 ok,emb=nx.check_planarity(g); assert ok
 emb.check_structure()
 for s in range(2):
  rows=weighted_table(p,s)
  assert rows.keys()=={(c,c,l,l) for c in range(2) for l in range(2) if b is None or c==b^s}
  assert all(len(q)==1 for q in rows.values())
  W[p,s]={j:q[0] for j,q in rows.items()}
  W[p[::-1],s]={(c,d,b,a):q[0][::-1] for (c,d,a,b),q in rows.items()}
print("Seven exact planar templates; both phases checked.",flush=True)
def cross(A,B):return A[0]*B[1]-A[1]*B[0]
def sub(A,B):return (A[0]-B[0],A[1]-B[1])
rng=Random(967023)
def planarize(T,O,P):
 n=len(T); pos={v:i for i,v in enumerate(O)}; Q=[]
 for i in range(n):
  while True:
   p=(pos[i],(n*n+1)*i+rng.randrange(n*n+1))
   if all(cross(sub(u,v),sub(p,v)) for j,u in enumerate(Q) for v in Q[:j]): break
  Q.append(p)
 blocks=[]; gap=[[] for _ in range(n+1)]; edges=[[] for _ in range(n)]
 def put(i,e,u,v,p,s):
  k=len(blocks);blocks.append((i,e,p,s));gap[i].append((u,k));edges[e].append((v,k))
 for i in range(1,n):
  a,b=Q[i-1:i+1]
  for e in range(n-1):
   x,y=O[e:e+2]
   if len({x,y,i-1,i})!=4:continue
   c,d=Q[x],Q[y]; ab=sub(b,a); cd=sub(d,c); ac=sub(c,a); z=cross(ab,cd)
   if z:
    u=Fraction(cross(ac,cd),z);v=Fraction(cross(ac,ab),z)
    if 0<u<1 and 0<v<1:put(i,e,u,v,X12,T[i])
 # A noncrossing disk between the numeric successor and an adjacent selector
 # ray. Both planar selector orientations are available by reflection.
 import math
 for k in range(n+1):
  if k==0:
   if not T[0]:continue
   p=W11;s=0;i=0;direction=(0,-1)
  elif k==n:
   p=W8 if T[-1] else W11;s=1-T[-1];i=n-1;direction=(0,1)
  else:
   s=1-T[k-1];odd=T[k-1]==T[k];i=k-1;direction=sub(Q[k],Q[k-1])
   if k in P:p=(P7 if s==P[k] else P9) if odd else (P10a if s==P[k] else P10b)
   elif odd:p=W11
   else:continue
  j=pos[i]
  R={}
  for e,i2 in [((j-1)%n,O[(j-1)%n]),(j,O[(j+1)%n])]:
   D=sub(Q[i2],Q[i]) if e<n-1 else ((-1,0) if j==0 else (1,0))
   R[e]=(D,2 if e==(j-1)%n else -1)
  A=sub(Q[i-1],Q[i]) if i else (0,-1)
  B=sub(Q[i+1],Q[i]) if i+1<n else (0,1)
  vv=sorted([((math.atan2(D[1],D[0])+(1e-8 if z<0 else -1e-8))%(2*math.pi),e) for e,(D,z) in R.items()]+
            [(math.atan2(A[1],A[0])%(2*math.pi),-2),(math.atan2(B[1],B[0])%(2*math.pi),-1)])
  q=-2 if k==0 else -1
  ii=next(z for z,(_,e) in enumerate(vv) if e==q)
  cs=[vv[(ii+z)%4][1] for z in (-1,1)]
  cs=[e for e in cs if e>=0]
  if k==1 and T[0]:cs=[e for e in cs if e!=blocks[gap[0][0][1]][1]]
  e=cs[0];v=R[e][1]
  put(k,e,-1,v,p[::-1] if (v>0) != (k==0) else p,s)
 bits=[]; originals=[]; idx={}
 for k in range(n+1):
  for _,j in sorted(gap[k]):
   p,s=blocks[j][-2:];idx[j]=len(bits);bits.extend(s^(v%2) for v in range(len(p)))
  if k<n: originals.append(len(bits));bits.append(T[k])
 order=[]
 for e,x in enumerate(O):
  order.append(originals[x])
  for _,j in sorted(edges[e]):order.extend(idx[j]+v for v in blocks[j][-2])
 assert bits==[i%2 for i in range(len(bits))] and len(bits)%2==0
 assert sorted(order)==list(range(len(bits)))
 g=nx.Graph()
 g.add_edges_from(zip(range(len(bits)-1),range(1,len(bits))))
 g.add_edges_from(zip(order,order[1:]+order[:1]))
 assert nx.check_planarity(g)[0], (T,O,P)
 target=sum(b<<i for i,b in enumerate(bits));w=[(1<<a)+(1<<b) for a,b in zip(order,order[1:]+order[:1])]
 assert len(set(w))==len(bits) and all(x<target for x in w)
 return blocks,edges,target,w
checked=accepted=trials=largest=0
for k in range(360):
 n=3+rng.randrange(7) if k<320 else 10+rng.randrange(19)
 O=list(range(n));rng.shuffle(O);T=[rng.randrange(2) for _ in O];P={i:rng.randrange(2) for i in range(1,n) if rng.randrange(3)==0}
 B,E,t,w=planarize(T,O,P);checked+=1;largest=max(largest,len(w))
 if k>=320:continue
 for m in range(1<<n):
  slots=[(m>>i)&1 for i in range(n)]; deg=[0]*n
  for e,v in enumerate(O):deg[v]+=slots[e-1]+slots[e]
  c=0;C=[0];trials+=1
  for i in range(n):
   z=deg[i]+c-T[i]
   if z not in (0,2):break
   c=z//2;C.append(c)
   if i+1 in P and P[i+1]!=c:break
  else:
   if c:continue
   out=[]
   for e,d in enumerate(slots):
    for _,j in sorted(E[e]):
     i,_,p,s=B[j];out.extend(W[p,s][C[i],C[i],d,d][:-1])
    out.append(d)
   assert len(out)==len(w) and sum(x*b for x,b in zip(w,out))==t
   accepted+=1
print(dict(checked=checked,largest=largest,trials=trials,accepted=accepted))
def half(w):
 a=[0]
 for x in w:a += [s+x for s in a]
 return a
from collections import Counter
cases=zeros=biggest=0
for T in product(range(2),repeat=3):
 O=[0,1,2]
 for P in ({},{1:0},{1:1}):
  B,E,t,w=planarize(T,O,P)
  if len(w)>34:continue
  p0=sum(b<<i for i,b in enumerate(T));a=[3,6,5];old=0
  for bits in product(range(2),repeat=3):
   if sum(v*b for v,b in zip(a,bits))!=p0:continue
   if P and (bits[0]+bits[2]-T[0])//2!=P[1]:continue
   old+=1
  m=len(w)//2;D=Counter(half(w[:m]))
  new=sum(D[t-y] for y in half(w[m:]))
  assert old==new
  cases+=1; zeros+=not old;biggest=max(biggest,len(w))
print(dict(cases=cases,zeros=zeros,biggest=biggest))
~~~

</details>


## A size lower bound for crossing independent bundles

A single arithmetic crossover is possible. There is nevertheless a quadratic obstruction to treating a large batch of crossings as one transparent disk. This obstruction is about boundary information, not about demanding one disjoint route for each bit.

Consider a disk network with binary wires as edges, and degree-one port vertices on the boundary. All other vertices are columns with fixed target bits and the usual local carry equation. Each column may have ports or pins on its wires, but may not have extra local states beyond those of the column equation. Four disjoint boundary arcs occur in the order \(A_i,B_i,A_o,B_o\) around the disk. Put \(r\) distinct ports each on \(A_i,A_o\), and \(s\) each on \(B_i,B_o\). Suppose the support of the boundary relation is exactly
\[
  (a,b,a,b),\qquad a\in\{0,1\}^r,\quad b\in\{0,1\}^s ,
\]
using a fixed port order within each bundle (a known output permutation within a bundle does not change the result). Other ports, if any, are fixed. Extensions need not be unique. For \(r,s\ge1\) set \(u=\lceil r/2\rceil\) and \(v=\lceil s/2\rceil\). Then the network has **at least \(uv\) columns**, and the treewidth of its interior column graph is **at least \(\min(u,v)-1\)**.

**Separator capacity.** Fix \(b=0\) and choose a witness for each \(a\). Let \(Z\) be any vertex separator of \(A_i\) from \(A_o\), allowing deletion of port vertices themselves. Record the tuple of incident wire values at the vertices of \(Z\) in each witness. A column has at most four possible tuples: the three unit-weight bits must have parity equal to the fixed target bit, and they determine the outgoing carry. A port vertex has at most two tuples. So at most \(4^{|Z|}\) records are possible. If two distinct \(a,a'\) have the same record, take the connected components of the deletion graph that touch \(A_i\) from the first witness, and every other component from the second. Keep all incident bits at \(Z\) fixed. Each vertex sees the same tuple as in one original witness, so the resulting assignment satisfies every local constraint. No component crosses to \(A_o\). Ports deleted in \(Z\) have identical values in both witnesses, so the boundary is \(a,0,a',0\), a contradiction. Thus \(2^r\le4^{|Z|}\). The same proof with an edge separator gives the stronger edge-capacity bound of \(r\) wires, since each deleted wire supplies one bit. Interchanging the roles of the bundles gives the bounds \(\lceil s/2\rceil\) and \(s\) for the other pair.

**Intersecting linkages.** The set-to-set vertex form of [Menger's theorem](https://doi.org/10.4064/fm-10-1-96-115) now supplies \(u\) pairwise vertex-disjoint \(A_i\)-to-\(A_o\) paths and, separately, \(v\) pairwise vertex-disjoint \(B_i\)-to-\(B_o\) paths. This theorem concerns the underlying undirected graph; the paths need not carry individual logical bits. Every path from the first family intersects every path from the second, by the alternating cyclic order of their endpoints and the Jordan curve separation of a disk by the first arc. Any intersection is an interior column because ports are distinct leaves. A column is in at most one path per family, so different pairs need different columns.

**Treewidth.** Truncate the port leaves from those paths. The union of any first-family path and any second-family path is connected, and any two of these unions meet. In a tree decomposition, the bags meeting a connected vertex set form a subtree. The resulting subtrees are pairwise intersecting, hence have a common bag by the Helly property of subtrees of a tree. A bag with fewer than \(\min(u,v)\) vertices misses a path from each family, so it misses their union. This proves the claimed width bound.

For general planar networks assembled from arithmetic blocks, a rectangular \(r\)-by-\(s\) array of twelve-column crossing disks has the same signature with \(12rs\) columns. This shows tight order of growth **in the disk routing model**. It does not assert that the whole array is already a single physical numerical path and selection cycle, or rule out planar reductions that change the boundary partition, encode fewer independent signals, or do not preserve boundary witnesses. The distinction is analogous to the information bottleneck in [Thompson's VLSI area arguments](https://www.cs.auckland.ac.nz/~cthombor/Pubs/PhDexamThompson1979.pdf), but the bound here counts arithmetic columns, not geometric chip area.

**Checks.** Independently enumerated the local arithmetic table at both phases. Composed its tables by exhaustive wire assignments on 266 small arrays and phase patterns, testing 21,316,640 full assignments; each allowed boundary had exactly one completion and the others had none. Checked 128 vertex cuts by a unit vertex-capacity flow calculation on 64 arrays of expanded twelve-column blocks, through \(8\)-by-\(8\). The checks test the construction and capacity interpretation; the separator and intersection arguments above give the general lower bounds.

<details>
<summary>Executable array checks (JavaScript)</summary>

~~~js
const p=[1,2,6,7,0,8,5,3,11,4,10,9];
function table(start){
 const n=p.length,t=Array.from({length:n},(_,i)=>(start^(i&1))*(1<<i)).reduce((a,b)=>a+b),out=Array(16).fill(0);
 for(let m=0;m<2**(n+1);m++){
  let v=0;for(let i=0;i<n;i++)v+=((m>>i&1)+(m>>(i+1)&1))*(1<<p[i]);
  for(let c=0;c<2;c++)for(let d=0;d<2;d++)if(c+v===t+(d<<n))
   out[c+2*(m&1)+4*d+8*(m>>n)]++;
 }
 return out;
}
const T=[table(0),table(1)];
for(const t of T)for(let f=0;f<16;f++)if(t[f]!==Number((f&3)===(f>>2)))throw Error("bad arithmetic table");
function grid(r,s){
 const v=(i,j)=>i*s+j,cell=Array.from({length:r*s},()=>Array(4).fill(-1));
 const endpoints=[],L=[],R=[],U=[],D=[];
 let next=r*s;
 function edge(a,da,b,db){const e=endpoints.length;endpoints.push([a,b]);if(da>=0)cell[a][da]=e;if(db>=0)cell[b][db]=e;return e}
 for(let i=0;i<r;i++){L.push(edge(next++,-1,v(i,0),0));for(let j=1;j<s;j++)edge(v(i,j-1),2,v(i,j),0);R.push(edge(v(i,s-1),2,next++,-1))}
 for(let j=0;j<s;j++){U.push(edge(next++,-1,v(0,j),1));for(let i=1;i<r;i++)edge(v(i-1,j),3,v(i,j),1);D.push(edge(v(r-1,j),3,next++,-1))}
 return {endpoints,cell,L,R,U,D,r,s};
}
function brute(G,phase){
 const {cell,L,R,U,D,endpoints}=G;
 const left=L.concat(U),right=R.concat(D),out=new Uint16Array(2**(left.length+right.length));
 const decode=(M,E)=>E.reduce((z,e,k)=>z|((M>>e&1)<<k),0);
 for(let m=0;m<2**endpoints.length;m++){
  let c=1;for(let i=0;i<cell.length&&c;i++)c*=T[phase[i]][decode(m,cell[i])];
  if(c){const a=decode(m,left),b=decode(m,right);out[a+(b<<left.length)]+=c;}
 }
 for(let a=0;a<2**left.length;a++)for(let b=0;b<2**right.length;b++)
  if(out[a+(b<<left.length)]!==Number(a===b))throw Error("nontransparent grid");
 return 2**endpoints.length;
}
function physical(G){
 const {endpoints,cell,L,R,U,D}=G,n=cell.length,adj=[];
 for(let k=0;k<n;k++){
  const q=k*12;
  for(let i=1;i<12;i++){
   adj.push([q+i-1,q+i]);
   adj.push([q+p[i-1],q+p[i]]);
  }
 }
 const ports=Array(2*(G.r+G.s)).fill(-1);
 const pos=[0,p[0],11,p.at(-1)];
 function endpoint(v,e){
  if(v>=n){const a=12*n+v-n;ports[v-n]=a;return a}
  const d=cell[v].indexOf(e);if(d<0)throw Error("bad placement");
  return v*12+pos[d];
 }
 endpoints.forEach(([a,b],e)=>adj.push([endpoint(a,e),endpoint(b,e)]));
 const leaves=(E)=>E.map(e=>{const v=endpoints[e].find(x=>x>=n);return ports[v-n]});
 return {adj,n:12*n+ports.length,L:leaves(L),R:leaves(R),U:leaves(U),D:leaves(D)};
}
function vertexFlow({adj,n},left,right){
 const S=2*n,K=S+1,A=Array.from({length:K+1},()=>[]);
 function e(u,v,c){const x=[v,c,A[v].length],y=[u,0,A[u].length];A[u].push(x);A[v].push(y)}
 for(let i=0;i<n;i++)e(2*i,2*i+1,1);
 for(const [x,y] of adj){e(2*x+1,2*y,n);e(2*y+1,2*x,n);}
 for(const x of left)e(S,2*x,n);
 for(const x of right)e(2*x+1,K,n);
 let flow=0;
 for(;;){
  const Q=[S],pred=Array(K+1).fill(null);pred[S]=[-1,-1];
  for(const u of Q)A[u].forEach(([v,c],i)=>{if(c&&pred[v]===null){pred[v]=[u,i];Q.push(v)}});
  if(!pred[K])return flow;
  flow++;for(let v=K;v!==S;){const [u,i]=pred[v],x=A[u][i];x[1]--;A[v][x[2]][1]++;v=u;}
 }
}
let grids=0,bits=0,cuts=0;
for(let r=1;r<=8;r++)for(let s=1;s<=8;s++){
 const G=grid(r,s),P=physical(G);
 if(vertexFlow(P,P.L,P.R)!==r||vertexFlow(P,P.U,P.D)!==s)throw Error("unexpected physical cut");
 cuts+=2;
 if(G.endpoints.length<=17){
  for(let q=0;q<2**G.cell.length;q++){bits+=brute(G,G.cell.map((_,i)=>q>>i&1));grids++;}
 }
}
print({cuts,grids,bits});
~~~

</details>
