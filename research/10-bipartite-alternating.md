# Alternating Subset Sum with a bipartite column graph

The alternating single-cycle problem of [Note 01](01-alternating-target.md) stays NP-complete for decision and #P-complete for exact counting when the **union of the numerical path and the selection cycle is bipartite**. The reduction from cubic positive exact-one satisfiability is parsimonious and has linear column overhead. It does not impose planarity. The boundary tables and finite numerical tests below are executable. The three block tables, the consequences of the mod-three condition and the count preservation of every pin and swap insertion are [verified in Lean](#lean-coverage); the global construction (the core, the joining of the cycles and the assembly) is not yet formalized in Lean or independently reviewed.

## A bipartite core

Start with a cubic bipartite incidence graph of a positive exact-one formula, with \(m\) variable vertices and \(m\) clause vertices. The relation at a variable is ternary equality; at a clause it is exact-one. Decision is NP-hard even for planar cubic instances by [Moore and Robson](https://arxiv.org/abs/math/0003039); exact counting is #P-complete even there by [Cai and Fan, Theorem 2.1 and §2](https://arxiv.org/html/2303.16705#S2). We use their counting hardness with its stated reduction type; our map from the cubic count is parsimonious.

Find a perfect matching of the cubic incidence graph. It exists since the three edges per variable entering a neighbor set can be incident to at most three edges per clause, which proves Hall's condition. Pair each matched variable with its clause in consecutive numerical positions: the variable at an even column with target zero and its matched clause at the following odd column with target one. The matching edge becomes the intervening carry. The residual edges form an even 2-factor, possibly a collection of cycles; use them as selection edges.

For the moment require the carry between consecutive numerical pairs to be zero. At an even variable, the equation \(x+y+0=2d\) forces the two residual incidence bits \(x,y\) and matching bit \(d\) to coincide. At an odd clause the equation \(x'+y'+d=1\) requires exactly one true incidence. Thus the cubic assignments and the core solutions are in bijection. Each residual edge joins opposite numerical parities. The boundary carries before the first column and after the last column are already zero by the ordinary numerical problem.

## Two small blocks

Both blocks use twelve consecutive columns and local target \(2730=(101010101010)_2\), with the least significant bit zero. When a block has several selection paths, a local terminal edge contributes only its endpoint's bit within the block. The test for incoming carry \(c\), outgoing carry \(d\) and a choice of all local selection edges is
\[
 c+\sum_{\text{selected edges }e}\ \sum_{j\in e\text{ inside the block}}2^j
 =2730+4096d .
\]

- **Pin:** one path, in relative numerical order \((2,1,4,3,6,7,10,9,8,11,0,5)\) along selection. Its only accepted settings have \(c=d=0\) and equal terminal bits, each with a unique internal completion.
- **Swap:** two paths \(P=(2,1,4,3,10,9)\) and \(Q=(6,7,8,11,0,5)\). Write \((l_P,r_P)\) and \((l_Q,r_Q)\) for their terminal selection bits. Its only accepted settings have \(c=d=0\), \(l_P=r_Q\) and \(l_Q=r_P\), each with a unique internal completion.

In both blocks the paths alternate numerical parity, and each path goes from an even relative column to an odd one (or vice versa if traversed in reverse). The following checker independently evaluates all boundary settings and internal words. The swap has two **geometric** selection paths, but it transfers the two bits to the opposite paths. This distinction is what permits merging cycles.

## Eliminate the pins and join the cycles

Insert one pin block between each consecutive pair of core pairs in numerical order, replacing every required internal zero carry boundary by an ordinary block with that forced signature. In selection order insert each pin path into any one edge of the first cycle, orienting it so its first port lies on the opposite parity from the preceding old vertex. These are even-length insertions, so they do not change the parity of later numerical positions or constrain the old edge's bit.

While more than one selection cycle remains, cut one edge \(a\to a'\) in the accumulated selection cycle and one edge \(b\to b'\) in an untouched cycle, choosing both start vertices even and both end vertices odd in the traversal. Append a swap block at the high numerical end and insert its two paths in reverse selection order, from \(a\) to \(b'\) and from \(b\) to \(a'\). Each new path begins on an odd column and ends on an even column. This joins the two traversals into one cycle, and the swap table equates the bit at \(a\) with the bit at \(a'\), and the bit at \(b\) with the bit at \(b'\), exactly as before. Both numerical boundary carries of the new block are zero. Future merges can cut an updated edge at the same old even vertex; reversing the merges recovers every intermediate selection word uniquely.

Finally append one pin block numerically, subdividing any edge in the now single selection cycle with its path. This makes the top two numerical vertices nonadjacent in selection order: relative indices 10 and 11 are not consecutive in the final pin, and no new edge joins its two ends directly. The new even-width target is \(T_M=2(2^M-1)/3\), and every weight is at most \(2^{M-1}+2^{M-3}<T_M\). The final cycle has no repeated vertices and is simple. If the source allows parallel incidences, a residual 2-cycle is a component by itself, and merges subdivide at least one of its two old edges. For a sole 2-cycle the last pin does so. Thus there are never two identical output weights. Every weight joins opposite parities, including the edges attaching the blocks. The numerical path also joins opposite parities, proving bipartiteness.

For every satisfying assignment, fill the core and insert the unique local completions; no extra witness choices arise. For any numerical subset summing to the unprofiled target, its unique carry chain forces all the local tables. Contract the final pin and reverse the merges and intervening pins to recover the original matched core and assignment. This proves the claimed bijection. If the residual 2-factor has \(k\) cycles, the exact output width is
\[
 M=2m+12(m-1)+12(k-1)+12=14m+12(k-1)\le26m-12.
\]
The output integers have polynomial total bit length. Standard verification gives NP and #P membership. No planar embedding of the final column graph is asserted.

## What the mod-three condition permits

Because internal bipartite selection weights are divisible by 3, a one-path block with alternating relative parities satisfies the necessary congruence
\[
 c+(-1)^{p_0}l+(-1)^{p_{n-1}}r\equiv U+(-1)^n d\pmod3.
\]
If both bits are to be independently transmitted or inverted, this forces both to be preserved at even length, and both to be inverted at odd length. Indeed vary \(c\) holding \(l\) fixed, and then vary \(l\) holding \(c\) fixed. At even length the endpoint signs are opposite; at odd length they are equal. For an even preserved block starting with target zero this also forces \(n\equiv0\bmod6\): set all boundary bits to zero and reduce the alternating target modulo three. At odd length a concrete joint inverter is path \((2,5,6,1,8,3,0,7,4)\), length nine with the target starting at zero. Its exact table, not just its modular feasibility, is checked below. A simple parity restriction on the earlier wiring therefore does not suffice to obtain this reduction; the two-path swap is what changes the selection connectivity.

## Lean coverage

[BipartiteBlocks](../lean/OpenNotebook/BipartiteBlocks.lean) models a block as a list of internal selection bits, one per internal edge of each path, and terminal bits that contribute only their endpoint inside the block. Each internal edge $\{u,w\}$ contributes $2^u+2^w$, and the test is $c+\sum=U+2^nd$ with the alternating target $U$ of the block.

- `pin_table`, `swap_table` and `inverter_table` check the three signatures over all boundary settings: each accepted setting has exactly one internal completion, and the accepted settings are those stated above. `localTarget_twelve` and `localTarget_nine` give the targets $2730$ and $170$, and `blocks_alternate` checks that the four paths alternate numerical parity.
- `block_congruence` proves the displayed congruence for any path alternating in parity, with $2^j\bmod3$ in place of $(-1)^j$. `transmission_forced` proves that if every carry and every terminal bit is transmitted with a fixed inversion pattern, both are preserved at even length and both are inverted at odd length. `preserved_length` proves $n\equiv0\pmod6$ for an even block accepting the all-zero boundary setting.
- `localTarget_even` proves $T_M=2(2^M-1)/3$ for even $M$, `top_weight_lt_target` proves $2^{M-1}+2^{M-3}<T_M$ for even $M\ge6$, and `output_width` checks the width formula and the bound $26m-12$ when the number of residual cycles satisfies $1\le k\le m$.

- `note10_pin_insert` ([InsertionChains](../lean/OpenNotebook/InsertionChains.lean)) applies the insertion theorem of [Note 09](09-planar-alternating.md#lean-coverage) to the pin: inserting it at a numerical gap and into one selection edge keeps exactly the old solutions with zero carry across that gap. `pinPath_block` restates the pin table in the block model of that theorem.

[TwoPathInsertion](../lean/OpenNotebook/TwoPathInsertion.lean) proves the counting part of the pin and swap insertions.

- `two_count` is the insertion theorem for a block with two selection paths \(P\) and \(Q\) at one numerical gap. It cuts two selection edges \((a,a')\) and \((b,b')\) and routes \(P\) from \(a\) to \(b'\) and \(Q\) from \(b\) to \(a'\), as in the merge step above. If the block accepts exactly the settings with \(d=c\), \(r_Q=l_P\), \(r_P=l_Q\) and an allowed carry, each with one completion, the inserted instance has as many solutions as the old instance has solutions with an allowed carry across the gap. `two_carry` and `two_constrained` prove that the carries across the other gaps survive, so the theorem also holds with carries prescribed at any list of gaps, and `two_degree` proves that selection degrees stay at most two.
- `swap_twoCount` checks the swap table in this model in both phases: the carry is zero in phase zero, and the swap exchanges the terminal bits as stated. `pinPath_pin` does the same for the pin.
- `swapChain_count` composes any sequence of transparent insertions, pins and swaps, each at any gap and on any edges. The count with the carries prescribed by the pins and swaps equals the plain count of the final instance. `top_carry_free` proves that when the block is appended above every column, as the merges and the final pin are, the prescribed zero carry is automatic; `note10_swap_top` is the resulting merge step, which preserves the count. `two_triangles_chain` runs the pipeline on two triangles: a pin between them, then a swap at the top.

Not formalized: the bipartite core and its perfect matching; that each merge joins two selection cycles into one, and the orientation and parity conditions of the merges; the assembly of the whole reduction from the cubic formula; the simplicity and distinctness of the output weights; and the hardness and membership claims. Lean proves equality of counts, not an explicit bijection.

## Checks

Exhausted the three local signatures (pin, swap and odd inverter). Verified 600 cubic bipartite incidence graphs given by three perfect matchings, including 490 with more than one residual cycle, and enumerated 439,094 candidate source assignments. Checked all 61 satisfying assignments as actual exact integer sums, with outputs up to 300 columns. In seven small instances an independent unrestricted numerical meet-in-the-middle count on the final weights matched the source count, including zero and positive counts and instances with parallel incidences. These checks do not replace the table composition proof.

<details>
<summary>Executable arithmetic and reduction checks (JavaScript)</summary>

~~~js
const P=[2,1,4,3,6,7,10,9,8,11,0,5];
const Q=[[2,1,4,3,10,9],[6,7,8,11,0,5]];
const R=[2,5,6,1,8,3,0,7,4];
function table(paths){
 const n=paths.flat().length,edges=[];
 for(const a of paths){edges.push([a[0]],...a.slice(1).map((x,i)=>[a[i],x]),[a.at(-1)]);}
 const masks=2**edges.length,rows=new Map();
 for(let w=0;w<masks;w++){
  let v=0,key=0,q=0;
  edges.forEach((xs,i)=>{
   const b=w>>i&1;if(b)v+=xs.reduce((s,j)=>s+(1<<j),0);
   if(xs.length===1){key|=b<<q;q++;}
  });
  const t=Array.from({length:n},(_,i)=>(i&1)<<i).reduce((a,b)=>a+b);
  for(let c=0;c<2;c++)for(let d=0;d<2;d++)if(c+v===t+(d<<n)){
   const idx=key+(c<<q)+(d<<(q+1));if(!rows.has(idx))rows.set(idx,[]);
   rows.get(idx).push(w);
  }
 }
 return rows;
}
const Pin=table([P]),Swap=table(Q),Inv=table([R]);
function signature(t,keys){
 if(t.size!==keys.length||keys.some(k=>t.get(k)?.length!==1))throw Error("bad signature");
}
signature(Pin,[0,3]);signature(Swap,[0,9,6,15]);
// low bits l,r,c,d; d=1-c and r=1-l.
signature(Inv,[10,9,6,5]);
function compile(M,A,B){
 const n=M.length,old=[],clauses=[],next=[],maps=[];let N=0;
 function set(a,b,f){next[a]=b;maps[a]=f;}
 function alloc(k){const a=N;N+=k;return a;}
 function putPath(path,o,start,end,word){
  const chain=[start,...path.slice().reverse().map(x=>o+x),end];
  for(let i=1;i<chain.length;i++){
   const j=chain.length-1-i; // read local edge bits in reversed order
   set(chain[i-1],chain[i],X=>word(X)>>j&1);
  }
 }
 const pins=[];
 for(let i=0;i<n;i++){
  old[i]=alloc(1);clauses[M[i]]=alloc(1);
  if(i+1<n)pins.push(alloc(12));
 }
 for(let i=0;i<n;i++){
  set(old[i],clauses[A[i]],x=>x[i]);
  set(clauses[B[i]],old[i],x=>x[i]);
 }
 const roots=[],seen=new Set();
 for(const start of old)if(!seen.has(start)){
  roots.push(start);
  for(let v=start;!seen.has(v);v=next[v])seen.add(v);
 }
 function splitPin(start,o){
  const end=next[start],f=maps[start];
  putPath(P,o,start,end,X=>Pin.get(3*f(X))[0]);
 }
 for(const o of pins)splitPin(roots[0],o);
 for(const other of roots.slice(1)){
  const a=roots[0],b=other,r1=next[a],r2=next[b], f=maps[a],g=maps[b],o=alloc(12);
  const W=X=>Swap.get(6*f(X)+9*g(X))[0];
  // Reverse both local paths. First original input corresponds to local r1.
  putPath(Q[0],o,a,r2,X=>W(X)&127);
  putPath(Q[1],o,b,r1,X=>W(X)>>7);
 }
 splitPin(roots[0],alloc(12));
 const cyc=[],S=new Set();
 for(let x=0;!S.has(x);x=next[x]){cyc.push(x);S.add(x);}
 if(cyc.length!==N||N!==14*n+12*(roots.length-1)||N>26*n-12)throw Error("physical cycle");
 const target=(2n*((1n<<BigInt(N))-1n))/3n;
 const weights=cyc.map(a=>{
  const b=next[a];
  if((a&1)===(b&1))throw Error("not bipartite");
  return (1n<<BigInt(a))+(1n<<BigInt(b));
 });
 if(new Set(weights).size!==N||weights.some(w=>w>=target))throw Error("weight restrictions");
 return {cyc,weights,target,roots:roots.length,maps,N};
}
function original(A,B,C){
 const J=Array.from({length:A.length},()=>[]);
 for(const M of [A,B,C])M.forEach((c,i)=>J[c].push(i));
 const sat=[];
 for(let z=0;z<2**A.length;z++){
  const x=A.map((_,i)=>z>>i&1);
  if(J.every(L=>L.reduce((s,i)=>s+x[i],0)===1))sat.push(x);
 }
 return sat;
}
function exactSmall({weights,target}){
 const w=weights.map(Number),t=Number(target),k=Math.floor(w.length/2);
 if(w.length>42)throw Error("too big");
 function sums(xs){
  const out=new Float64Array(2**xs.length);
  for(let i=0;i<xs.length;i++)for(let j=0;j<2**i;j++)out[(1<<i)+j]=out[j]+xs[i];
  return out.sort();
 }
 const a=sums(w.slice(0,k)),b=sums(w.slice(k));let i=0,j=b.length-1,count=0;
 while(i<a.length&&j>=0){
  if(a[i]+b[j]<t){i++;continue;}if(a[i]+b[j]>t){j--;continue;}
  let x=i+1,y=j-1;while(x<a.length&&a[x]===a[i])x++;while(y>=0&&b[y]===b[j])y--;
  count+=(x-i)*(j-y);i=x;j=y;
 }
 return count;
}
let seed=80764213;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
function perm(n){const p=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){const j=rand(i+1);[p[i],p[j]]=[p[j],p[i]];}return p;}
let graphs=0,assignments=0,solutions=0,positive=0,multi=0,maxWidth=0,large=0;
for(let k=0;k<600;k++){
 const n=1+rand(12),A=perm(n),B=perm(n),C=k%3?perm(n):B.slice();
 const L=compile(A,B,C),s=original(A,B,C);
 graphs++;assignments+=2**n;positive+=Number(s.length>0);multi+=Number(L.roots>1);maxWidth=Math.max(maxWidth,L.N);
 for(const x of s){
  const z=L.cyc.reduce((t,v,j)=>t+(L.maps[v](x)?L.weights[j]:0n),0n);
  if(z!==L.target)throw Error("lift mismatch");
  solutions++;
 }
}
for(const [A,B,C] of [
 [[0],[0],[0]],
 [[0,1],[0,1],[0,1]],
 [[0,1],[0,1],[1,0]],
 [[0,1],[1,0],[1,0]],
 [[0,1,2],[1,2,0],[2,0,1]],
 [[0,1,2],[1,2,0],[0,1,2]],
 [[2,0,1],[0,1,2],[1,2,0]],
]){
 const L=compile(A,B,C);
 if(exactSmall(L)!==original(A,B,C).length)throw Error("unprofiled count");
 large++;
}
print({graphs,assignments,solutions,positive,multi,maxWidth,unprofiledExact:large});
~~~

</details>
