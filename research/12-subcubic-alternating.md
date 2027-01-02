# Alternating Subset Sum with at most three neighbors per column

The alternating single-cycle problem remains **NP-complete for decision and #P-complete for exact counting even when its simple column graph is simultaneously planar, bipartite, and of maximum degree three**. The map below is parsimonious. It expands an alternating input of width \(N\) to \(7N-6\) columns, so the [conditional square-root exponent bound](11-planar-bipartite-alternating.md#a-conditional-square-root-running-time-boundary) also survives. Neither this bound nor the hardness result settles P vs NP.

The degree is in the **simple union** of the numerical path and the selection cycle. When both use the same pair of columns, the graph has one edge between those columns, but the arithmetic still uses **two distinct bits**: a carry and a selection bit. This distinction is essential to the construction.

## A seven-column replacement

At a column with target bit \(t\), incoming and outgoing carries \(c,d\), and incident selection bits \(l,r\), the local equation is
\[
 c+l+r=t+2d.
\]
Replace the column by seven consecutive columns with alternating bits starting and ending at \(t\). Let the selection path through them use numerical order. Its six internal choice bits form the binary word \(W\in\{0,\dots,63\}\), from the lowest to highest link. Each internal selection edge from \(j\) to \(j+1\) contributes \(3\cdot 2^j\) when selected. The two terminal choices contribute \(l+64r\). Thus the block equation is
\[
 c+l+3W+64r=U_t+128d,\qquad U_0=42,\quad U_1=85.
\]

For \(t=0\), reduction modulo three gives \(c+d+l+r\equiv0\pmod3\). All-zero boundaries give \(W=14\). Among the four boundary settings summing to three, \(d=0\) gives a negative \(W\) and fails. In the three settings with \(d=1\), \(W=56\) when \(r=0\) and \(W=35\) when \(r=1\). These are exactly the four settings of the original column equation, each with a unique continuation. Complementing the four boundary bits and the six internal choices changes \(U_0\) into \(127-U_0=85\), so the assertion holds for \(t=1\) as well. The intermediate carries are unique: starting from \(c\), the usual binary recurrence determines each bit, and none can exceed one because each column sees at most two choice bits and one input carry. The traversal of the new selection path may be reversed, since the original equation is symmetric in the two selector terminals.

## Compose without losing the previous restrictions

Keep the highest old column unchanged and replace each other column by one block, in numerical order. In the selection cycle replace each old vertex by its corresponding selection path, in either orientation, and connect the paths in the old cyclic order. At a block endpoint there is one shared internal neighbor and at most one external neighbor of each kind; interior block columns have degree two. The unchanged highest column has degree at most three. The new selection cycle is simple, and every valid old subset extends uniquely by the local signature. Conversely, restricting a new subset to the old selection links recovers its old carries and equations from the block boundary values. The map is parsimonious.

Seven is odd, and both endpoints of each selection path have the same numerical parity as their old column, regardless of orientation. Thus the enlarged target is alternating, and bipartiteness, when present, is preserved. The top two new columns are not consecutive in the selection cycle: if they were, the top two old columns would already have been consecutive there. The latter is excluded because selecting their pair alone would exceed the original alternating target, whose top bits are \(10\). Consequently all the enlarged weights are still strictly below the target, and are distinct because the new cycle is simple. The width is \(M=7N-6\).

For planarity, take a plane drawing of the input union and regard coincident numerical and selection edges as parallel arcs in narrow strips, with disjoint interiors. At an interior old vertex call the two numerical ports \(C_i,C_o\) and the two selection ports \(S_1,S_2\). The port \(C_i\) is adjacent to at least one selector port in the cyclic order. Pair it with that port; the two remaining ports are also consecutive. Split the old vertex inside its disk into two vertices joined by an arc, carrying one consecutive pair each. Subdivide that arc into the seven-column path. Assign the selector orientation according to which port was paired with \(C_i\). At the numerical bottom there are only three ports; the same reasoning works by including an unused numerical input port. The top vertex is left alone. There is no new intersection. This is the ordinary local topological operation of redistributing consecutive incident arcs; the additional requirement here is that the **arithmetic** relation stay the same. Contracting each seven-column path recovers the input simple graph as a minor.

Compose with [Note 11](11-planar-bipartite-alternating.md) for the stated decision and counting hardness. The bit lengths remain polynomial, membership is unchanged, and the linear blowup preserves the conditional ETH lower bound in the width exponent. The separator upper bound still applies. Maximum simple degree two does not give a nontrivial neighboring case under the strict weight convention: the selection cycle would exhaust the graph, and would have to contain the forbidden highest pair along with the numerical path.

## Lean coverage

[SubcubicBlock](../lean/OpenNotebook/SubcubicBlock.lean) proves that the equation \(c+l+3W+64r=U_t+128d\) has a solution \(W<64\) exactly when \(c+l+r=t+2d\), and then exactly one (`sevenBlock_signature`), with the words \(14,56,35\) of the text (`sevenBlock_words`). `sevenBlock_blockCount` proves the same signature in the path model of [Note 09](09-planar-alternating.md#lean-coverage), where `sevenBlock_weights` gives the link weights \(3\cdot2^j\) and `sevenTarget_eq` the targets \(42,85\). `subcubic_width` is the count \(7N-6\), and `top_pair_exceeds_target` proves that the two highest columns of an even-width alternating target weigh more than the target.

[LocalMinima](../lean/OpenNotebook/LocalMinima.lean) verifies the section [Count by the number of numerical local minima](#count-by-the-number-of-numerical-local-minima-on-the-selector-cycle). `solutions_le_pow` proves that a single selector cycle through \(N\ge2\) columns with \(k\) local minima has at most \(2^k\) representing subsets for every \(N\)-bit target. Its core, `scan_determines`, is the scan in increasing numerical order: two solutions that agree on the edge leaving every local minimum agree on every edge. `sharp_family` checks for \(r=2,3\) that the sharp family has \(r\) local minima, alternates parity around the cycle and has exactly \(2^r\) solutions, and `sharp_block_weights` checks the block weights \(24,9,3,6,36\). [SharpFamily](../lean/OpenNotebook/SharpFamily.lean) proves the same for every \(r\). `sharp_minima` counts exactly \(r\) local minima and `sharp_alternates` checks the parity alternation, including the closing edge. `sharpSel_sum` proves that every independent choice of the four first or the two last interior edges in each block, with the edges between blocks unselected, sums to the alternating \(6r\)-bit target. `sharp_count` combines this with `solutions_le_pow` and proves that there are exactly \(2^r\) solutions for every \(r\ge1\). `sharp_weights` proves that for \(r\ge2\) the edge weights are distinct and below the target. It uses the note's argument: the highest column \(6r-1\) has the neighbors \(6r-4\) and \(4\).

[ColumnReplacement](../lean/OpenNotebook/ColumnReplacement.lean) proves the counting part of the composition, in the edge model of [Note 09](09-planar-alternating.md#lean-coverage), in which each selection edge \((a,b)\) weighs \(2^a+2^b\). `substitute_count` replaces a column \(u\) with target bit \(t\), met by exactly two selection edges \((u,v)\) and \((u,w)\), by a block path whose boundary table is the column equation \(c+l+r=t+2d\), with one completion for each accepted setting. The edge to \(w\) attaches at the first block column and the edge to \(v\) at the last, so both orientations are covered by exchanging \(v\) and \(w\). The columns above \(u\) move up and the bit \(t\) of the target is replaced by the block target. The theorem says that the replacement preserves the number of solutions. It assumes that the sum of endpoint contributions strictly below column \(u\) is less than \(2^{u+1}\), a condition that holds whenever every column has selection degree at most two (`lowTotal_lt` of [BlockInsertion](../lean/OpenNotebook/BlockInsertion.lean)). `seven_substitute` applies it to the seven-column block through `sevenBlock_blockCount`. `substitute_degree` proves that the replacement keeps every selection degree at most two. The rule `ReplaceChain.reorient` puts a chosen endpoint first on each incident edge. This preserves the weights and endpoint multiset by `faceAt_count` and `faceAt_endpoints`. The theorem `replaceChain_count` preserves the count along chains of these steps, seven-column replacements and transparent insertions.

[OrderedReplacement](../lean/OpenNotebook/OrderedReplacement.lean) proves that a chain exists in numerical order. Each column to be replaced must have degree two and no loop. The lemma `faceAt_pair` brings its two edges to the front with the column first on both. The lemma `ready_shift` preserves the condition for each higher column as it moves from \(x\) to \(x+6\). The relation `InOrder` records the number of replacements and advances the current position by seven. For an input of selection degree at most two, `note12_inOrder` proves existence under the stated local conditions for the first \(N-1\) columns and preservation of the solution count and degree bound for every such sequence.

On the six-cycle \(0,1,4,3,2,5,0\) with target \(42\), replacing column 0 leaves edges \((6,7)\) and \((7,10)\) at the next column. The theorem `permutation_insufficient` shows why a list permutation alone cannot present both edges with 7 first. The test `adjacent_replacements` verifies the two successive replacements and the single solution at the new target \(174762\).

[SubcubicCycle](../lean/OpenNotebook/SubcubicCycle.lean) proves the structural claims of the composition in the cyclic-order model of `cyclicEdges` and `cyclicWeights`. The cycle `expand top o order`, with `top` \(=N-1\), replaces each old column \(u<N-1\) by the path \(7u,\ldots,7u+6\) in the orientation `o u`, keeps the top column as \(7(N-1)\), and joins the paths in the old cyclic order. Let the old cycle pass once through the columns \(0,\ldots,N-1\) with \(N\ge2\), and let its weights lie below the alternating target of width \(N\), binary \(1010\ldots\) (`altTarget`). For every choice of orientations, `expand_perm` proves that the new cycle passes once through the \(7N-6\) new columns. `expand_degree` proves that every column has at most three neighbors in the simple union of the numerical path and the new cycle. `expand_bipartite` proves that bipartiteness is preserved in its parity form: if every old cycle edge joins columns of opposite parity, so does every new one. `old_top_pair` proves that the two highest old columns are not consecutive in the old cycle, because their pair would exceed the target, and `expand_top_pair` that the two highest new columns are not consecutive in the new cycle. `expand_weights` proves that the new weights are distinct and below the alternating target of width \(7N-6\). For the target, `enlarged_alternates` proves that the enlarged target alternates whenever the old one does; each block carries seven alternating bits starting and ending at \(t\). `enlarged_target` proves that for the alternating old target the enlarged target is the alternating target of the new width. `subcubic_promises` collects these statements, and `six_cycle_promises` applies them to the six-cycle below.

Not formalized: the explicit bijection (Lean proves equality of the counts), the identification of the cycle produced by the replacement chain of `note12_inOrder` with `expand` (the counting theorems and `SubcubicCycle` use different models), planarity, the equivalence between bipartiteness of the simple union and the parity form, the conditional running-time consequence, the running time and space of the scan, and all other later sections of this note.

## Checks

The independent arithmetic checker enumerates both phases, all sixteen boundary settings, and all sixty-four choices each. It checks all six cyclic orders with four labeled ports, the structural restrictions on 252 valid random inputs (121 bipartite, up to 1,240 output columns), 317,760 old subsets, and all 176 exact integer lifts. On seven small outputs a separate, unrestricted meet-in-the-middle count agrees with the old count, including four positive cases. The disk argument, not the numerical tests, establishes planarity.

<details>
<summary>Executable checker (JavaScript)</summary>

~~~js
const assert=(x,m)=>{if(!x)throw Error(m)};
const T=n=>Array.from({length:n},(_,i)=>BigInt(i&1)<<BigInt(i)).reduce((a,b)=>a+b,0n);
const pow=i=>1n<<BigInt(i);
const ranges=n=>Array.from({length:n},(_,i)=>i);
const masks=n=>ranges(2**n);
const pack=(c,d,l,r)=>c+2*d+4*l+8*r;
const lookup=[];
for(let t=0;t<2;t++){
 const U=t?85:42,rows=new Map();
 for(let c=0;c<2;c++)for(let d=0;d<2;d++)for(let l=0;l<2;l++)for(let r=0;r<2;r++){
  const k=pack(c,d,l,r),a=[];
  for(const z of masks(6))if(c+l+3*z+64*r===U+128*d)a.push(z);
  assert(a.length===Number(c+l+r===t+2*d),"local signature");
  if(a.length)rows.set(k,a[0]);
 }
 lookup.push(rows);
}
let rotations=0;
for(const a of ["IdLoRo","IdRoLo","ILodRo","ILoRod","IRodLo","IRoLod"]){
 const order=a.match(/I|d|Lo|Ro/g);
 const next=order[1]!=="d"?order[1]:order[3];
 const rest=next==="Lo"?"Ro":"Lo";
 const u=order.indexOf("d"),v=order.indexOf(rest);
 assert(Math.abs(u-v)===1||Math.abs(u-v)===3,"remaining ports consecutive");
 rotations++;
}
function weights(p){return p.map((a,i)=>pow(a)+pow(p[(i+1)%p.length]));}
function degree(p){
 const n=p.length,g=Array.from({length:n},()=>new Set());
 const link=(u,v)=>{g[u].add(v);g[v].add(u);};
 for(let i=1;i<n;i++)link(i-1,i);
 p.forEach((v,i)=>link(v,p[(i+1)%n]));
 return Math.max(...g.map(x=>x.size));
}
function compile(p,rev){
 const n=p.length,q=p.flatMap(i=>i===n-1?[7*i]:ranges(7).map(j=>7*i+(rev[i]?6-j:j)));
 const M=q.length,w=weights(q);
 assert(M===7*n-6&&new Set(q).size===M&&degree(q)<=3,"subcubic structure");
 assert(new Set(w).size===M&&w.every(x=>x<T(M)),"distinct small weights");
 assert(!p.every((a,j)=>(a^p[(j+1)%n])&1)||q.every((a,j)=>(a^q[(j+1)%M])&1),"parity");
 return {q,M,w,t:T(M)};
}
function carries(p,s){
 const n=p.length,deg=Array(n).fill(0);
 p.forEach((i,j)=>{deg[i]+=s[j];deg[p[(j+1)%n]]+=s[j];});
 const C=[0];
 for(let i=0;i<n;i++){
  const x=C[i]+deg[i]-(i&1);
  if(x!==0&&x!==2)return null;C.push(x/2);
 }
 return C[n]===0?C:null;
}
function lift(p,rev,s,C,w){
 const n=p.length,ww=[];
 p.forEach((i,j)=>{
  if(i!==n-1){
   const l=s[(j+n-1)%n],r=s[j],k=pack(C[i],C[i+1],rev[i]?r:l,rev[i]?l:r);
   const v=lookup[i&1].get(k);
   assert(v!==undefined,"lift exists");
   for(let j=0;j<6;j++)ww.push((v>>(rev[i]?5-j:j))&1);
  }
  ww.push(s[j]);
 });
 assert(ww.length===w.length,"witness length");
 return ww.reduce((a,b,i)=>a+BigInt(b)*w[i],0n);
}
function mitm(w,t){
 const sums=a=>{let b=[0];for(const x of a)b=b.concat(b.map(y=>y+Number(x)));return b;};
 const h=w.length>>1,A=sums(w.slice(0,h)),B=sums(w.slice(h)),M=new Map();
 for(const x of A)M.set(x,(M.get(x)??0)+1);
 return B.reduce((s,x)=>s+(M.get(Number(t)-x)??0),0);
}
let seed=193711327;
const random=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%k;};
function shuffle(x){for(let i=x.length-1;i>0;i--){let j=random(i+1);[x[i],x[j]]=[x[j],x[i]];}return x;}
let checked=0,bip=0,trials=0,lifts=0,exact=0,positive=0,maxWidth=0;
for(let k=0;k<520;k++){
 const n=k<12?4:k<22?6:2*(2+random(k<480?5:90));
 const p=k%2?shuffle(ranges(n)):shuffle(ranges(n/2).map(i=>2*i)).flatMap(a=>[a,0]);
 if(k%2===0){const od=shuffle(ranges(n/2).map(i=>2*i+1));for(let i=0;i<od.length;i++)p[2*i+1]=od[i];}
 if(weights(p).some(x=>x>=T(n)))continue;
 const rev=ranges(n).map(()=>random(2)),{M,w,t}=compile(p,rev);
 checked++;bip+=Number(p.every((a,i)=>(a^p[(i+1)%n])&1));maxWidth=Math.max(maxWidth,M);
 if(n>12)continue;
 let a=0;
 for(const z of masks(n)){
  trials++;const s=ranges(n).map(i=>z>>i&1),C=carries(p,s);
  const old=weights(p).reduce((a,v,i)=>a+v*BigInt(s[i]),0n);
  assert(Boolean(C)===(old===T(n)),"old arithmetic");
  if(!C)continue;
  assert(lift(p,rev,s,C,w)===t,"integer lift");lifts++;a++;
 }
 if(k<22){assert(mitm(w,t)===a,"unrestricted exact count");exact++;positive+=Number(a>0);}
}
console.log({rotations,checked,bip,trials,lifts,exact,positive,maxWidth});
~~~

</details>


## When shared edges form a matching

Require bipartiteness, maximum simple degree three, and assume the common edges of the numerical path and the selection cycle form a matching. The degree-three hardness construction above does not satisfy this last requirement. In this more restricted class, an exact prefix formulation gives deterministic decision and counting in \(O^*(2^{N/3})\) time and polynomial working space, where \(O^*\) suppresses polynomial factors. This algorithm alone does not classify the class; see the [hardness proof](#hardness-when-the-common-edges-form-a-matching) below. If the graph is also planar, the separator algorithm in Note 11 is asymptotically better.

Every interior numerical vertex needs at least one incident common edge, since otherwise it has four distinct neighbors. A matching of the numerical path covering all interior vertices is a tiling by consecutive pairs, with any unpaired positions confined to the two endpoints. With even \(N\) it either covers both endpoints or neither. Covering both forces the two highest columns to be paired, giving a forbidden weight larger than the alternating target. Thus there are two singletons \(0,N-1\) and \(m=(N-2)/2\) common pairs \((1,2),(3,4),\ldots,(N-3,N-2)\).

Split the selection cycle at the two singletons into two paths, each directed from \(0\) to \(N-1\). On either path each pair is traversed from its low position to its high position. In fact the path starts at an even singleton and each selection edge must cross parity, so it first enters the odd low endpoint of a pair and then exits its even high endpoint; repeat. A direct singleton-to-singleton edge gives an empty chain of pairs and is allowed.

Write \(a,b\) for the selection inputs and outputs of a pair and \(c,d\) for its numerical carries. Its phase is \(1,0\). With internal choice \(x\) and carry \(e\), its column equations are
\[
 a+x+c=1+2e,\qquad x+b+e=2d.
\]
There are only four solutions on the boundary, one for each \((a,c)\). Their outputs are \(b=\operatorname{NOR}(a,c)\), \(d=1\mathbin{\oplus}a\mathbin{\oplus}c\), and \(x=d\). Equivalently, for binary \(a,b,c,d\) the relation is exactly
\[
 d-c=a+2b-1.
\]
To see the reverse implication, check \((a,b)=(0,0),(0,1),(1,0),(1,1)\): the first forces the carry to go from one to zero, the second from zero to one, the third keeps it unchanged, and the last is impossible. Thus if the boundary settings are known, the internal bits are unique. In particular two consecutive incoming selection ones on either path are impossible.

At the bottom singleton both path bits and the numerical carry out must be the same bit \(\beta\): this is the equation of the zero target with no input carry. Let \(u,v\) be the path bits at the high singleton and \(\gamma\) its incoming numerical carry. Its target one and zero carry out require \(u+v+\gamma=1\). An empty path's end bit equals \(\beta\). Let \(P=\sum a\) and \(Q=\sum b\) over all pairs. The two paths give \(Q-P=u+v-2\beta\), and summing the numeric differences gives \(\gamma-\beta=P+2Q-m\). Hence
\[
 P=(m-2)/3+\gamma+\beta.
\]
In particular \(m\equiv2\pmod3\), or \(N\equiv0\pmod6\), is necessary but not sufficient.

Fix one of the at most six settings of \(\beta,u,v,\gamma\). Enumerate the sets of \(P\) pairs whose incoming choices are one, with no neighbors on either selection chain. The first pair of each nonempty chain must agree with \(\beta\). Every outgoing choice is then fixed by that chain's next input or its final bit. Scan the pairs in **numerical** order, starting at \(\beta\), adding \(a+2b-1\) at each step. Accept exactly when every carry stays in \(\{0,1\}\) and the final one is \(\gamma\). The reverse argument for the pair equation yields a unique integer witness and proves that the count is exact; no two enumerated settings encode the same subset.

Insert one dummy unselected position between the chains to inject the candidates into independent sets of size \(P\) in a path on \(m+1\) vertices. The number of these is \(\binom{m+2-P}{P}\): compress one compulsory gap after each selected position except the last. Enumerate these directly with polynomial delay, rejecting those selecting the dummy or violating the fixed first bits. Since \(P=m/3+O(1)\), the size bound is \(2^{2m/3+O(1)}=O(2^{N/3})\). Only a current candidate and its scan are needed in memory. This improves the generic meet-in-the-middle exponent in this special class; it does not assert optimality.

The following checker independently exhausts all boundary settings and compares unrestricted integer counts for 1,648 legal small layouts. It also checks 139 larger layouts (up to 40 columns), in total reconstructing 727 exact witnesses. At width 12 the orders \((0,11,8,7,10,9,6,5,2,1,4,3)\) and \((0,3,4,7,8,11,2,1,6,5,10,9)\) have respectively five and zero solutions, despite both passing the modular condition. The checker stores the small sample's witnesses for explicit verification; the counting algorithm can stream them.

<details>
<summary>Executable paired overlap checker (JavaScript)</summary>

~~~js
const assert=(x,m)=>{if(!x)throw Error(m)};
const range=n=>Array.from({length:n},(_,i)=>i), bit=i=>1n<<BigInt(i);
const target=n=>2n*(bit(n)-1n)/3n;
function weights(p){return p.map((a,i)=>bit(a)+bit(p[(i+1)%p.length]));}
function layout(A,B,n){
 return [0,...A.flatMap(i=>[2*i+1,2*i+2]),2*n+1,...B.slice().reverse().flatMap(i=>[2*i+2,2*i+1])];
}
for(let a=0;a<2;a++)for(let c=0;c<2;c++)for(let b=0;b<2;b++)for(let d=0;d<2;d++){
 let n=0;
 for(let x=0;x<2;x++)for(let m=0;m<2;m++)if(a+x+c===1+2*m && x+b+m===2*d){assert(x===d,'internal choice');n++;}
 assert(n===Number(b===Number(!(a|c))&&d===(1^a^c)),'block truth table');
}
function solve(A,B,n){
 const out=[],K=n+1,X=Array(n).fill(0);
 for(const beta of [0,1]) for(const u of [0,1])for(const v of [0,1]){
  const end=1-u-v;if(end<0||(!A.length&&u!==beta)||(!B.length&&v!==beta))continue;
  const P=(n-2)/3+end+beta;if(P<0||!Number.isInteger(P))continue;
  const path=[...A,-1,...B], first=new Set([A[0],B[0]]);
  const positions=[];
  function go(next,left){
   if(left===0){
    X.fill(0);
    for(const i of positions){if(path[i]<0)return;X[path[i]]=1;}
    for(const g of first)if(g!==undefined&&X[g]!==beta)return;
    const Y=Array(n),V=Array(n);let c=beta;
    for(const [C,f] of [[A,u],[B,v]])C.forEach((g,j)=>Y[g]=j+1<C.length?X[C[j+1]]:f);
    for(let g=0;g<n;g++){c=c+X[g]+2*Y[g]-1;if(c<0||c>1)return;V[g]=c;}
    if(c===end)out.push({beta,u,v,X:X.slice(),Y,V});
    return;
   }
   for(let j=next;j<=K-2*left+1;j++){positions.push(j);go(j+2,left-1);positions.pop();}
  }
  go(0,P);
 }
 return out;
}
function lift(A,B,n,witness){
 const p=layout(A,B,n),labels=new Map(),add=(i,j,v)=>{labels.set(i<j?i+','+j:j+','+i,v);};
 const {beta,X,Y,V}=witness;
 for(const chain of [A,B]){
  let tail=0,a=beta;
  chain.forEach(v=>{
   assert(a===X[v],'path signal');
   add(tail,2*v+1,a);add(2*v+1,2*v+2,V[v]);tail=2*v+2;a=Y[v];
  });
  add(tail,2*n+1,a);
 }
 return p.reduce((o,a,i)=>{const b=p[(i+1)%p.length];return o+BigInt(labels.get(a<b?a+','+b:b+','+a))*(bit(a)+bit(b));},0n);
}
function mitm(w,t){
 const sums=a=>{let b=[0];for(const x of a)b=b.concat(b.map(y=>y+Number(x)));return b;};
 const h=w.length>>1,A=sums(w.slice(0,h)),B=sums(w.slice(h)),M=new Map();
 for(const x of A)M.set(x,(M.get(x)??0)+1);
 return B.reduce((s,x)=>s+(M.get(Number(t)-x)??0),0);
}
function valid(p){
 const n=p.length,g=Array.from({length:n},()=>new Set());
 const link=(u,v)=>{g[u].add(v);g[v].add(u);};
 for(let i=1;i<n;i++)link(i-1,i);
 const shared=new Set();
 p.forEach((v,i)=>{const u=p[(i+1)%n];assert((u^v)&1,'bipartite');link(v,u);
    if(Math.abs(v-u)===1)shared.add(Math.min(v,u));
 });
 return shared.size===(n-2)/2&&Math.max(...g.map(x=>x.size))<=3;
}
const contrasted={};let tested=0,exact=0,yes=0,no=0,max=0,sat=0,large=0,maxCount=0,example=null;
function test(A,B,e){
 const n=A.length+B.length,p=layout(A,B,n),w=weights(p),t=target(p.length);
 assert(new Set(p).size===p.length,'cycle');
 if(!valid(p)||w.some(x=>x>=t))return;
 tested++;max=Math.max(max,p.length);
 const s=solve(A,B,n);if(n===5)contrasted[s.length? 'positive':'zero']??={p,count:s.length};sat+=s.length;if(s.length>maxCount){maxCount=s.length;example={A,B};}
 if(e){assert(mitm(w,t)===s.length,'unrestricted count');exact++;}else large++;
 if(s.length){s.forEach(x=>assert(lift(A,B,n,x)===t,'integer witness'));yes++;}else no++;
}
function perm(a,i,callback){
 if(i===a.length)return callback(a);
 for(let j=i;j<a.length;j++){[a[i],a[j]]=[a[j],a[i]];perm(a,i+1,callback);[a[i],a[j]]=[a[j],a[i]];}
}
for(let n=1;n<=6;n++)perm(range(n),0,p=>{for(let k=0;k<=n;k++)test(p.slice(0,k),p.slice(k),true);});
let seed=246236930;
const random=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%k;};
for(let j=0;j<600;j++){
 const n=7+random(13),p=range(n);
 for(let i=n-1;i>0;i--){const k=random(i+1);[p[i],p[k]]=[p[k],p[i]];}
 const k=j%2?j%3:random(n+1);test(p.slice(0,k),p.slice(k),n<=10);
}
console.log({tested,exact,large,yes,no,sat,max,maxCount,example,contrasted});
~~~

</details>


## Hardness with overlap components of at most four columns

The simultaneous planar, bipartite, degree-three hardness result also holds when every connected component of the shared-edge graph has **at most four vertices**. The map is parsimonious and has width \(13N-12\). This leaves a gap between the shared matching case and the four-vertex bound; the proof does not give hardness at three vertices.

Replace each old column except the highest by 13 consecutive columns. In local numerical coordinates \(0,\ldots,12\), use this selection path or its reversal:


    12, 11, 4, 3, 2, 7, 6, 5, 10, 9, 8, 1, 0

Write \(l\) for the selection bit at local 12 and \(r\) for the bit at 0, irrespective of the path's traversal. With the carry conventions above, the block equation is
\[
 c+4096l+r+\sum_{j=0}^{11}w_jx_j=U_t+8192d,
 \qquad U_0=2730,\quad U_1=5461.
\]
The internal weights in path order are


    6144, 2064, 24, 12, 132, 192, 96, 1056, 1536, 768, 258, 3

The table below gives, for \(t=0\), the sole bit mask of the internal choices for each boundary admitting a continuation. Bit zero denotes the first listed weight.

| \(c\) | \(d\) | \(l\) | \(r\) | Mask |
|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 1820 |
| 1 | 1 | 1 | 0 | 3185 |
| 1 | 1 | 0 | 1 | 455 |
| 0 | 1 | 1 | 1 | 3185 |

For verification, expand \(\prod_j(1+z^{w_j})\), or initialize \(D[0]=1\) and for each weight add the old \(D[s]\) to the new \(D[s+w_j]\). Read the coefficient at \(2730+8192d-c-4096l-r\), interpreting out-of-range coefficients as zero. The four table rows have coefficient one and all other boundaries have coefficient zero. Complementing the choices and boundary bits gives phase one, since the total of the internal weights plus the two terminal weights is \(2(8192-1)\). Thus the signature is exactly \(c+l+r=t+2d\) with unique internal choices and, as before, unique carries.

**Simple graph and shared components.** The internal shared runs have vertex sets \(\{0,1\}\), \(\{2,3,4\}\), \(\{5,6,7\}\), \(\{8,9,10\}\), and \(\{11,12\}\). Every replacement vertex has an incident shared edge and at most three simple neighbors. At a join of two blocks, a new shared edge can only join the final pair of one block to the initial pair of the next. Neither terminal pair touches any other run within its block by a shared edge. Consequently no shared component contains more than four vertices. The old highest column stays alone, since a selection edge across its numerical input would require the original forbidden highest pair. This also guarantees all new weights are strictly below the new target. Both selector terminals have even local parity; every internal edge crosses parity, and a block has odd width, so bipartiteness is preserved.

**Planarity.** The following rotation system gives a graph in a disk that can replace an old vertex in any port order. Attach leaves 13 and 14 for the numerical input and output, and 15 and 16 for selector ports at 12 and 0, respectively. The cyclic neighbor lists for vertices 0 through 16 are:


    (1,16,13) (0,8,2) (1,7,3) (2,4) (3,5,11) (4,6,10)
    (5,7) (2,8,6) (1,9,7) (8,10) (5,9,11) (4,10,12)
    (11,14,15) (0) (12) (12) (0)

Following each directed edge \(u\to v\) by \(v\to\operatorname{next}_v(u)\) gives five faces on 17 vertices and 20 edges, with leaves 13, 14, 15, 16 in that order on one face (up to reversal). Reversing just the list at vertex 12 again gives five faces, now with leaves 13, 15, 14, 16 in order on one face. These are the two types of cyclic order, adjacent numerical ports or alternating numerical and selector ports. Swapping the two selector labels and reflecting the embedding supplies every required order. Parallel arcs can be drawn in narrow strips along shared edges of the old or the new drawing without affecting planarity of the simple graph. At the bottom omit the unused incoming carry port.

The remaining composition and inverse are the same as for the seven-column replacement: lift each old solution by its unique block choices and recover it from the inter-block choices and carries. Composing with Note 11 proves decision and counting hardness in the stated class, preserving the conditional width exponent. The checks enumerated 4,096 internal masks per phase, traced both disk embeddings, and validated 93 exact lifts among 184,192 old subsets, also checking overlap size and bipartiteness on the expanded cycles.

<details>
<summary>Executable checker (Python)</summary>

~~~python
from collections import Counter
import random

P = [12,11,4,3,2,7,6,5,10,9,8,1,0]
W = [(1<<a)+(1<<b) for a,b in zip(P,P[1:])]
def alternating(n, phase=0):
    return sum(((i+phase)%2)<<i for i in range(n))
U = alternating(13)
D = Counter(sum(w for j,w in enumerate(W) if z>>j&1) for z in range(4096))
for t in range(2):
    target = alternating(13,t)
    for z in range(16):
        c,d,l,r = ((z>>j)&1 for j in range(4))
        s = target + (d<<13) - c - (l<<12) - r
        assert D[s] == (c+l+r == t+2*d)

R0 = [[1,16,13],[0,8,2],[1,7,3],[2,4],[3,5,11],[4,6,10],[5,7],
      [2,8,6],[1,9,7],[8,10],[5,9,11],[4,10,12],[11,14,15],
      [0],[12],[12],[0]]
for rev in range(2):
    R = [a.copy() for a in R0]
    if rev: R[12].reverse()
    E = {(a,b) for a,ns in enumerate(R) for b in ns}
    assert E == {(b,a) for a,b in E}
    assert {tuple(sorted((a,b))) for a,b in E} == (
        set(zip(range(12),range(1,13))) |
        {tuple(sorted((a,b))) for a,b in zip(P,P[1:])} |
        {(0,13),(12,14),(12,15),(0,16)})
    left=E.copy(); faces=[]
    while left:
        a,b=min(left); ports=[]
        while (a,b) in left:
            left.remove((a,b))
            if b>=13: ports.append(b)
            L=R[b]
            a,b=b,L[(L.index(a)+1)%len(L)]
        faces.append(ports)
    assert len(R)-len(E)//2+len(faces)==2
    want=[13,14,15,16] if not rev else [13,15,14,16]
    assert any((f+f)[f.index(13):f.index(13)+4] in (want,[13]+want[:0:-1])
               for f in faces if len(f)==4)

lookup={sum(w for j,w in enumerate(W) if z>>j&1):z for z in range(4096)}
rng=random.Random(960526); sample=lift=0
for _ in range(240):
    h=rng.randrange(2,7); n=h*2
    a,b=list(range(0,n,2)),list(range(1,n,2))
    rng.shuffle(a);rng.shuffle(b); p=[j for xy in zip(a,b) for j in xy]
    Q=alternating(n)
    ow=[(1<<p[j])+(1<<p[(j+1)%n]) for j in range(n)]
    if max(ow)>=Q: continue
    paths=[]
    for j in range(n):
        v=[13*j+i for i in P] if j<n-1 else [13*j]
        if rng.randrange(2): v.reverse()
        paths.append(v)
    q=[x for j in p for x in paths[j]]; N=len(q);T=alternating(N)
    edges=list(zip(q,q[1:]+q[:1])); pairs={frozenset(e) for e in edges}
    assert len(pairs)==N and N==13*n-12 and max((1<<x)+(1<<y) for x,y in edges)<T
    assert all((x^y)&1 for x,y in edges)
    degree=[0]*N
    for pair in pairs|{frozenset((i,i+1)) for i in range(N-1)}:
        for i in pair:degree[i]+=1
    assert max(degree)<=3
    run=1
    for i in range(N-1):
        run=run+1 if frozenset((i,i+1)) in pairs else 1
        assert run<=4
    for s in range(1<<n):
        sample+=1
        if sum(w for j,w in enumerate(ow) if s>>j&1)!=Q:continue
        incoming={p[(j+1)%n]:(s>>j)&1 for j in range(n)}
        outgoing={p[j]:(s>>j)&1 for j in range(n)}
        c=x=0
        for j in range(n):
            l,r=incoming[j],outgoing[j]
            d=(c+l+r)//2
            assert (c+l+r)&1==j%2
            if j<n-1:
                if paths[j][0]==13*j:l,r=r,l
                z=lookup[alternating(13,j%2)+(d<<13)-c-(l<<12)-r]
                x+=(sum(w for i,w in enumerate(W) if z>>i&1)+(l<<12)+r)<<(13*j)
            else:x+=(l+r)<<(13*j)
            c=d
        assert c==0 and x==T
        lift+=1
print(sample,lift)
~~~

</details>


## Three-column overlap components without the planarity requirement

The alternating single-cycle problem is NP-complete for decision and #P-complete for counting on **bipartite subcubic simple unions whose common-edge components have at most three vertices**, if planarity is not imposed. The reduction is parsimonious and has the same width \(13N-12\). This does not lower the simultaneous planar bound of four.

Use the previous 13-column block, called A, except when the old vertex has a shared edge to its preceding numerical vertex. In that case use block B with selector path from its low terminal to its high terminal in the following order:

    0, 3, 4, 9, 10, 1, 2, 7, 8, 5, 6, 11, 12

The phase-zero block equation with the low selector bit \(l\) and high selector bit \(r\) is
\[
  c+l+4096r+\sum_{j=0}^{11} w_jx_j=2730+8192d.
\]
The twelve weights in path order are:

    9, 24, 528, 1536, 1026, 6, 132, 384, 288, 96, 2112, 6144

The coefficient test used for A gives precisely the old relation \(c+l+r=2d\): the unique internal masks in boundary order \((c,d,l,r)=0000,1110,1101,0111\) are \(1760,3640,2433,2433\), and every other coefficient is zero. Complementation gives phase one. Both blocks allow reversal as a selector path, because the local relation treats the selector terminals symmetrically.

At each old vertex, attach any selector edge shared with its preceding numerical vertex to the block's low terminal. Attach any selector edge shared with its following numerical vertex to its high terminal. If both requirements apply they use distinct ports, so one of the two orientations meets them both; otherwise choose the orientation satisfying the one requirement, or either if there is none. It follows that the common edges crossing block boundaries are **exactly** the old common edges. The old highest vertex is left unchanged, and the final boundary cannot be shared under the strict weight bound.

Block B has no internal common edge at its low terminal, but does have a common edge across that boundary by construction. Its remaining common components are pairs \(\{1,2\},\{3,4\},\ldots,\{11,12\}\). Block A has an internal shared edge at every vertex, with runs of at most three and a pair at its high terminal. Thus each cross-boundary common edge joins a high-end pair of an A or B block to a low-end singleton of a B block. The resulting component has three vertices and cannot continue across a second boundary. Every expanded vertex, other than the unchanged top, therefore has an incident common edge and simple degree at most three. Bipartiteness, the target, the weight constraint, and the bijection of solutions follow as with A alone. No disk embedding is required or claimed here. Composing with Note 11 proves hardness and preserves its conditional width exponent for the bipartite case.

An independent enumerator checked both phases of both block signatures, the exact old-to-new shared boundary rule, and 97 exact lifts among 191,424 old subsets.

<details>
<summary>Executable checker (Python)</summary>

~~~python
from collections import Counter
import random

P = [12,11,4,3,2,7,6,5,10,9,8,1,0]
B = [0,3,4,9,10,1,2,7,8,5,6,11,12]
P=P[::-1]
weights=lambda p:[(1<<a)+(1<<b) for a,b in zip(p,p[1:])]
def alternating(n, phase=0):
    return sum(((i+phase)%2)<<i for i in range(n))
for path in (P,B):
    W=weights(path)
    D = Counter(sum(w for j,w in enumerate(W) if z>>j&1) for z in range(4096))
    for t in range(2):
        target = alternating(13,t)
        for z in range(16):
            c,d,l,r = ((z>>j)&1 for j in range(4))
            s = target + (d<<13) - c - l - (r<<12)
            assert D[s] == (c+l+r == t+2*d)
    

lookup=[{sum(w for j,w in enumerate(weights(path)) if z>>j&1):z for z in range(4096)} for path in [P,B]]
rng=random.Random(960526); sample=lift=0
for _ in range(240):
    h=rng.randrange(2,7); n=h*2
    a,b=list(range(0,n,2)),list(range(1,n,2))
    rng.shuffle(a);rng.shuffle(b); p=[j for xy in zip(a,b) for j in xy]
    Q=alternating(n)
    ow=[(1<<p[j])+(1<<p[(j+1)%n]) for j in range(n)]
    if max(ow)>=Q: continue
    paths=[]
    selected=[set() for _ in range(n)]
    for j in range(n):
        x,y=p[j],p[(j+1)%n]
        selected[x].add(y);selected[y].add(x)
    variant=[int(j-1 in selected[j]) for j in range(n)]
    for j in range(n):
        v=[13*j+i for i in [P,B][variant[j]]] if j<n-1 else [13*j]
        prev=p[(p.index(j)-1)%n]
        if (j-1 in selected[j] and prev!=j-1) or (j+1 in selected[j] and prev==j+1):
            v.reverse()
        elif abs(prev-j)!=1 and not ({j-1,j+1}&selected[j]) and rng.randrange(2):
            v.reverse()
        paths.append(v)
    q=[x for j in p for x in paths[j]]; N=len(q);T=alternating(N)
    edges=list(zip(q,q[1:]+q[:1])); pairs={frozenset(e) for e in edges}
    assert len(pairs)==N and N==13*n-12 and max((1<<x)+(1<<y) for x,y in edges)<T
    assert all((x^y)&1 for x,y in edges)
    degree=[0]*N
    for pair in pairs|{frozenset((i,i+1)) for i in range(N-1)}:
        for i in pair:degree[i]+=1
    assert max(degree)<=3
    assert all((frozenset((13*j-1,13*j)) in pairs) == bool(variant[j]) for j in range(1,n))
    run=1
    for i in range(N-1):
        run=run+1 if frozenset((i,i+1)) in pairs else 1
        assert run<=3
    for s in range(1<<n):
        sample+=1
        if sum(w for j,w in enumerate(ow) if s>>j&1)!=Q:continue
        incoming={p[(j+1)%n]:(s>>j)&1 for j in range(n)}
        outgoing={p[j]:(s>>j)&1 for j in range(n)}
        c=x=0
        for j in range(n):
            l,r=incoming[j],outgoing[j]
            d=(c+l+r)//2
            assert (c+l+r)&1==j%2
            if j<n-1:
                if paths[j][0]!=13*j:l,r=r,l
                z=lookup[variant[j]][alternating(13,j%2)+(d<<13)-c-l-(r<<12)]
                x+=(sum(w for i,w in enumerate(weights([P,B][variant[j]])) if z>>i&1)+l+(r<<12))<<(13*j)
            else:x+=(l+r)<<(13*j)
            c=d
        assert c==0 and x==T
        lift+=1
print(sample,lift)
~~~

</details>


## Planarity retained at three-column overlap

**The bound of three also holds simultaneously with planarity.** The proof uses a different operation: split just those shared links that join two terminal pairs in the planar four-column construction. Treat the two bits on such a link as a single input sum, not as two bits that must each be transmitted unchanged.

Insert 18 numerical columns on each shared inter-block edge of the planar A construction. Route the selector through the same new columns, with local order from the lower endpoint to the upper endpoint

    0, 3, 4, 7, 8, 9, 12, 13, 6, 5, 2, 1, 16, 15, 14, 11, 10, 17.

Let \(s\) be the sum of incoming carry and selector bit, \(d,r\) the outgoing carry and selector bit separately, and \(w_j=2^{p_j}+2^{p_{j+1}}\) the 17 internal weights along the displayed selector path. The local identity is determined by the coefficients at
\[
  U_t+2^{18}d-s-2^{17}r
  \quad\text{in}\quad \prod_{j=0}^{16}(1+z^{w_j}),
  \qquad U_0=174762,\quad U_1=87381.
\]
At phase zero, the only nonzero entries for \(s\in\{0,1,2\}\) and \(d,r\in\{0,1\}\) are:

| \(s\) | \(d\) | \(r\) | Unique internal mask |
|---:|---:|---:|---:|
| 0 | 0 | 0 | 63032 |
| 1 | 0 | 1 | 16865 |
| 2 | 1 | 1 | 127014 |

Bit zero corresponds to the first path edge. Complement all internal and boundary bits for the other phase: \(s\) changes to \(2-s\), and the all-selected weight, including both terminals, is \(2(2^{18}-1)\). Thus **each incoming sum has exactly one continuation and \(d+r=s\)**. In particular the mixed outgoing pair depends on the phase.

**Bijection.** Restrict a solution on the subdivided selector cycle to the old choices, reading each split selection bit at the lower end of that split. In a scan by numerical order, the old carry at each original column agrees with the subdivided carry there if it is not preceded by an insertion. If an insertion precedes it, the two arriving bits may change individually, but their contribution to the column agrees in sum. In either case the outgoing carry of the original column is therefore recovered exactly. Induction over the original columns establishes all old column equations. Conversely, for a known old solution, each insertion can be filled from the lower carry and old selection bit; the coefficient table fixes the internal subset and both output bits uniquely. There is no need to identify the two selector bits at the two ends of an insertion.

**Disk embedding.** Augment the simple union of the numerical path and this local selector path by edge \((0,17)\). These neighbor lists give a rotation system on vertices \(0,\ldots,17\):

    (1,3,17) (16,2,0) (5,3,1) (2,4,0) (5,7,3) (2,6,4)
    (13,7,5) (6,8,4) (7,9) (8,12,10) (9,11,17) (10,12,14)
    (9,13,11) (12,6,14) (13,15,11) (16,14) (17,15,1) (0,10,16)

The directed-edge face walk has 10 faces, with 18 vertices and 26 edges. The connected augmented graph is planar by Euler characteristic. Delete \((0,17)\) to put the terminals on a common face. The insertion can therefore be placed in a thin disk around the edge it replaces. At each end its external neighbor is attached by only one simple edge, even though that edge carries both bits. This construction needs no permutation of other incident edges in the old drawing.

**Degree and overlap.** The new internal common edges have lower endpoints \(1,3,5,7,8,10,12,14,15\). They cover every interior column, have components of at most three vertices, and leave the two terminal columns internally unpaired. Each terminal is joined externally by a common edge to a terminal pair of an A block, producing a three-vertex component. All other common components from the A construction stay unchanged. These observations also prove maximum simple degree three. The inserted width is even, the internal selector alternates numerical parity, and both terminal selector links step one numerical column. Thus bipartiteness and alternation are retained. The highest two columns remain unjoined by an old or new selector edge, so no weight exceeds or equals the target. The selector is still a simple cycle. The width is \(13N-12+18S\), where \(S\le N-2\) is the number of shared inter-block edges split. Therefore the map is parsimonious with linear width blowup, preserving the conditional planar width exponent as well.

The checker verifies both phases, all local masks, the planar rotation certificate, and 115 exact lifts among 222,400 old subsets. Its structural tests include 129 instances with at least one split. The general inverse and the ability to do the substitution in a disk follow from the arguments above, independent of the tests. The matching case remains unclassified.

<details>
<summary>Executable checker (Python)</summary>

~~~python
from collections import defaultdict
import random

P=(0,3,4,7,8,9,12,13,6,5,2,1,16,15,14,11,10,17)
R=((1,3,17),(16,2,0),(5,3,1),(2,4,0),(5,7,3),(2,6,4),
   (13,7,5),(6,8,4),(7,9),(8,12,10),(9,11,17),(10,12,14),
   (9,13,11),(12,6,14),(13,15,11),(16,14),(17,15,1),(0,10,16))
N=len(P)
edge=lambda a,b:tuple(sorted((a,b)))
num=lambda n:{(i,i+1) for i in range(n-1)}
C=set(edge(a,b) for a,b in zip(P,P[1:]))
E={(a,b) for a,ns in enumerate(R) for b in ns}
assert E=={(a,b) for b,a in E}
assert {edge(a,b) for a,b in E}==C|num(N)|{(0,N-1)}
faces=0
while E:
    a,b=min(E); faces+=1
    while (a,b) in E:
        E.remove((a,b)); L=R[b];a,b=b,L[(L.index(a)+1)%len(L)]
assert N-sum(map(len,R))//2+faces==2
assert all((a^b)&1 for a,b in C)
assert len(C&num(N))==9 and (0,1) not in C and (16,17) not in C
def tr(n,t=0):return sum(1<<j for j in range(n) if (j+t)%2)
A=(0,1,8,9,10,5,6,7,2,3,4,11,12) # reverse of the A block
def hists(path):
    hs=defaultdict(list)
    S=[0]
    for v,w in zip(path,path[1:]):
        z=(1<<v)+(1<<w);S+= [x+z for x in S]
    for i,x in enumerate(S):hs[x].append(i)
    return hs
H=hists(P); HA=hists(A); tab={}
for t in range(2):
    for s in range(3):
        q=[]
        for d in range(2):
            for r in range(2):
                q.extend((d,r,z) for z in H[tr(N,t)+(d<<N)-s-(r<<(N-1))])
        assert len(q)==1 and sum(q[0][:2])==s
        tab[t,s]=q[0]
def conf(n,p):
    sel={edge(x,y) for x,y in zip(p,p[1:]+p[:1])}
    start=[13*j for j in range(n)]; m=start[-1]+1
    adj=[set() for _ in range(n)]
    for x,y in sel:adj[x].add(y);adj[y].add(x)
    paths=[]
    for j in range(n):
        pv=p[p.index(j)-1]
        q=[start[j]+i for i in A] if j<n-1 else [start[j]]
        if (j-1 in adj[j] and pv!=j-1) or (j+1 in adj[j] and pv==j+1):q.reverse()
        paths.append(q)
    q=[x for j in p for x in paths[j]]
    EE=set(edge(x,y) for x,y in zip(q,q[1:]+q[:1]))
    gaps={start[j+1]-1 for j in range(n-2) if (j,j+1) in sel}
    assert gaps=={x for x,y in EE & num(m) if x//13!=y//13}
    F=[j+N*sum(i<j for i in gaps) for j in range(m)]
    EE2=set()
    for x,y in EE:
        if x in gaps and y==x+1:
            Q=[F[x]]+[F[x]+1+i for i in P]+[F[y]]
            EE2.update(edge(a,b) for a,b in zip(Q,Q[1:]))
        else:EE2.add(edge(F[x],F[y]))
    M=F[-1]+1
    assert len(EE2)==M and all((x^y)&1 for x,y in EE2)
    assert max((1<<x)+(1<<y) for x,y in EE2)<tr(M)
    degree=[0]*M
    for x,y in EE2|num(M):degree[x]+=1;degree[y]+=1
    assert max(degree)<=3
    k=1
    for j in range(M-1):
        k=k+1 if (j,j+1) in EE2 else 1
        assert k<=3
    return sel,start,paths,EE,gaps,F,EE2
def liftA(n,p,sel,start,paths,chosen):
    on=set();c=0
    for j in range(n):
        idx=p.index(j)
        pv,nx=p[idx-1],p[(idx+1)%n]
        l,r=(edge(j,other) in chosen for other in (pv,nx))
        t=j%2; assert (c+l+r)%2==t;d=(c+l+r)//2
        q=paths[j]
        if j<n-1:
            a,b=(l,r) if q[0]==start[j] else (r,l)
            ids,=HA[tr(13,t)+(d<<13)-c-a-(b<<12)]
            on.update(edge(start[j]+x,start[j]+y) for i,(x,y) in enumerate(zip(A,A[1:])) if ids>>i&1)
        if r:on.add(edge(q[-1],paths[nx][0]))
        c=d
    assert c==0
    return on
def liftC(EE,gaps,F,on):
    shifted=set();incoming={}
    for x,y in EE:
        bit=(x,y) in on
        if x in gaps and y==x+1:
            if bit:shifted.add((F[x],F[x]+1))
        else:
            incoming.setdefault(x,[]).append(bit);incoming.setdefault(y,[]).append(bit)
            if bit:shifted.add((F[x],F[y]))
    c=0
    for j in range(len(F)):
        bits=incoming.get(j,[]).copy()
        if j in gaps:bits.append(int((j,j+1) in on))
        assert len(bits)==2
        v=c+sum(bits);assert v%2==j%2
        c=v//2
        if j in gaps:
            phase=(F[j]+1)%2
            c,r,z=tab[phase,c+((j,j+1) in on)]
            Q=F[j]+1
            shifted.update(edge(Q+x,Q+y) for i,(x,y) in enumerate(zip(P,P[1:])) if z>>i&1)
            if r:shifted.add((Q+N-1,F[j+1]))
            incoming.setdefault(j+1,[]).append(r)
    assert c==0
    return shifted
rng=random.Random(826363)
tests=lifts=split_cases=0
for _ in range(280):
    h=rng.randrange(2,7); n=2*h
    a,b=list(range(0,n,2)),list(range(1,n,2))
    rng.shuffle(a);rng.shuffle(b);p=[j for xy in zip(a,b) for j in xy]
    W=[(1<<x)+(1<<y) for x,y in zip(p,p[1:]+p[:1])]
    if max(W)>=tr(n):continue
    sel,start,paths,EE,gaps,F,EE2=conf(n,p)
    split_cases+=bool(gaps)
    for z in range(1<<n):
        tests+=1
        if sum(w for j,w in enumerate(W) if z>>j&1)!=tr(n):continue
        chosen={edge(x,y) for j,(x,y) in enumerate(zip(p,p[1:]+p[:1])) if z>>j&1}
        on=liftA(n,p,sel,start,paths,chosen)
        assert on<=EE and sum((1<<x)+(1<<y) for x,y in on)==tr(len(F))
        out=liftC(EE,gaps,F,on)
        assert out<=EE2 and sum((1<<x)+(1<<y) for x,y in out)==tr(F[-1]+1)
        lifts+=1
print({'faces':faces,'split_instances':split_cases,'subsets':tests,'lifts':lifts})
~~~

</details>


## A two-half count for shared matchings

For the bipartite shared-matching class above, deterministic meet-in-the-middle improves the counting and decision time to \(O^*(2^{N/4})\), at the cost of a table. More finely, let \(w\) be the number of inter-pair selection wires crossing the middle of the **numerical** order. The working space is \(O^*(2^{\min(\lfloor m/2\rfloor,w+1)})\), where \(m=(N-2)/2\). The previous \(O^*(2^{N/3})\) method still guarantees polynomial space for general layouts. See the [subsequent hardness proof](#hardness-when-the-common-edges-form-a-matching) for the nonplanar-allowed shared-matching class.

Fix one admissible bottom and top setting \((\beta,u,v,\gamma)\), as above. Cut the \(m\) pairs in numerical order, with \(k=\lfloor m/2\rfloor\) on the left. On the left enumerate the \(2^k\) assignments of incoming selector bits \(a_i\). Scan forward from \(\beta\): each \(a_i\) and its incoming carry determine both its outgoing bit \(b_i=\operatorname{NOR}(a_i,c_i)\) and its outgoing carry \(d_i=1\oplus a_i\oplus c_i\). Reject an assignment if it disagrees with any selector wire internal to the left half or with an incident singleton's fixed bit. For each survivor, put one count into the table at the key consisting of the middle carry and the bit on each of the \(w\) crossing wires, in a fixed order. Read a wire's bit at whichever endpoint is in the left half, using the input bit at its head or the output bit at its tail.

On the right enumerate the \(2^{m-k}\) incoming-selector assignments and scan **backward** from \(\gamma\). Knowing \(a_i\) and \(d_i\) fixes \(c_i=1\oplus a_i\oplus d_i\), and then fixes \(b_i\) by the same NOR rule. Perform the corresponding right-half wire and singleton checks. For each survivor add the count stored for its key. For an empty selector chain, enforce equality of its two singleton bits before either scan.

A matched key reconciles the only numerical carry at the cut and every crossing selector wire, in either selector direction. Together with the local checks this recovers all equations of the instance; the pair table recovers the unique internal choices. Conversely, every valid subset gives one setting and exactly one pair of surviving half assignments with equal keys. Thus multiplicities are retained and no subset is counted twice. A binary trie on the \(w+1\) key bits supports deterministic polynomial work per candidate; its number of leaves is at most \(\min(2^k,2^{w+1})\). Counts have \(O(N)\) bits. The two scans cost \(O^*(2^{\lceil m/2\rceil})\) in all, and the space is polynomial whenever \(w=O(\log N)\). For the planar subclasses the separate separator bound remains preferable in the general asymptotic comparison.

The following function can be inserted into the shared-overlap JavaScript checker above. Add `assert(splitCount(A,B,n)===BigInt(s.length),'split count');` immediately after `const s=solve(A,B,n);` in its test function. It agreed on all 1,787 legal layouts, including the 1,648 independently checked against unrestricted integer meet-in-the-middle and 139 larger checks up to 40 columns.

<details>
<summary>Executable two-half counter (JavaScript)</summary>

~~~js
function splitCount(A,B,n){
 const k=n>>1, X=new Uint8Array(n), Y=new Uint8Array(n);
 const edges=[A,B].flatMap(C=>C.slice(1).map((v,j)=>[C[j],v]));
 const split=edges.filter(([u,v])=>(u<k)!==(v<k));
 const local=[edges.filter(([u,v])=>u<k&&v<k),edges.filter(([u,v])=>u>=k&&v>=k)];
 let total=0n;
 for(const beta of [0,1])for(const u of [0,1])for(const v of [0,1]){
  const gamma=1-u-v;
  if(gamma<0||(!A.length&&u!==beta)||(!B.length&&v!==beta))continue;
  const ends=[[A,u],[B,v]], left=[];
  function visit(side,mid){
   for(const [C,f] of ends)if(C.length){
    const j=C[0],h=C[C.length-1];
    if(Number(j>=k)===side&&X[j]!==beta)return;
    if(Number(h>=k)===side&&Y[h]!==f)return;
   }
   for(const [i,j] of local[side])if(Y[i]!==X[j])return;
   let key=String(mid);
   for(const [i,j] of split)key+=Number(i>=k)===side?Y[i]:X[j];
   let node=left;
   for(const digit of key){
    const j=Number(digit);
    if(!node[j]){
     if(side===1)return;
     node[j]=[];
    }
    node=node[j];
   }
   if(side===0)node[2]=(node[2]??0n)+1n;
   else total+=node[2]??0n;
  }
  function forward(i,c){
   if(i===k){visit(0,c);return;}
   for(let a=0;a<2;a++){
    X[i]=a;Y[i]=Number(!(a||c));
    forward(i+1,1^a^c);
   }
  }
  function backward(i,d){
   if(i<k){visit(1,d);return;}
   for(let a=0;a<2;a++){
    const c=1^a^d;
    X[i]=a;Y[i]=Number(!(a||c));
    backward(i-1,c);
   }
  }
  forward(0,beta);backward(n-1,gamma);
 }
 return total;
}
~~~

</details>


## Hardness when the common edges form a matching

The bipartite degree-three case with common edges a **matching** is already NP-complete for decision and #P-complete for exact counting, even with one simple selection cycle and every weight strictly below the alternating target. The map is parsimonious and replaces width \(n\) by \(16(n-2)+2\). This section does not claim that the map preserves planarity. The exact algorithms above still apply.

The key is to reverse the encoding of bits from one old parity class to the other. Directly representing an old column by a string of pairs with all boundary bits unchanged would conflict with the pair's modular relation \(c+a-d-b=1-3b\). Instead, for the old equation \(c+a+b=t+2d\), use the block interfaces
\[
  (C,A,D,B)=
  (c\mathbin{\oplus}(1-t),\ a\mathbin{\oplus}(1-t),\
   d\mathbin{\oplus}t,\ b\mathbin{\oplus}t).
\]
Here \(a,b\) are the incoming and outgoing selector bits, \(c,d\) the numerical carries, and \(t\in\{0,1\}\) is the old target bit. For **either** value of \(t\), the required signature in the block variables is
\[
      (C,A)=(0,0),(0,1),(1,0),(1,1)
      \quad\longmapsto\quad
      (D,B)=(1,0),(1,1),(1,1),(0,0),
\]
with exactly one internal witness per row. This follows by checking \(t=1\) and complementing all four **old** variables to get \(t=0\).

**An explicit block.** Use eight consecutive pairs, with local column numbers \(0,\ldots,15\) and target \(21845\) (bits at even local positions). The selection path visits pair indices
\[
     1,3,5,0,7,6,2,4
\]
in that order, traversing each pair from its low to its high position. The selector terminals are at local positions 2 and 9. In path order, the fifteen internal weights are

    12, 72, 192, 1152, 3072, 2049, 3, 16386, 49152, 36864, 12288, 8208, 48, 288, 768.

For each of the 16 settings, read the coefficient at \(21845+2^{16}D-C-4A-512B\) in \(\prod_j(1+z^{w_j})\). It is one precisely for the four rows above and zero otherwise. In the displayed row order the masks, with the first listed weight at bit zero, are \(3532,24001,17155,3084\). The coefficients are also directly verified by the executable checker below. Once internal selection bits are fixed, the local binary recurrence recovers carries uniquely.

**Composition and restrictions.** Start with the bipartite alternating hardness source of this note. The numerical path fixes the bipartition to even versus odd columns. Its even width gives a bottom singleton of target zero and a top singleton of target one. Orient the two segments of the old selection cycle as paths from bottom to top. Their directions only tell us which port is incoming; this does not change the arithmetic. Replace each interior old column in numerical order by the above 16-column block, and replace it in its oriented selector segment by the block selector path. Keep the two singletons. The new blocks start on odd global columns, so their local even bits indeed have target one.

Every internal old wire joins opposite parities. The upstream block encodes its output by XOR with its own \(t\); the downstream block encodes its input by XOR with \(1-t'\), which is the same bit since \(t'=1-t\). This applies to every numerical wire and to every directed selection wire, including a selection wire that travels downward numerically. A wire leaving the old bottom singleton has no encoding change at its other endpoint (odd input); a wire entering the old top singleton has no encoding change at its other endpoint (even output). The endpoint constraints are therefore unchanged.

Within each block, the listed order never moves from pair \(j\) directly to pair \(j+1\). This excludes any additional shared numerical edge: a selection edge between pairs goes from a high position to a low position, and is numerically consecutive only for that forward succession. Between blocks, neither selector terminal is a numerical endpoint, so there is no new shared edge at a block boundary or at either singleton. The common edges are exactly the individual pairs. The selector visits every new column once in a simple cycle. All inter-pair selector wires run from even global columns to odd ones, and the bottom and top singleton attachments also cross parity. Every interior column has at most three simple neighbors because it is incident to a common pair; the singletons have at most three neighbors as well. The top has no selector edge to its immediate predecessor. Consequently any weight with the top bit has its second bit no higher than the third-highest column, and is strictly below the alternating target (which has at least three set bits); all other weights are smaller than the top bit alone.

For a valid old subset, encode each old boundary wire as prescribed and insert the unique local solution. This gives a valid new subset. Conversely, find the unique numerical carries of any valid new subset, decode the boundary bits, and apply the interface equations at every block and the unchanged singletons. This yields a valid old subset and the first map recovers precisely the starting new subset. Hence the reduction is parsimonious and polynomial. Membership in NP and #P is by subset witnesses. In particular there is now no gap between common components of sizes two and three for **nonplanar-allowed** bipartite instances; the extra planar restriction at size two is not settled by this map.

The checker enumerates all \(2^{15}\) internal subsets for the block, checks both old target phases, and lifts all valid old witnesses across 1,804 small legal bipartite layouts (1,788,160 old subsets, eight lifts). It also compares full reduced counts on four old width-six layouts using the two-half counter in the preceding section. Paste that counter before this checker for the four full-count controls.

<details>
<summary>Executable shared-matching hardness checker (JavaScript)</summary>

~~~js
const p=[1,3,5,0,7,6,2,4], K=16;
const assert=(x,m)=>{if(!x)throw Error(m)};
const e=(i,j)=>i<j?i+','+j:j+','+i;
const bit=i=>1n<<BigInt(i);
const target=n=>2n*(bit(n)-1n)/3n;
const local=p.flatMap(i=>[2*i,2*i+1]);
const W=local.slice(1).map((b,j)=>(1<<b)+(1<<local[j]));
const sums=Array.from({length:1<<(K-1)},()=>0);
const at=new Map();
for(let mask=0;mask<sums.length;mask++){
 if(mask){const b=mask&-mask;sums[mask]=sums[mask^b]+W[31-Math.clz32(b)];}
 const s=sums[mask];
 if(!at.has(s))at.set(s,[]);
 at.get(s).push(mask);
}
const rows=new Map();
for(let c=0;c<2;c++)for(let a=0;a<2;a++)for(let d=0;d<2;d++)for(let b=0;b<2;b++){
 const i=8*c+4*a+2*d+b;
 const required=21845+(d<<K)-c-(a<<local[0])-(b<<local.at(-1));
 const all=at.get(required)??[];
 assert(all.length===Number([2,7,11,12].includes(i)),'independent block signature');
 if(all.length)rows.set(i,all[0]);
}
for(let t=0;t<2;t++)for(let c=0;c<2;c++)for(let a=0;a<2;a++)
 for(let d=0;d<2;d++)for(let b=0;b<2;b++){
  const i=8*(c^(1-t))+4*(a^(1-t))+2*(d^t)+(b^t);
  assert(rows.has(i)===(c+a+b===t+2*d),'both encodings');
 }
function vfy(old){
 const n=old.length, top=n-1, h=old.indexOf(top), N=K*(n-2)+2;
 const paths=[old.slice(0,h+1),[0,...old.slice(h).reverse()]];
 const block=v=>v===0?[0]:v===top?[N-1]:local.map(i=>1+K*(v-1)+i);
 const [A,B]=paths.map(C=>C.flatMap(block));
 const P=[...A,...B.slice(1,-1).reverse()];
 assert(P.length===N&&new Set(P).size===N,'cycle');
 const E=P.map((a,j)=>[a,P[(j+1)%N]]);
 const ew=E.map(([a,b])=>bit(a)+bit(b)), t=target(N);
 for(const [a,b] of E)if(Math.abs(a-b)===1)
  assert((Math.min(a,b)&1)===1,'unexpected common edge');
 assert(ew.every(x=>x<t)&& E.every(([a,b])=>(a^b)&1),'strict weights/parity');
 assert(E.filter(([a,b])=>Math.abs(a-b)===1).length===(N-2)/2,'common matching');
 const O=old.map((a,j)=>[a,old[(j+1)%n]]);
 const ow=O.map(([a,b])=>bit(a)+bit(b)), ot=target(n);
 if(ow.some(x=>x>=ot))return;
 cases++;const before=lifts;
 for(let M=0;M<1<<n;M++){
  subsets++;
  let s=0n;for(let i=0;i<n;i++)if(M>>i&1)s+=ow[i];
  if(s!==ot)continue;
  const x=new Map(O.map(([a,b],j)=>[e(a,b),M>>j&1])), y=new Map();
  for(const C of paths)for(let j=1;j<C.length;j++){
    const [u,v]=[C[j-1],C[j]];
    y.set(e(block(u).at(-1),block(v)[0]),x.get(e(u,v))^(u&1));
  }
  const inout=new Map();
  for(const C of paths)for(let j=1;j<C.length-1;j++){
    const [u,v,w]=C.slice(j-1,j+2);
    inout.set(v,[x.get(e(u,v)),x.get(e(v,w))]);
  }
  const t0=x.get(e(0,paths[0][1]))+x.get(e(0,paths[1][1]));
  assert(t0%2===0,'bottom');let c=t0>>1;
  for(let v=1;v<top;v++){
    const [a,b]=inout.get(v), d=(c+a+b-(v&1))/2;
    assert(d===0||d===1,'old carry');
    const k=8*(c^((v&1)^1))+4*(a^((v&1)^1))+2*(d^(v&1))+(b^(v&1));
    const mask=rows.get(k);assert(mask!==undefined,'local lift');
    const L=block(v);
    for(let i=0;i<L.length-1;i++)y.set(e(L[i],L[i+1]),mask>>i&1);
    c=d;
  }
  assert(E.every(([a,b])=>y.has(e(a,b))),'missing selection label');
  let z=0n;E.forEach(([a,b],i)=>{if(y.get(e(a,b)))z+=ew[i];});
  assert(z===t,'numeric lifted subset');lifts++;
 }
 if(n===6){
  const pair=C=>C.slice(1,-1).filter((_,j)=>j%2===0).map(i=>(i-1)/2);
  assert(splitCount(pair(A),pair(B),(N-2)/2)===BigInt(lifts-before),'full reduced count');
  full++;
 }
}
let cases=0,subsets=0,lifts=0,full=0;
function go(p,n,U){
 if(p.length===n){vfy(p);return;}
 for(let i=1;i<n;i++)if(!(U>>i&1)&&((p.length^i)&1)===0){
   p.push(i);go(p,n,U|(1<<i));p.pop();
 }
}
for(const n of [4,6,8,10])go([0],n,1);
console.log({rows:[...rows],cases,subsets,lifts,full});
~~~

</details>


## Planar hardness with a shared matching

The alternating single-cycle problem remains **NP-complete for decision and #P-complete for exact counting** with all of the following restrictions together: a planar bipartite simple column graph of maximum degree three, common edges forming a matching, and each weight strictly below the target. The map is parsimonious with linear column overhead. This closes the planar gap identified in the preceding section. It does not settle P vs NP.

**Two blocks with the same arithmetic.** Use the parity encoding from the preceding section, with the ports labeled \((C,D,A,B)\): numerical input, numerical output, selector input, selector output. Direct both old selector segments from the bottom singleton to the top singleton; these directions, including on downward numerical edges, remain fixed. In a block with \(k\) columns, local target \(U_k=(2^k-1)/3\) and selector endpoints \(a,b\), the internal subset sum must be \(U_k + 2^kD-C-2^aA-2^bB\). List each pair in ascending order, and visit pair indices in the specified order. Both blocks have precisely the same four rows as before, with one witness per row. The listed masks are ordered by input \((C,A)=00,01,10,11\), with bit zero on the first selector edge.

| Columns | Pair order | Selector endpoints | Masks | Cyclic orders realized, up to reflection |
|---:|:---|:---|:---|:---|
| 16 | \(6,5,4,3,2,1,0,7\) | \(12,15\) | \(28867,19504,17164,781\) | \(C,D,B,A\) and \(C,A,D,B\) |
| 22 | \(5,10,0,9,8,3,7,6,4,2,1\) | \(10,3\) | \(902924,1098508,1051847,835776\) | \(C,D,A,B\) |

The two right ports \(D,B\) of the 16-column block are at the same vertex. This is deliberate: their arcs are distinct, and the two orders shown place them next to each other. The 22-column block has four distinct port vertices. Taken together, the table covers all cyclic orders up to reflection. The rotation certificates below use one auxiliary four-vertex rim and its hub, and connect each rim vertex to the corresponding port by a distinct spoke outside the hub. In a sphere embedding of this augmented graph, the connected block is in a single face of the wheel. That face must meet all four rim vertices, so it is the quadrilateral face. Thus each certificate gives the needed disk drawing, also when two attachments meet at one port vertex.

**Composition.** Start with a plane drawing of the alternating bipartite hardness source. Draw coincident numerical and selector edges as two arcs in a thin strip, retaining both signals. At each interior old column, choose a block for the cyclic order of these four arcs and reflect it if needed. Replace the old column in its disk, and reconnect the arcs in the strips. Both widths are even, so every block starts on an odd global column and uses the same local phase; all arithmetic encoding and decoding on the old arcs works exactly as before. Both endpoint singletons are unchanged. The local bijections therefore yield the global bijection in either direction. The width is between \(16(n-2)+2\) and \(22(n-2)+2\).

Internal common edges are the designated pairs because neither order goes directly from pair \(j\) to \(j+1\). Neither block has its selector input at its numerical bottom. Hence no inter-block selector link can coincide with a numerical boundary edge, even if a 16-column block uses its highest vertex for both output ports: to coincide, the other block would have to use its lowest vertex as its selector input. A downward selector link cannot coincide either, since its output is at an odd local position and the numerical bottom is even locally. The unchanged bottom singleton cannot acquire a shared boundary edge for the same input-port reason. At the top singleton the only possible collision would come from the old penultimate column, but that selector edge was excluded by the old strict-weight condition. This also keeps every new weight below the new target. Finally, all pairs are traversed from low to high, inter-block selector edges join opposite global parities, the selector remains one simple cycle, and each interior new column has an internal common edge, so its simple degree is at most three.

The certificates independently check all \(2^{15}+2^{21}\) local subsets against the arithmetic and verify the three sphere rotation systems by counting directed face walks. An independent integration check of 91 small planar inputs exercised both blocks, preserved every structural restriction, and checked both positive lifts against the exact integer sum. The linear map also retains the conditional square-root column-exponent lower bound from Note 11; the planar separator upper bound still applies. These are statements about this restricted problem, not an unconditional time lower bound.

<details>
<summary>Arithmetic and disk certificates (JavaScript)</summary>

~~~js
const assert = (x) => { if (!x) throw Error("certificate failed"); };
const P = [[6,5,4,3,2,1,0,7], [5,10,0,9,8,3,7,6,4,2,1]];
const wanted = [2,7,11,12];
const witness = [[28867,19504,17164,781], [902924,1098508,1051847,835776]];
const certificates = ["1,16,3;0,2,14;1,3,5;2,0,4;3,7,5;4,6,2;5,7,9;6,4,8;7,11,9;8,10,6;9,11,13;10,8,12;11,19,13;12,14,10;13,15,1;14,18,17;17,20,19,0;15,18,20,16;19,20,17,15;16,20,18,12;18,19,16,17","1,16,3;0,2,14;1,3,5;2,0,4;3,7,5;4,6,2;5,7,9;6,4,8;7,11,9;8,10,6;9,11,13;10,8,12;11,17,13;12,14,10;13,15,1;14,18,19;17,0,19,20;18,12,16,20;15,17,20,19;16,15,18,20;19,18,17,16","1,21,22;0,2,18;1,3,5;2,25,4;3,9,5;4,6,2;5,7,17;6,8,14;7,9,13;8,4,10;9,24,11;10,20,12;11,15,13;12,14,8;13,15,7;14,12,16;15,19,17;16,18,6;17,19,1;18,16,20;19,11,21;20,23,0;23,26,25,0;21,24,26,22;25,26,23,10;22,26,24,3;24,25,22,23"];
const orders = [[0,1,3,2], [0,2,1,3], [0,1,2,3]];
for (const [j,p] of P.entries()) {
  const Q=p.flatMap(i=>[2*i,2*i+1]), K=Q.length;
  assert(new Set(Q).size===K && Q[0]!==0);
  assert(j===0 ? Q.at(-1)===K-1 : Q.at(-1)!==K-1);
  const W=Q.slice(1).map((b,i)=>(1<<b)+(1<<Q[i]));
  assert(p.slice(1).every((v,i)=>v!==p[i]+1));
  const rows=new Map(), tally=Array(16).fill(0);
  for(let i=0;i<16;i++){
    const [C,A,D,B]=[3,2,1,0].map(h=>i>>h&1);
    const s=((1<<K)-1)/3+(D<<K)-C-(A<<Q[0])-(B<<Q.at(-1));
    assert(!rows.has(s));rows.set(s,i);
  }
  const sums=new Uint32Array(1<<W.length);
  for(let m=0;m<sums.length;m++){
    const t=m&-m;
    if(m)sums[m]=sums[m^t]+W[31-Math.clz32(t)];
    const i=rows.get(sums[m]);
    if(i!==undefined){assert(witness[j][wanted.indexOf(i)]===m);tally[i]++;}
  }
  assert(tally.every((v,i)=>v===Number(wanted.includes(i))));
}
for(const [j,O] of orders.entries()){
  const Q=P[Number(j===2)].flatMap(i=>[2*i,2*i+1]), K=Q.length;
  const L=[0,K-1,Q[0],Q.at(-1)];
  const R=certificates[j].split(';').map(s=>s.split(',').map(Number));
  const expected=new Set(), edge=(u,v)=>[Math.min(u,v),Math.max(u,v)].join(',');
  const add=(u,v)=>expected.add(edge(u,v));
  for(let i=1;i<K;i++){add(i-1,i);add(Q[i-1],Q[i]);}
  for(let i=0;i<4;i++){add(K+i,L[O[i]]);add(K+i,K+(i+1)%4);add(K+i,K+4);}
  const darts=new Set();
  for(let u=0;u<R.length;u++)for(const v of R[u]){
    assert(expected.has(edge(u,v)) && R[v].includes(u) && !darts.has(u+','+v));
    darts.add(u+','+v);
  }
  assert(R.length===K+5 && darts.size===2*expected.size);
  let faces=0;
  while(darts.size){
    const first=darts.values().next().value;
    let [u,v]=first.split(',').map(Number);
    do{
      assert(darts.delete(u+','+v));
      [u,v]=[v,R[v][(R[v].indexOf(u)+1)%R[v].length]];
    }while(u+','+v!==first);
    faces++;
  }
  assert(R.length-expected.size+faces===2);
  console.log({K,O,faces,witness:witness[Number(j===2)]});
}
~~~

</details>

## A local obstruction to parity and matchgates

The four-leg signature of an isolated shared pair cannot be made even or odd by independently changing the binary basis on each of its four legs (over the complex numbers, or any field of characteristic different from two). In particular, changing the bases of the carry and selector wires cannot make the **individual pair** a matchgate signature: fixed support parity is necessary for such signatures, regardless of the port order. See [Cai and Gorenstein, *Matchgates Revisited*, Section 2](https://theoryofcomputing.org/articles/v010a007/). This only rules out this local strategy; it does not rule out grouping factors, other algorithms, or transformations that are not independent invertible changes of the four binary bases.

In the order \((c,a,d,b)\), the equation \(d-c=a+2b-1\) gives the support \(0011,0100,1000,1110\), with every coefficient one. Flip the first, second, and fourth bits. In this basis let the tensor be
\[
  T=|1110\rangle+|1001\rangle+|0101\rangle+|0011\rangle .
\]
There are three weight-two terms, one on each of the first three legs paired with the fourth. The remaining term uses all of the first three legs without the fourth. The same argument applies to the opposite phase by the previously described bit complementation.

**All product symmetries.** Suppose invertible matrices \(P_1,\ldots,P_4\) satisfy \((\bigotimes_i P_i)T=\lambda T\) for some nonzero \(\lambda\). For each pair \((i,4)\), \(i=1,2,3\), contract those two legs with a covector and regard the result as a linear map to the other two legs. The \(00\) column vanishes. The other three columns are independent: up to exchanging the first three legs, they are \(|01\rangle+|10\rangle, |11\rangle, |00\rangle\), respectively for columns \(01,10,11\). Thus each kernel is the line spanned by \(\langle00|\). The product symmetry preserves each such kernel under composition with \(P_i\otimes P_4\). Since the spanning covector is decomposable, the \(\langle0|\) line on each of the four legs is preserved. Therefore every \(P_i\) is lower triangular.

Up to nonzero local scalars write \(P_i=\left(\begin{smallmatrix}1&0\\r_i&s_i\end{smallmatrix}\right)\), \(s_i\ne0\). Comparing the three weight-two coefficients gives \(\lambda=s_1s_4=s_2s_4=s_3s_4\), so \(s_1=s_2=s_3=s\). The coefficient of \(1110\) gives \(\lambda=s^3\), because the three weight-two terms already contain the fourth leg and cannot contribute there. Consequently \(s_4=s^2\). The three weight-three coefficients that contain the fourth leg must vanish; they give \(r_1+r_2=r_1+r_3=r_2+r_3=0\). Since the characteristic is not two, \(r_1=r_2=r_3=0\). Finally the coefficient of \(1111\) is \(s^3r_4\) and must vanish, giving \(r_4=0\). Conversely, these diagonal matrices do multiply every supported entry by \(s^3\). This lists the entire product symmetry group modulo the four local scalars.

If a change of basis made \(T\) supported on a single parity, the transformed tensor would be an eigenvector of \(Z^{\otimes 4}\) for \(Z=\operatorname{diag}(1,-1)\). Conjugating back would give a product symmetry with local eigenvalue ratio \(-1\) on **every** leg. The ratios in the classification are \(s,s,s,s^2\), so the first three would require \(s=-1\) and the fourth would then have ratio \(+1\), a contradiction. The surviving symmetry is a weighted one: each supported tuple has weight \(3\) when the fourth leg is counted twice.

The proof is algebraic. As separate checks below, exhaust all \(24^4=331776\) projective matrix tuples over \(\mathbb F_3\) and all \(20^4=160000\) lower-triangular projective tuples over \(\mathbb F_5\), finding precisely the predicted \(2\) and \(4\) symmetries respectively.

<details>
<summary>Finite-field cross-check (JavaScript)</summary>

~~~js
const support=[14,9,5,3], bits=(n,i)=>n>>(3-i)&1;
const check=p=>{
 const G=[];
 for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++){
   const k=[a,b,c,d].find(x=>x);if((p>3 && b!==0)||k!==1 || (a*d-b*c)%p===0)continue;
   G.push([a,b,c,d]);
 }
 const out=[];
 for(const a of G)for(const b of G)for(const c of G)for(const d of G){
   const f=n=>support.reduce((s,k)=>s+a[2*bits(n,0)+bits(k,0)]*
     b[2*bits(n,1)+bits(k,1)]*c[2*bits(n,2)+bits(k,2)]*
     d[2*bits(n,3)+bits(k,3)],0)%p;
   const lead=f(14);
   if(!lead||f(9)!==lead||f(5)!==lead||f(3)!==lead)continue;
   if(Array.from({length:16},(_,i)=>i).some(i=>!support.includes(i)&&f(i)))continue;
   out.push([a,b,c,d]);
 }
 if(out.length!==p-1 || out.some(([a,b,c,d])=>[a,b,c,d].some(([x,y,z,t],i)=>
 x!==1||y||z||t!==(i===3?a[3]**2%p:a[3]))))throw Error("unexpected stabilizer");
 console.log({p,localMatrices:G.length,productTuples:G.length**4,projectiveSymmetries:out.length});
};
check(3);check(5);
~~~

</details>

## Tree groupings still obstruct single parity

Group any nonempty collection of isolated-pair tensors, using only carry output-to-input and selector output-to-input wires, and assume its internal **wire graph** is a tree. The assertion refers to the wire graph, not to the underlying simple graph after collapsing parallel wires. Leave every unused port as an open binary leg; do not attach boundary singleton constraints. No independent invertible changes of basis on the open legs can put the grouped tensor on a single parity, over any field of characteristic different from two. In particular, replacing any such group by one matchgate via those changes of basis fails the parity condition.

**Lifting symmetries across a cut.** Each isolated-pair tensor has rank two on each one-leg versus three-leg split, by its four listed support entries. For an internal wire, delete the wire and view either resulting component as a linear map \(Q\) from its cut leg into the tensor product of its open legs. This map is injective: root the component at the cut, use one-leg rank two at the root, and substitute the injective maps of its child branches recursively. Tensor products of injections are injective. The two sides of the cut have full rank, so the column space of the entire grouped tensor flattened across the cut is exactly \(\operatorname{im}Q\) on that side. This is the ordinary edge-cut argument for a tree tensor network; see [Shi, Duan and Vidal](https://arxiv.org/abs/quant-ph/0511070) for the corresponding Schmidt-rank viewpoint.

Suppose a basis change put the grouped tensor on a single parity. Conjugate the parity operator back to the original bases. This gives on every open leg an involution \(P\) similar to \(\operatorname{diag}(1,-1)\), and their product takes the grouped tensor to itself up to sign. On either side of any cut, the product of those involutions preserves the column space \(\operatorname{im}Q\): the product on the other side is invertible and only combines its columns. Thus the product on this branch induces a matrix \(J\) on its cut leg. Explicitly, \(P_{\mathrm{branch}} Q=QJ\); injectivity and \(P_{\mathrm{branch}}^2=I\) imply \(J^2=I\).

At each individual vertex, write the grouped tensor as that vertex tensor embedded by the product of all its branch maps \(Q\) and identities on its own open legs. Substituting \(P_{\mathrm{branch}}Q=QJ\) and cancelling this injective embedding shows that the vertex tensor is an eigenvector of a product of four involutions: an induced \(J\) on each internal leg and an original \(P\) on each open leg. Use the actual cut-wire pairing in these maps; an invertible binary relabeling on a cut can be absorbed into \(Q\) without changing the argument.

**The free selector output.** By the previous classification, the four local eigenvalue ratios in \((c,a,d,b)\) are \(s,s,s,s^2\) in the normalized bases. Since each local matrix is an involution, \(s^2=1\). Its selector output matrix is therefore scalar. On the other hand, with \(m\) vertices there are \(m\) selector outputs but only \(m-1\) internal wires, each consuming at most one selector output. At least one selector output is an open leg. On that leg \(P\) has ratio \(-1\) and is not scalar. This contradicts the local classification.

The proof does not cover clusters with cycles or additional constraints such as pinned legs. Nor does it rule out direct computation of tree blocks: the obstruction concerns a particular route to representing their open tensors, not the cost of tree contraction. The check below assembles 2,141 growing port-labeled trees of up to five vertices, tests 8,308 edge cuts, and compares each complete support size against its directly reconstructed cut support. Counts include different growth labelings, not isomorphism classes. In each nontrivial branch the two cut-bit supports are nonempty and disjoint, an independent rank-two check for these examples.

<details>
<summary>Sparse contraction and cut checks (JavaScript)</summary>

~~~js
const support=[3,4,8,14]; // c,a,d,b, all in their original wire bases
const assert=x=>{if(!x)throw Error("tree check failed");};
const ar=[[],[],[],[],[],[]];
let trees=0,cuts=0,local=0;
function test(n){
 const adj=Array.from({length:n},()=>Array(4).fill(null));
 for(const [u,i,v,j] of ar[n]){
  adj[u][i]=[v,j];adj[v][j]=[u,i];
 }
 const bit=(x,j)=>x>>(3-j)&1;
 const env=(u,from=-1)=>{
  const son=adj[u].map(z=>!z||z[0]===from?null:env(z[0],u));
  const port=adj[u].findIndex(z=>z&&z[0]===from);
  const K=[new Set(),new Set()];
  for(const s of support){
   let words=[""];
   for(let j=0;j<4;j++){
    if(j===port)continue;
    const q=son[j]?Array.from(son[j][bit(s,j)]):[String(bit(s,j))];
    words=words.flatMap(a=>q.map(b=>a+b));
   }
   for(const w of words)K[port<0?0:bit(s,port)].add(w);
  }
  if(port>=0){
    assert(K.every(a=>a.size>0) && !Array.from(K[0]).some(x=>K[1].has(x)));
    local++;
  }
  return K;
 };
 const W=env(0)[0];assert(W.size && Array.from(W).every(x=>x.length===2*n+2));
 assert(adj.some(x=>x[3]===null));
 for(const [u,_,v] of ar[n]){const L=env(u,v),R=env(v,u);assert(L[0].size*R[0].size+L[1].size*R[1].size===W.size);cuts++;}
 trees++;
 if(n===5)return;
 for(let u=0;u<n;u++)for(const [i,j] of [[0,2],[2,0],[1,3],[3,1]])if(adj[u][i]===null){
  ar[n+1]=[...ar[n],[u,i,n,j]];
  test(n+1);
 }
}
test(1);
console.log({trees,cuts,injectiveMapsTested:local});
~~~

</details>

## Parallel-wire runs: parity returns, but rank excludes a matchgate

There is a sharp limit to the preceding tree argument. A chain of three consecutive isolated-pair tensors, with a carry wire and a selector wire between each neighboring pair, can have a pure even signature. This chain has parallel internal wires and is not a tree in the sense above. Nevertheless **no nonempty run of these doubly connected consecutive pairs is a four-leg matchgate under independent invertible binary bases**, regardless of its external port order.

In the shared-matching class, a selector edge between consecutive pairs cannot point numerically forward: it would directly join the high vertex of the earlier pair to the low vertex of the next, creating a new common edge. Orient the selector segments as before. The allowed parallel wire therefore points backward along the chain, opposite to the carry. A single tensor, written with the two low-side ports \((c,b)\) first and the high-side ports \((d,a)\) second, has transfer matrix \(Q\). Use ordinary integer matrix multiplication to contract these chains. Its directed state transitions are
\[
 00\to01,\qquad 01\to10,\qquad 10\to00,\qquad 10\to11,
\]
with \(11\) having no exit. Any positive-length walk stays on the three-state cycle, except that it can take the edge to \(11\) on its final step. For each length this gives three cycle-to-cycle walks and one exit walk, each with a distinct ordered endpoint pair. In particular \(Q^{k+3}=Q^k\) for \(k\ge1\). Directly, the support of \(Q^k\) in \((c,b,d,a)\) order is:

| \(k\bmod3\) | Boundary strings of coefficient one |
|---:|:---|
| 1 | \(0001,0110,1000,1011\) |
| 2 | \(0010,0100,0111,1001\) |
| 0 | \(0000,0011,0101,1010\) |

All other coefficients vanish. The last row is pure even, not merely even after an unknown change of basis. Such a run occurs in the legal width-12 selector cycle \((0,11,2,1,4,3,6,5,8,7,10,9)\), for instance on the three pairs on columns \(1,\ldots,6\). The example is planar: place the numerical path on a line and put the chords \((2,11),(3,6),(7,10)\) on one side and all the remaining selector chords on the other; no two chords assigned the same side interlace.

**Rank, not parity, distinguishes this example from a matchgate.** For every row of the table and each of the three ways to divide the four ports into two pairs, the \(4\)-by-\(4\) flattening has determinant zero and a \(3\)-by-\(3\) minor equal to \(1\) or \(-1\). Independent invertible changes of basis multiply a flattening on the left and right by invertible matrices, so all three ranks stay equal to three.

For a planar four-port matchgate, fix the cyclic boundary order \(1,2,3,4\). By [the matchgate identities of Cai and Gorenstein, Theorem 2.1 and the parity argument immediately after it](https://theoryofcomputing.org/articles/v010a007/), the tensor is of one parity, and a single-bit flip preserves those identities. For an even tensor, split the flattening \(12\,|\,34\) into its two parity blocks \(E,O\), each \(2\)-by-\(2\). The four-port matchgate identity in this order reads
\[
 T_{0000}T_{1111}-T_{0011}T_{1100}
 +T_{0101}T_{1010}-T_{0110}T_{1001}=0 .
\]
This is \(\det E+\det O=0\). Either both determinants vanish, and the total rank is at most two, or both are nonzero and the total rank is four. The odd case follows by flipping a single bit, which also preserves flattening rank. In particular the consecutive-pair split of a matchgate cannot have rank three. The run has rank three for **every** split, so choosing a different cyclic order cannot avoid the obstruction.

The checker directly contracts chains of length one through eight and checks all three integer flattenings. As an arithmetic control it also checks a forward-oriented selector, which is not an allowed parallel run in the shared-matching class. The result does not cover arbitrary cyclic clusters or arbitrary transformations acting jointly on several boundary legs.

<details>
<summary>Transfer and rank checks (JavaScript)</summary>

~~~js
const assert=x=>{if(!x)throw Error("parallel run failed");};
const rows=["0011","0100","1000","1110"];
const partitions=[[0,1],[0,2],[0,3]];
const det=A=>A.length===1?A[0][0]:A[0].reduce((z,x,j)=>z+(-1)**j*x*det(A.slice(1).map(a=>a.filter((_,k)=>k!==j))),0);
const flatten=(s,P)=>{
 const Q=[0,1,2,3].filter(i=>!P.includes(i)), A=Array.from({length:4},()=>Array(4).fill(0));
 for(const w of s)A[parseInt(P.map(i=>w[i]).join(""),2)][parseInt(Q.map(i=>w[i]).join(""),2)]++;
 return A;
};
const unitMinor=A=>A.some((_,i)=>A.some((_,j)=>Math.abs(det(A.filter((_,k)=>k!==i).map(a=>a.filter((_,k)=>k!==j))))===1));
const expected=[
 [["0011","0100","1000","1110"],["0010","0111","1011","1100"],["0000","0110","1010","1111"]],
 [["0001","0110","1000","1011"],["0010","0100","0111","1001"],["0000","0011","0101","1010"]]
];
let checks=0,transfers=0;
for(const opposite of [false,true]){
 for(let k=1;k<=8;k++){
  const S=[];
  const visit=(prev,first,depth)=>{
   if(depth===k){
    S.push(first[0]+first[opposite?3:1]+prev[2]+prev[opposite?1:3]);return;
   }
   for(const t of rows){
    if(prev&&(prev[2]!==t[0]||(opposite?prev[1]!==t[3]:prev[3]!==t[1])))continue;
    visit(t,first??t,depth+1);
   }
  };
  visit(null,null,0);
  assert(JSON.stringify(S.sort())===JSON.stringify(expected[Number(opposite)][(k-1)%3]));
  for(const P of partitions){const M=flatten(S,P);assert(det(M)===0&&unitMinor(M));checks++;}
  transfers++;
 }
}
console.log({transfers,rankThreeChecks:checks});
~~~

</details>

## Compressing parallel runs: period three for counts, six for plane graphs

In the bipartite shared-matching class, divide the \(m\) numerical pairs into maximal runs of consecutive pairs joined at every gap by a backward selector wire. Count an isolated pair as a run of length one. If there are \(r\) runs, there is a parsimonious reduction to at most \(4r\) pairs in the same class. If the input is planar, a slightly longer reduction to at most \(7r\) pairs also preserves planarity. The \(4r\)-pair rule itself need not preserve planarity.

On each of the two directed selector paths, the pairs of a run form one consecutive descending interval. Replace that interval by a descending interval of \(k'\) pairs, allocating the new numerical pair positions in the original run order. Leave length one unchanged. For \(k\ge2\), use \(k'=2+((k-2)\bmod 3)\) in general and \(k'=2+((k-2)\bmod 6)\) to preserve planarity. Preserve every selector connection between intervals and singletons. Keeping length at least two for a nonsingleton run matters: its selector exits at its numerically lowest pair and enters at its highest, so collapsing both endpoints can introduce new common edges. For example, take four descending pairs on one selector path and no pairs on the other; naively replacing the four pairs by one creates both bottom and top common edges.

The new graph is a simple selector cycle with bipartite edges and a numerical path. Its only common edges are the designated pairs. In detail, a selector edge between two runs goes from the **low pair** of the source run to the **high pair** of the destination run, and from a high column to a low column. It could be a common edge only if the source precedes the destination numerically, the intervals touch in numerical order, and both intervals have length one. Those conditions are unchanged. Likewise, the edge from the bottom singleton could become common only if it enters the lowest numerical run and that run is a singleton. The edge into the top singleton could become common only if it leaves the highest run and that run is a singleton. The direct singleton-to-singleton link, if present, is retained. The highest two columns thus have no common edge; the alternating target still exceeds every individual weight. The simple degree bound follows since each nonsingleton column is in a retained shared pair. Maximality is unchanged: a reverse link that could extend a run would already have connected the same two adjacent intervals. Therefore either reduction is idempotent on this ordered representation.

The carry and backward selector bits on a run's boundaries are unchanged as abstract variables. The replacement preserves \(Q^k\) by period three, and every supported boundary setting uniquely determines the internal states in either run. Together with the singleton equations, this gives a bijection of solutions, including the identity on the corresponding external selector bits. No change of numerical scales at the replaced indices is required as extra data: the new weights are defined directly from the renumbered cycle and the new target alternates from column zero.

**Planarity for the period-six rule.** Across each internal gap the numerical edge joins the earlier high column to the later low column; the reverse selector edge joins the earlier low column to the later high column. They are two disjoint connections. Inside any odd-length subrun, these connections form two disjoint zigzag paths, one from its first low column to its last low column, the other from first high to last high. Contract the two paths separately. The shared pair edges give at least one edge between the two remaining vertices; keep just one. All boundary attachments now agree with a single pair. To reach \(k'\) for the period-six rule, perform this contraction on a prefix of \(k-k'+1\) pairs, which is odd; its other \(k'-1\) pairs stay untouched. This proves that the reduced simple graph is a minor of the original. It establishes planarity without needing a rotation system as input.

**Why period three alone is insufficient for plane layouts.** Take \(m=5\), with one selector path visiting all five pairs in numerical reverse order and the other going directly from \(0\) to \(11\). On the selector cycle, the numerical chords \((0,1),(4,5),(8,9)\) can be drawn on one side and \((2,3),(6,7),(10,11)\) on the other. The period-three replacement has two reverse pairs and cycle \((0,3,4,1,2,5)\); its three numerical chords join opposite vertices of this cycle, giving \(K_{3,3}\). Both represent exact counts, but the smaller one is not planar.

Consequently, after polynomial preprocessing, the two-half counter above takes \(O^*(2^{2r})\) time in general. For planar inputs, the separator algorithm in Note 11 takes \(2^{O(\sqrt r)}\operatorname{poly}(N)\) time on the period-six reduction. The parameter here is the number of maximal runs, not the number of shared edges. Neither bound improves the known worst-case width exponent when most runs are short.

The following checker plants descending runs, shuffles them onto the two selector paths, and checks both reductions for legality and idempotence. For small inputs it counts solutions independently by exact integer subset sums. Planarity is tested directly on the Hamiltonian selector cycle: the other edges can be drawn inside or outside, and chords with interlaced endpoints must use opposite sides. Thus the crossing graph of chords must be bipartite and this condition is sufficient.

<details>
<summary>Executable compression and planarity checks (JavaScript)</summary>

~~~js
const assert=b=>{if(!b)throw Error("run compression check")};
const ord=n=>Array.from({length:n},(_,i)=>i);
const pack=(m,A,B)=>{
 const one=P=>[0,...P.flatMap(j=>[2*j+1,2*j+2]),2*m+1];
 return [m,one(A),one(B)];
};
function edges(A,B){
 return [A,B].flatMap(P=>P.slice(1).map((v,i)=>[P[i],v]));
}
function legal([m,A,B]){
 const n=2*m+2;
 const E=edges(A,B);
 return E.length===n && [...A.slice(1,-1),...B.slice(1,-1)].sort((a,b)=>a-b).every((v,i)=>v===i+1)
  && E.every(([a,b])=>(a^b)&1)
  && E.filter(([a,b])=>Math.abs(a-b)===1).length===m
  && !E.some(([a,b])=>Math.min(a,b)===n-2&&Math.max(a,b)===n-1);
}
function reduce(m,A,B,period){
 const next=new Set([A,B].flatMap(P=>P.slice(1).map((v,i)=>P[i]-v===1?v:-1)));
 const map=ord(m).map(()=>-1);
 let n=0,runs=0;
 for(let i=0;i<m;){
  let j=i+1;while(j<m&&next.has(j-1))j++;
  const k=j-i===1?1:2+(j-i-2)%period;
  for(let d=j-k;d<j;d++)map[d]=n++;
  runs++;i=j;
 }
 const relabel=P=>P.filter(x=>map[x]>=0).map(x=>map[x]);
 return [n,relabel(A),relabel(B),runs];
}
function arithmetic([m,A,B]){
 const E=edges(A,B).map(([a,b])=>(1n<<BigInt(a))+(1n<<BigInt(b)));
 const target=ord(2*m+2).reduce((s,i)=>s+(BigInt(i&1)<<BigInt(i)),0n);
 const sums=L=>L.reduce((s,x)=>s.concat(s.map(a=>a+x)),[0n]);
 const k=E.length>>1, left=new Map();
 for(const x of sums(E.slice(0,k)))left.set(x,(left.get(x)||0)+1);
 return sums(E.slice(k)).reduce((s,x)=>s+(left.get(target-x)||0),0);
}
function planar([m,A,B]){
 const cycle=A.concat(B.slice(1,-1).reverse()), pos=new Map(cycle.map((v,i)=>[v,i]));
 const E=ord(2*m+1).filter(j=>!edges(A,B).some(([a,b])=>Math.min(a,b)===j&&Math.max(a,b)===j+1))
 .map(j=>[pos.get(j),pos.get(j+1)].sort((a,b)=>a-b));
 const X=E.map(([a,b],i)=>E.flatMap(([c,d],j)=>(a<c&&c<b&&b<d)||(c<a&&a<d&&d<b)?[j]:[]));
 const colors=E.map(()=>-1);
 for(let i=0;i<X.length;i++)if(colors[i]<0){
  colors[i]=0;const queue=[i];
  for(let k=0;k<queue.length;k++)for(const j of X[queue[k]]){
   if(colors[j]===colors[queue[k]])return null;
   if(colors[j]<0){colors[j]=1-colors[queue[k]];queue.push(j);}
  }
 }
 return ord(2).map(c=>E.filter((e,i)=>colors[i]===c).map(([a,b])=>[cycle[a],cycle[b]]));
}
let planarChecks=0, witness=null;
let nTest=0,arithmeticTest=0,shrink3=0,shrink6=0,positives=0,seed=1730547;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>0)%n;
for(let m=2;m<=28;m++)for(let trial=0;trial<200;trial++){
 const runs=[];
 for(let i=0;i<m;){
  const k=Math.min(m-i,1+rand(12));
  runs.push(ord(k).map(j=>i+k-j-1));i+=k;
 }
 for(let i=runs.length-1;i>0;i--){const j=rand(i+1);[runs[i],runs[j]]=[runs[j],runs[i]];}
 const split=rand(runs.length+1), A=runs.slice(0,split).flat(), B=runs.slice(split).flat();
 const src=pack(m,A,B);if(!legal(src))continue;
 const counts=[];
 for(const p of [3,6]){
  const [m2,A2,B2,r]=reduce(m,A,B,p);
  assert(legal(pack(m2,A2,B2))&&m2<=(p+1)*r&&(m-m2)%p===0);
  assert(JSON.stringify(reduce(m2,A2,B2,p).slice(0,3))===JSON.stringify([m2,A2,B2]));
  const plane=planar(src);
  if(plane){const reduced=planar(pack(m2,A2,B2));if(p===6){assert(reduced);planarChecks++;}
   if(p===3&&!reduced&&(!witness||m<witness.m))witness={m,A,B,m2,A2,B2,plane};}
  if(m2<m){if(p===3)shrink3++;else shrink6++;}
  if(m<=12)counts.push(arithmetic(pack(m2,A2,B2)));
 }
 if(m<=12){const c=arithmetic(src);assert(counts.every(x=>x===c));positives+=c>0;arithmeticTest++;}
 nTest++;
}
assert(planar(pack(5,[4,3,2,1,0],[])) && !planar(pack(2,[1,0],[])));
assert(arithmetic(pack(5,[4,3,2,1,0],[]))===arithmetic(pack(2,[1,0],[])));
console.log({nTest,arithmeticTest,shrink3,shrink6,positives,planarChecks,witness});
~~~

</details>

## Optimal mixed-length replacements for planar inputs

The period-six rule keeps every run's original parity. That is sufficient but can be unnecessarily restrictive. Within the replacement family above, there is an exact characterization of **all** choices of shortened run lengths that preserve planarity, and an example where mixing the two parities removes six more pairs than the period-six rule.

Use the selector cycle as the boundary circle. The numerical edges not shared with it form a perfect matching of all \(2m+2\) columns, so each becomes a chord. Of these chords, mark the \(r+1\) **boundary chords** at the bottom, top, and gaps between maximal numerical runs. All other chords are internal to a particular run. Let \(z_0,\ldots,z_r\) denote the pages of the boundary chords, numbered in numerical order, with two pages numbered zero and one.

The order of the boundary chord endpoints on the selector cycle is independent of the replacement lengths: a nonsingleton run's top terminal comes before its bottom terminal along its directed selector path, and a singleton is unchanged. For each pair of interlaced boundary chords impose \(z_i\oplus z_j=1\). These constraints are unchanged by compression.

Inside a run with \(k\ge2\) pairs, the crossing graph of its \(k-1\) internal chords is a path. Indeed, along the descending selector segment, a chord joins position \(2j\) to \(2j+3\), starting with position zero. It interlaces only the preceding and the following internal chord. The two boundary chords incident to the run have terminal positions \(1\) and \(2k-2\). Their other endpoints are outside the segment; thus each interlaces exactly its nearest internal chord, and no other external chord interlaces an internal one. For \(k=2\), both boundary chords interlace the sole internal chord. The full crossing graph is therefore the graph on the boundary chords plus, for each nonsingleton run, a path of \(k\) edges between its adjacent boundary chords. A singleton has no such path; any interlacing of its two boundary chords is already included. The selector path traversed in reverse order when assembling the circle gives the same interlacing.

A candidate list of lengths is planar **if and only if** its boundary colors satisfy the fixed crossing constraints and \(z_{i-1}\oplus z_i=k_i'\bmod2\) for every nonsingleton run \(i\). A coloring extends along the internal crossing paths if these equations hold. Two pages of noninterlacing chords then give a plane drawing directly.

**Optimize exactly.** For a run of original length \(k\ge2\), let \(s=2+((k-2)\bmod3)\). Only \(s\) and \(s+3\) can be optimal, and omit \(s+3\) if it exceeds \(k\). Larger lengths of a given parity never help. Solve the fixed XOR equations from boundary interlacings and the runs with only one allowed parity. Each connected component of those equations has a base coloring and a free flip. Each two-option run becomes an edge between the components of its two boundary colors, possibly a loop. A flip assignment chooses the shortest length consistent with the boundary coloring and pays three extra pairs for each disfavored parity. Thus the exact optimization is a signed binary-edge objective. With \(q_j\) components of the fixed equations in connected component \(j\) of this flexible-edge graph, enumerating relative flips costs \(O^*(\sum_j 2^{q_j-1})\); this is an optional width optimizer, not a replacement for the polynomial period-six preprocessing in the separator bound. There are exactly \(2^{\sum_j(q_j-1)}\) feasible lists of parity-minimal lengths when the fixed equations are consistent: two assignments produce the same list exactly when their difference is constant on each flexible component. The specialized [polynomial optimizer below](#the-mixed-width-optimizer-is-polynomial) improves the enumeration bound for graphs arising from legal layouts.

**An extra invariant.** In any legal layout each numerical chord joins opposite parities on the selector cycle. The number of matching endpoints strictly between its endpoints along either arc is therefore even. Each chord entirely inside that arc consumes two endpoints; each crossing chord consumes one. Every vertex of the chord crossing graph consequently has even degree. Suppressing internal crossing paths, contracting the fixed XOR components, and removing loops preserves even degree, so the flexible-edge graph is Eulerian in the sense that all degrees are even. Changing a feasible coloring changes the choices on a cut of this graph, necessarily an even number of edges. Hence the total length of any two planar replacements in this family differs by a multiple of **six**, even though particular runs can change by three.

**A strict improvement.** Use five runs of lengths \((7,7,5,5,5)\) in numerical order, and place the descending runs in order \((5,2,3,4,1)\) on one selector path. The other path is empty. The only boundary interlacings are (0,5), (1,2), (1,4), (2,3), and (3,4). Thus runs 2, 3, and 4 must be odd, and runs 1 and 5 must have the same parity. This gives just two realizable lists of parity-minimal lengths: \((7,7,5,5,5)\) and \((4,7,5,5,2)\). The second reduces \(29\) to \(23\) pairs, or \(60\) to \(48\) columns, and keeps both planarity and the solution count. Uniform mod six retains \(29\) pairs, while uniform mod three yields a nonplanar graph of \(14\) pairs. The example asserts neither minimality of the source nor optimality outside this replacement family.

The checker compares the signed equations to full Hamiltonian-cycle two-page tests for 15,301 candidate lists from 4,321 legal sampled layouts. The separately specified example checks both realizable lists and the strict improvement. To run it, prepend the preceding checker's definitions up through `planar` (stop before `let planarChecks`).

<details>
<summary>Executable mixed-length check (JavaScript)</summary>

~~~js
function intervals(m,A,B){
 const back=new Set([A,B].flatMap(P=>P.slice(1).flatMap((v,i)=>P[i]===v+1?[v]:[])));
 const cut=[0];for(let j=1;j<=m;j++)if(!back.has(j-1))cut.push(j);
 return cut;
}
function applyLengths(A,B,cut,ks){
 const map=[];let n=0;
 for(let i=0;i<ks.length;i++)
  for(let j=cut[i+1]-ks[i];j<cut[i+1];j++)map[j]=n++;
 const refit=P=>P.filter(x=>map[x]!==undefined).map(x=>map[x]);
 return pack(n,refit(A),refit(B));
}
function solveRuns(m,A,B){
 const cut=intervals(m,A,B),r=cut.length-1, L=ord(r).map(i=>cut[i+1]-cut[i]);
 const small=L.map(k=>k===1?1:2+(k-2)%3);
 const free=L.map((k,i)=>k>=small[i]+3);
 const [,P,Q]=pack(m,A,B);
 const cycle=P.concat(Q.slice(1,-1).reverse()),pos=new Map(cycle.map((v,i)=>[v,i]));
 const E=cut.map(j=>[pos.get(2*j),pos.get(2*j+1)].sort((a,b)=>a-b));
 const X=E.map(()=>[]), add=(i,j,p)=>{X[i].push([j,p]);X[j].push([i,p]);};
 for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){
  const [a,b]=E[i],[c,d]=E[j];
  if(a<c&&c<b&&b<d||c<a&&a<d&&d<b)add(i,j,1);
 }
 for(let i=0;i<r;i++)if(L[i]>=2&&!free[i])add(i,i+1,L[i]&1);
 const group=E.map(()=>-1),colors=E.map(()=>0);
 let g=0;
 for(let i=0;i<E.length;i++)if(group[i]<0){
  group[i]=g++;const queue=[i];
  for(let n=0;n<queue.length;n++)for(const [v,p] of X[queue[n]]){
   const b=colors[queue[n]]^p;
   if(group[v]<0){group[v]=group[i];colors[v]=b;queue.push(v);}
   else if(colors[v]!==b)return {cut,L,small,free,best:Infinity,patterns:0};
  }
 }
 const fixed=small.reduce((a,b)=>a+b,0), vars=ord(r).filter(i=>free[i]);
 const F=Array.from({length:g},()=>[]);
 for(const i of vars){
  const u=group[i],v=group[i+1];
  F[u].push(v);F[v].push(u);
 }
 assert(F.every(L=>L.length%2===0));
 const seen=new Set();let cf=0;
 for(let j=0;j<g;j++)if(!seen.has(j)){
  cf++;seen.add(j);const queue=[j];
  for(let k=0;k<queue.length;k++)for(const v of F[queue[k]])if(!seen.has(v)){seen.add(v);queue.push(v);}
 }
 const flip=Array(g).fill(0);
 let best=Infinity,patterns=new Set(), winner=null;
 function rec(j){
  if(j===g){
   const ks=small.slice();
   for(const i of vars){
    const p=colors[i]^colors[i+1]^flip[group[i]]^flip[group[i+1]];
    if(p!==(ks[i]&1))ks[i]+=3;
   }
   const n=ks.reduce((a,b)=>a+b,0);
   if(n<best){best=n;winner=ks;}
   patterns.add(ks.join(','));
   return;
  }
  flip[j]=0;rec(j+1);if(j>0){flip[j]=1;rec(j+1);}
 }
 rec(0);
 assert(patterns.size===2**(g-cf));
 assert(new Set([...patterns].map(x=>x.split(',').reduce((s,k)=>s+Number(k),0)%6)).size===1);
 return {cut,L,small,free,best,patterns:patterns.size,winner,set:patterns};
}
let seed=34165382,trials=0,all=0,nPlanar=0,mixed=0,improve=0,maxPatterns=0,alt=null,picked=null;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>8)%n;
for(let m=2;m<=28;m++)for(let t=0;t<180;t++){
 const chains=[];
 for(let i=0;i<m;){
  const k=Math.min(m-i,1+rand(10));
  chains.push(ord(k).map(j=>i+k-j-1));i+=k;
 }
 for(let i=chains.length-1;i>0;i--){const j=rand(i+1);[chains[i],chains[j]]=[chains[j],chains[i]];}
 const l=rand(chains.length+1),A=chains.slice(0,l).flat(),B=chains.slice(l).flat();
 const src=pack(m,A,B);if(!legal(src))continue;
 const G=solveRuns(m,A,B),{cut,L,small,free,best,patterns,winner,set}=G;
 if(cut.length>13)continue; // bounded exhaustive verifier
 const ks=small.slice();let expBest=Infinity,count=0;
 function check(i){
  if(i===ks.length){
   const dst=applyLengths(A,B,cut,ks);assert(legal(dst));
   const ok=!!planar(dst);
   assert(Boolean(set?.has(ks.join(',')))===ok);all++;
   if(ok){expBest=Math.min(expBest,dst[0]);count++;}
   return;
  }
  ks[i]=small[i];check(i+1);
  if(free[i]){ks[i]+=3;check(i+1);}
 }
 check(0);assert(expBest===best&&patterns===count);
 const sourcePlanar=!!planar(src);assert(!sourcePlanar||Number.isFinite(best));nPlanar+=Number(sourcePlanar);
 if(sourcePlanar&&patterns>maxPatterns){maxPatterns=patterns;alt={m,A,B,L,winner,patterns,free,available:[...set]};}
 const n3=reduce(m,A,B,3)[0],n6=reduce(m,A,B,6)[0];
 if(sourcePlanar&&best<n6){improve++;mixed+=Number(n3<best);if(!picked||m<picked.m)picked={m,A,B,L,winner,n3,n6,best};}
 trials++;
}
const order=[4,1,2,3,0],lens=[7,7,5,5,5],end=[0];
for(const k of lens)end.push(end.at(-1)+k);
const B=order.flatMap(i=>ord(lens[i]).map(j=>end[i+1]-1-j)),A=[];
const src=pack(29,A,B),g=solveRuns(29,A,B);
assert(legal(src)&&planar(src)&&g.best===23&&g.patterns===2);
const dst=applyLengths(A,B,g.cut,g.winner);
assert(legal(dst)&&planar(dst));
assert(reduce(29,A,B,6)[0]===29&&reduce(29,A,B,3)[0]===14);
assert(g.set.has("4,7,5,5,2")&&g.set.has("7,7,5,5,5"));
console.log({trials,all,nPlanar,mixed,improve,explicitBest:g.best,explicitPatterns:g.patterns});
~~~

</details>

## The mixed-width optimizer is polynomial

The flexible-edge graph defined above is **outerplanar**, including when parallel edges or loops occur. Therefore the minimum width in this replacement family can be found in polynomial time. This uses more than its even-degree property; arbitrary signed objectives on arbitrary even-degree graphs are not the problem being solved here.

**A geometric certificate.** Draw all the numerical chords inside the same convex disk in selector order. This drawing deliberately allows crossings, which are now vertices of the chord arrangement, not crossings in a drawing of the original column graph. Perturb the chord endpoints within their cyclic order to avoid triple intersections. In this arrangement, keep every boundary chord, and the internal chords of every run with a fixed parity. The union corresponding to a single connected component of the fixed XOR equations is connected: an interlacing gives an intersection of two boundary chords, and a fixed run uses its internal crossing path to link its two boundary chords. Two distinct fixed components have disjoint kept unions, since any meeting would be one of their fixed connections.

For each flexible run, use just a path from the intersection with its first boundary chord to the intersection with its last. Follow successive internal chord intersections, using the portion of a chord between consecutive intersections on that path. The path has no other meeting with a kept union, and paths of different flexible runs are internally disjoint: internal chords of different runs do not interlace. The case with a single internal chord uses the interval between its two boundary crossings. Those crossings can be distinct even if both endpoints belong to the same fixed component. Discard all other pieces of flexible chords. The remaining arrangement is a plane graph. Contract each kept union to one vertex and suppress the flexible path subdivisions. This gives exactly the flexible-edge multigraph. Each kept union includes a boundary chord reaching the disk boundary, hence a vertex incident with the outer face. The contractions preserve that incidence; all final vertices are on the outer face. This is an existence proof of the embedding and does not require coordinate arithmetic in the optimizer.

**Two-neighbor elimination.** After storing loop contributions as constants and summing parallel-edge costs, each edge has a table \((F(0),F(1))\) for the XOR of its two flip bits. A simple outerplanar graph always has a vertex of degree at most two (for example by extending a block to a triangulated polygon and taking an ear; equivalently, use the standard [partial 2-tree bound](https://doi.org/10.1016/j.dam.2014.05.008)). If an eliminated vertex has one neighbor, add the cheaper of the incident costs to the constant. With two neighbors, with respective tables \(F,G\), replace its two edges by the table
\[
  H(b)=\min_{e=0,1}\{F(e)+G(e\oplus b)\}.
\]
Sum with an existing edge if necessary. The filled graph is still outerplanar: for degree two the elimination has the same underlying simple graph as contracting one of the two edges, and degree-zero and degree-one steps only delete vertices. Record each step and recover a minimizing flip assignment in reverse order. No decomposition or embedding oracle is needed.

There are at most \(r+1\) boundary chords. Finding the ordered endpoints takes linear time in the width; testing all boundary interlacings, solving the fixed XOR system, and finding low-degree vertices by simple repeated scans take \(O(N+r^2)\) operations on indices and costs of logarithmic bit length. This returns the shortest planar representative **among these run replacements**, with the same solution count. It does not decide the original subset-sum question in polynomial time: the compressed instance still has to be solved.

The elimination below agrees with the previous exhaustive optimizer on the same 4,321 tested layouts and returns a checked planar output whenever the fixed equations are consistent. It also agrees with brute force on 660 separate signed fan objectives with some missing edges, loops, and parallel terms. The \(60\)-to-\(48\) example attains the same optimum. For use with the preceding code, the input terms are \([u,v,p]\), where \(p\) is the preferred flip XOR, adjusted by the two base colors; returned cost counts disfavored terms, so multiply it by three and add the sum of shortest run lengths.

<details>
<summary>Two-neighbor optimizer (JavaScript)</summary>

~~~js
function minParityEnergy(n,terms){
 const adj=Array.from({length:n},()=>new Map()), alive=Array(n).fill(true), hist=[];
 let cost=0;
 function add(u,v,f){
  if(u===v){cost+=f[0];return;}
  const old=adj[u].get(v);
  if(old)f=[f[0]+old[0],f[1]+old[1]];
  adj[u].set(v,f);adj[v].set(u,f);
 }
 for(const [u,v,p] of terms)add(u,v,p?[1,0]:[0,1]);
 for(let i=0;i<n;i++){
  const u=alive.findIndex((a,v)=>a&&adj[v].size<=2);
  if(u<0)throw Error("Non-outerplanar input to elimination");
  const links=[...adj[u]];hist.push([u,links]);
  for(const [v] of links)adj[v].delete(u);
  adj[u].clear();alive[u]=false;
  if(links.length===1)cost+=Math.min(...links[0][1]);
  if(links.length===2){
   const [[v,f],[w,g]]=links;
   add(v,w,[Math.min(f[0]+g[0],f[1]+g[1]),Math.min(f[0]+g[1],f[1]+g[0])]);
  }
 }
 const bits=Array(n).fill(0);
 for(const [u,links] of hist.reverse()){
  const a=links.reduce((s,[v,f])=>s+f[bits[v]],0);
  const b=links.reduce((s,[v,f])=>s+f[1^bits[v]],0);
  bits[u]=Number(b<a);
 }
 if(cost!==terms.reduce((s,[u,v,p])=>s+Number((bits[u]^bits[v])!==p),0))
  throw Error("Elimination backtracking check failed");
 return {cost,bits};
}
~~~

</details>

## Exact counting by connected chord components

The preceding optimizer minimizes a width; it does not count solutions itself. Here is a different parameter for counting. In the bipartite shared-matching class, draw the perfect matching of nonshared numerical edges as chords of the selector cycle, and let \(h\) be the largest connected component size in their **crossing graph**, measured in chords. Then the exact count can be computed in deterministic \(O^*(2^h)\) time and polynomial working space, without a planarity promise. If the column graph is planar, the bound is \(2^{O(\sqrt h)}\operatorname{poly}(N)\). These statements concern the alternating target and single simple selector cycle as above.

**Gap lemma.** Fix a nonempty connected component \(X\) of crossing chords. Any chord outside \(X\) lies in a single gap between consecutive endpoints of \(X\) around the circle. Otherwise the two arcs between that chord's endpoints each contain an endpoint of \(X\). No chord of \(X\) can have one endpoint on each arc, since that would cross the outside chord. Thus the endpoints on the two arcs belong to two nonempty families of \(X\) chords, which cannot cross each other. This contradicts connectivity. Further, an entire other connected component lies in one gap: chords in distinct gaps cannot cross. An interval containing whole components can therefore be solved recursively by choosing the component containing its first endpoint, processing the internal gaps, and treating the final suffix as the last gap in the interval. The root is the entire circle, cut just before any endpoint.

**Boundary tables.** On each selector-cycle arc bundle its selector bit with the numerical carry if the arc is shared. Thus there are two or four states per arc. The numerical edges not on the selector cycle are the chords, carrying one binary carry each. The two missing numerical endpoint carries are fixed zero. The local factor at each vertex is simply the indicator of its binary column equation. For a gap with all endpoints of its chord components inside, the only wires to other vertices are at its two enclosing selector-cycle arcs. Sum over the interior and retain a matrix indexed by those two arc states. For an empty gap the matrix is the identity on the common arc. The left and right dimensions of a nonempty gap may differ; carry direction is still numerical, not the direction followed around the circle.

Once gap matrices are computed, fix the carry of each of the \(k\) chords of the current component. Each of its \(2k\) vertices now contributes a matrix between its two cycle arc states; multiply these matrices and the intervening gap matrices in order, and sum over the \(2^k\) chord assignments. The resulting matrix is the component interval's summary. At the root take its trace, identifying the two copies of the cut cycle arc. Every contributing assignment is exactly one assignment of all selector and carry bits satisfying the column equations. The carries are unique once the selector choices are fixed. Thus this counts subsets, including their multiplicities after contracting a gap. Each component is processed once; all tables have at most sixteen entries, and their counts have \(O(N)\) bits.

**Planar bound.** For a component of size \(k\), the torso consisting of its \(2k\) endpoints, its chords, and virtual arcs over the gaps has a planar simple support graph when the input is planar. Delete the chord edges of every other component and contract the selector path across each gap to one edge; drop duplicated edges if necessary for the simple support graph. For an open interval the unused closing arc may be dropped and the two external states pinned. A virtual arc is a constant-size table in two boundary states, so it need not identify those states. This can be treated as an ordinary pairwise table on the two incident vertex assignments, with a constant number of possible assignments per vertex. Apply [the planar separator theorem of Lipton and Tarjan](https://doi.org/10.1137/0136016) recursively to that torso: enumerate the states on an \(O(\sqrt k)\)-size separator and multiply the conditional counts from its smaller components. The sum of separator sizes along a balanced branch is \(O(\sqrt k)\). There are only polynomially many torso tables, giving the asserted bound. This is a count algorithm on the original instance, but only a parameterized improvement; \(h\) can grow with the full width.

**An unbounded planar family with \(h=6\).** Let \(t\ge1\). Take \(t\) consecutive numerical blocks of twelve columns each, visiting their local selector paths in order:
\[
 (0,9,10,7,8,5,6,3,4,1,2,11).
\]
Connect each block's end to the next start, and the final end to the first start. The in-block common edges are the five displayed pairs; each inter-block connection is one more common edge, with the two global singletons unpaired. The bipartite and strict-weight conditions follow immediately from the displayed path and its even-width repeats. None of the numerical chords joins two blocks. Within each block their crossing graph is the six-cycle: the five-pair run gives a crossing path of five edges between the two block boundary chords, and those chords interlace. Hence \(h=6\), and two pages give a planar drawing for all \(t\).

The exact count of this family is \(2^t+1\), not merely positive. In a block, use incoming and outgoing states \((\alpha,\beta),(\delta,\epsilon)\), respectively numerical carry and selector bit. The first and last column equations are \(\alpha+\beta+a=2c\) and \(d+b+\epsilon=1+2\delta\). Between them use the earlier five-pair transfer in \((c,b,d,a)\) order, with support \(\{0010,0100,0111,1001\}\). The block matrix in state order \(00,01,10,11\) is
\[
  \begin{pmatrix}2&0&0&0\\0&1&0&0\\0&1&0&0\\0&0&0&0\end{pmatrix}.
\]
The two global endpoint carries are zero, while the closing selector bit is equal at both ends. The sum of the \(00,00\) and \(01,01\) entries of its \(t\)-th power is \(2^t+1\).

The executable checker independently compares the table count to exact integer subset sums on 251 legal sampled layouts, including 95 positive cases and eight with multiple chord components. It also checks the explicit block matrix and the repeat family through 1,200 columns. It implements the \(O^*(2^h)\) version; the planar separator bound is proved above, not benchmarked by this checker.

<details>
<summary>Executable gap counter (JavaScript)</summary>

~~~js
const assert=b=>{if(!b)throw Error("chord-component count check");};
const ord=n=>Array.from({length:n},(_,i)=>i);
function gapCount(q){
 const n=q.length, pos=Array(n);
 for(let i=0;i<n;i++)pos[q[i]]=i;
 const shared=q.map((v,i)=>Math.abs(q[(i+1)%n]-v)===1);
 const D=shared.map(b=>b?4:2),dim=i=>D[(i+n)%n];
 const E=[];
 for(let v=0;v<n-1;v++){
  const i=pos[v],j=pos[v+1];
  if((i+1)%n!==j&&(j+1)%n!==i){
   E.push([Math.min(i,j),Math.max(i,j)]);
  }
 }
 assert(E.length*2===n);
 const at=Array(n).fill(-1);
 E.forEach(([a,b],i)=>{assert(at[a]<0&&at[b]<0);at[a]=at[b]=i;});
 const crosses=([a,b],[c,d])=>a<c&&c<b&&b<d||c<a&&a<d&&d<b;
 const comp=E.map(()=>-1), C=[];
 for(let i=0;i<E.length;i++)if(comp[i]<0){
  const k=C.length,L=[i];comp[i]=k;
  for(let j=0;j<L.length;j++)for(let v=0;v<E.length;v++)
   if(comp[v]<0&&crosses(E[L[j]],E[v])){comp[v]=k;L.push(v);}
  C.push(L);
 }
 const blank=(r,c)=>ord(r).map(()=>Array(c).fill(0n));
 const id=d=>ord(d).map(i=>ord(d).map(j=>i===j?1n:0n));
 function mul(A,B){
  assert(A[0].length===B.length);
  const Y=blank(A.length,B[0].length);
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)if(A[i][j])
   for(let k=0;k<B[0].length;k++)Y[i][k]+=A[i][j]*B[j][k];
  return Y;
 }
 const M=q.map((v,i)=>[0,1].map(x=>{
  const out=blank(dim(i-1),dim(i));
  for(let a=0;a<out.length;a++)for(let b=0;b<out[0].length;b++){
   const prev=q[(i+n-1)%n],next=q[(i+1)%n];
   const state=w=>w<0||w>=n?0:prev===w?a>>1:next===w?b>>1:x;
   if(state(v-1)+(a&1)+(b&1)===(v&1)+2*state(v+1))out[a][b]=1n;
  }
  return out;
 }));
 const bits=Array(E.length).fill(0);
 function visit(lo,hi){
  if(lo===hi)return id(dim(lo-1));
  const K=C[comp[at[lo]]], P=K.flatMap(i=>E[i]).sort((a,b)=>a-b);
  assert(P[0]===lo&&P.at(-1)<hi);
  const G=P.map((v,j)=>visit(v+1,P[j+1]??hi));
  const R=blank(dim(lo-1),dim(hi-1));
  function run(t){
   if(t<K.length){
    bits[K[t]]=0;run(t+1);bits[K[t]]=1;run(t+1);return;
   }
   let A=id(dim(lo-1));
   for(let j=0;j<P.length;j++)A=mul(mul(A,M[P[j]][bits[at[P[j]]]]),G[j]);
   for(let a=0;a<R.length;a++)for(let b=0;b<R[0].length;b++)R[a][b]+=A[a][b];
  }
  run(0);return R;
 }
 const T=visit(0,n);
 return [T.reduce((s,a,i)=>s+a[i],0n),C.map(x=>x.length)];
}
function arithmetic(q){
 const E=q.map((v,i)=>(1n<<BigInt(v))+(1n<<BigInt(q[(i+1)%q.length])));
 const T=ord(q.length).reduce((s,i)=>s+(BigInt(i&1)<<BigInt(i)),0n);
 const sums=L=>L.reduce((s,x)=>s.concat(s.map(a=>a+x)),[0n]);
 const k=q.length>>1,A=new Map();
 for(const x of sums(E.slice(0,k)))A.set(x,(A.get(x)||0n)+1n);
 return sums(E.slice(k)).reduce((s,x)=>s+(A.get(T-x)||0n),0n);
}
let seed=19912062,tests=0,positive=0,several=0;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>8)%n;
for(let m=2;m<=9;m++)for(let t=0;t<120;t++){
 const P=ord(m);
 for(let i=m-1;i>0;i--){const j=rand(i+1);[P[i],P[j]]=[P[j],P[i]];}
 const split=rand(m+1),path=ids=>ids.flatMap(j=>[2*j+1,2*j+2]);
 const q=[0,...path(P.slice(0,split)),2*m+1,...path(P.slice(split)).reverse()];
 if(q.filter((v,i)=>Math.abs(v-q[(i+1)%q.length])===1).length!==m)continue;
 const [x,c]=gapCount(q);assert(x===arithmetic(q));tests++;positive+=x>0n;several+=c.length>1;
}
const B=ord(4).map(u=>ord(4).map(v=>["0010","0100","0111","1001"].filter(raw=>{
 const [c,b,d,a]=[...raw].map(Number);
 return (u>>1)+(u&1)+a===2*c&&d+b+(v&1)===1+2*(v>>1);
}).length));
assert(JSON.stringify(B)===JSON.stringify([[2,0,0,0],[0,1,0,0],[0,1,0,0],[0,0,0,0]]));
const block=[0,9,10,7,8,5,6,3,4,1,2,11];
for(const t of [1,2,3,6,20,100]){
 const q=ord(t).flatMap(i=>block.map(v=>v+12*i));
 const [x,c]=gapCount(q);assert(c.length===t&&c.every(k=>k===6)&&x===(1n<<BigInt(t))+1n);
 if(t<=2)assert(x===arithmetic(q));
 console.log({copies:t,count:x.toString()});
}
console.log({tests,positive,several});

~~~

</details>

## Count by elimination depth within the crossing graph

The size \(h\) of a connected chord component can be a poor predictor of counting cost. Replace it by the height \(d\) of a supplied **elimination forest** of the crossing graph: select a root chord in each connected component, delete it, and recursively select one root in each remaining connected component. Height counts chords on a longest root-to-leaf path. The exact count takes \(O^*(2^d)\) time and polynomial working space. The statement is conditional on the supplied or constructed forest, not on finding an optimum one efficiently. It applies without a planarity promise.

**Matrix invariant.** In an open interval keep the ordered endpoints of all still-unfixed chords, with a matrix between consecutive endpoints and at each boundary. An intervening matrix carries the sum over its eliminated part. Zero remaining endpoints leave just the matrix between the boundaries. A fixed endpoint itself is the local two-arc matrix for the fixed carry; neither this operation nor matrix multiplication identifies two different boundary states. Empty intervals still contribute the appropriate identity. At the root cut the selector cycle at any arc and identify its two states with a trace at the end.

**Separate before branching.** If the remaining crossing graph is disconnected, take the component of the first active endpoint. Every other component lies in a single gap, by the gap lemma above applied to the active endpoints only. Count those gaps independently and replace them by matrices before touching a chord of the selected component. This includes the suffix after its last endpoint. If the remaining graph is connected, take its prescribed root chord. For each of its two carry values, multiply each of its two endpoint matrices into the neighboring intervening matrices, thus removing both endpoints but retaining their local constraints. Run the same procedure on the remaining chords, and sum the two resulting boundary matrices entrywise. This is exact by successive finite sums and matrix multiplication. In particular, if an already fixed chord had endpoints in two different residual components, its value is incorporated before the split; there is no unidentified carry joining the components.

**Cost.** Each chord is chosen as root at most once for each assignment to its strict ancestors in the forest. The gap computations are not duplicated by subsequent choices in another crossing component: they have already been replaced by numeric matrices. To see the bound formally, contract the purely structural steps between root choices. After one binary root choice, each residual crossing component is reached once in that branch; the first-component/gap recursion merely orders their evaluation. Thus the number of binary root-choice calls is at most \(\sum_v2^{\mathrm{depth}(v)-1}\le h_{\rm tot}2^{d-1}\), where \(h_{\rm tot}\) counts all chords. Structural steps and finite matrix operations cost at most polynomially many bit operations per call. Working depth is polynomial, since each recursive interval or branch removes active endpoints before descending again, and the two branches can be processed sequentially. Every boundary entry still has \(O(N)\) bits.

For a crossing graph which is a union of paths and cycles, choose the middle vertex of each path, or delete one vertex of a cycle and then bisect its remaining path. This gives \(d=O(\log(h+1))\), hence polynomial time even for unbounded \(h\). Similarly, if a vertex cover of size \(s\) is given, remove its vertices whenever present in the current component until only isolated vertices remain, giving \(d\le s+1\). These are bounds from the structure of the crossing graph, not new hardness claims.

**Growing connected example.** For \(m=6t-1\), \(t\ge1\), use one descending run of \(m\) shared pairs between the numerical endpoints: \(0,2m-1,2m,2m-3,2m-2,\ldots,1,2,2m+1\), then close the selector cycle. The column parity alternates around the cycle; no selection edge reaches the alternating target weight (the only incident edges of the highest column join it to \(2\) and to \(0\)). The chord-interlacing calculation in the run-compression section gives a path of length \(m\) between the two boundary chords. These chords also interlace directly: their endpoints occur in the order \(0,2m,1,2m+1\). Thus the crossing graph is the connected even cycle on \(m+1\) chords. It is two-page, and hence the column graph is planar. The boundary transfer is exactly the same as for the five-pair run by the period-three identity, and the preceding block calculation therefore gives count \(3\) for the single block. Here \(h=(N/2)\), not a bounded parameter. The checker verifies the exact counting method against integer subset sums on 251 legal sampled layouts (95 positive and eight with multiple components), and independently checks the structure and count on seven members of the growing family up to 768 columns.

<details>
<summary>Executable elimination-depth counter (JavaScript)</summary>

~~~js
const assert=b=>{if(!b)throw Error("chord-component count check");};
const ord=n=>Array.from({length:n},(_,i)=>i);
function depthCount(q){
 const n=q.length, pos=Array(n);
 for(let i=0;i<n;i++)pos[q[i]]=i;
 const shared=q.map((v,i)=>Math.abs(q[(i+1)%n]-v)===1);
 const D=shared.map(b=>b?4:2),dim=i=>D[(i+n)%n];
 const E=[];
 for(let v=0;v<n-1;v++){
  const i=pos[v],j=pos[v+1];
  if((i+1)%n!==j&&(j+1)%n!==i){
   E.push([Math.min(i,j),Math.max(i,j)]);
  }
 }
 assert(E.length*2===n);
 const at=Array(n).fill(-1);
 E.forEach(([a,b],i)=>{assert(at[a]<0&&at[b]<0);at[a]=at[b]=i;});
 const crosses=([a,b],[c,d])=>a<c&&c<b&&b<d||c<a&&a<d&&d<b;
 const blank=(r,c)=>ord(r).map(()=>Array(c).fill(0n));
 const id=d=>ord(d).map(i=>ord(d).map(j=>i===j?1n:0n));
 function mul(A,B){
  assert(A[0].length===B.length);
  const Y=blank(A.length,B[0].length);
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)if(A[i][j])
   for(let k=0;k<B[0].length;k++)Y[i][k]+=A[i][j]*B[j][k];
  return Y;
 }
 const M=q.map((v,i)=>[0,1].map(x=>{
  const out=blank(dim(i-1),dim(i));
  for(let a=0;a<out.length;a++)for(let b=0;b<out[0].length;b++){
   const prev=q[(i+n-1)%n],next=q[(i+1)%n];
   const state=w=>w<0||w>=n?0:prev===w?a>>1:next===w?b>>1:x;
   if(state(v-1)+(a&1)+(b&1)===(v&1)+2*state(v+1))out[a][b]=1n;
  }
  return out;
 }));
 const adj=E.map((x,i)=>E.flatMap((y,j)=>crosses(x,y)?[j]:[]));
 const priority=E.map(()=>-1);
 function part(K){
  const pool=new Set(K), groups=[];
  for(const a of K)if(pool.delete(a)){
   const G=[a];groups.push(G);
   for(const u of G)for(const v of adj[u])if(pool.delete(v))G.push(v);
  }
  return groups;
 }
 function fill(K,d){
  if(!K.length)return;
  for(const G of part(K)){
   // A midpoint along a path; one deletion turns a cycle into a path.
   const S=new Set(G),deg=u=>adj[u].filter(v=>S.has(v)).length;
   let r=G[0];
   if(G.every(u=>deg(u)<=2)){
    let a=G.find(u=>deg(u)<=1);
    if(a!==undefined){
     const path=[a];
     for(let u=0;u<path.length;u++){
      const nxt=adj[path[u]].find(x=>S.has(x)&&x!==path[u-1]);
      if(nxt!==undefined)path.push(nxt);
     }
     assert(path.length===G.length);r=path[path.length>>1];
    }
   }else r=G.reduce((u,v)=>deg(v)>deg(u)?v:u);
   priority[r]=d;fill(G.filter(u=>u!==r),d+1);
  }
 }
 fill(ord(E.length),0);
 const cycle=adj.every(a=>a.length===2)&&part(ord(E.length)).length===1;
 let calls=0;
 function solve(P,L){
  calls++;
  if(!P.length)return L[0];
  const K=P.filter(v=>v===E[at[v]][0]).map(v=>at[v]), groups=part(K);
  assert(P.length===2*K.length&&L.length===P.length+1);
  if(groups.length>1){
   const keep=new Set(groups[0]), I=[];
   P.forEach((v,j)=>{if(keep.has(at[v]))I.push(j);});
   assert(I[0]===0);
   const B=I.map((j,t)=>[j+1,I[t+1]??P.length]);
   return solve(I.map(j=>P[j]),[L[0],...B.map(([a,b])=>solve(P.slice(a,b),L.slice(a,b+1)))]);
  }
  const r=K.reduce((u,v)=>priority[u]<priority[v]?u:v);
  const Q=P.filter(v=>at[v]!==r);
  const R=blank(L[0].length,L.at(-1)[0].length);
  for(const x of [0,1]){
   const A=[L[0]];
   P.forEach((v,j)=>{
    if(at[v]===r)A.push(mul(mul(A.pop(),M[v][x]),L[j+1]));
    else A.push(L[j+1]);
   });
   const B=solve(Q,A);
   for(let i=0;i<R.length;i++)for(let j=0;j<R[0].length;j++)R[i][j]+=B[i][j];
  }
  return R;
 }
 const T=solve(ord(n),ord(n+1).map(j=>id(dim(j-1))));
 return [T.reduce((s,a,i)=>s+a[i],0n),part(ord(E.length)).map(g=>g.length),1+Math.max(...priority),calls,cycle];
}
function arithmetic(q){
 const E=q.map((v,i)=>(1n<<BigInt(v))+(1n<<BigInt(q[(i+1)%q.length])));
 const T=ord(q.length).reduce((s,i)=>s+(BigInt(i&1)<<BigInt(i)),0n);
 const sums=L=>L.reduce((s,x)=>s.concat(s.map(a=>a+x)),[0n]);
 const k=q.length>>1,A=new Map();
 for(const x of sums(E.slice(0,k)))A.set(x,(A.get(x)||0n)+1n);
 return sums(E.slice(k)).reduce((s,x)=>s+(A.get(T-x)||0n),0n);
}
let seed=19912062,tests=0,positive=0,several=0;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>8)%n;
for(let m=2;m<=9;m++)for(let t=0;t<120;t++){
 const P=ord(m);
 for(let i=m-1;i>0;i--){const j=rand(i+1);[P[i],P[j]]=[P[j],P[i]];}
 const split=rand(m+1),path=ids=>ids.flatMap(j=>[2*j+1,2*j+2]);
 const q=[0,...path(P.slice(0,split)),2*m+1,...path(P.slice(split)).reverse()];
 if(q.filter((v,i)=>Math.abs(v-q[(i+1)%q.length])===1).length!==m)continue;
 const [x,c]=depthCount(q);assert(x===arithmetic(q));tests++;positive+=x>0n;several+=c.length>1;
}

for(const m of [5,11,23,47,95,191,383]){
 const q=[0,...ord(m).flatMap(j=>[2*(m-j)-1,2*(m-j)]),2*m+1];
 const [x,c,d,calls,cycle]=depthCount(q);
 assert(cycle&&c.length===1&&c[0]===m+1&&x===3n&&d<=1+Math.ceil(Math.log2(m+1)));
 if(m===5)assert(x===arithmetic(q));
 console.log({columns:q.length,h:c[0],d,calls,count:x.toString()});
}
console.log({tests,positive,several});

~~~

</details>

## Count in single-exponential crossing treewidth

The elimination-depth bound can be replaced by \(2^{O(k)}\operatorname{poly}(N)\) time and space, where \(k\) is the treewidth of the crossing graph of the nonshared numerical chords. This is a fixed-parameter count rather than the \(N^{O(k)}\) bound obtained by recursively branching over balanced crossing separators. The key structural theorem is known; its application to these arithmetic counts is as follows.

**Use the column graph as the support.** Draw the simple column graph \(G\) in convex position in selector order. The selector edges lie on the boundary; a common numerical and selector edge is drawn only once. The remaining numerical edges are the chords. Perturb the circle positions without changing their order to avoid triple crossings. The crossing graph of this drawing is precisely the chord crossing graph, together with isolated vertices for the boundary edges. Thus its treewidth is \(k\). A \(K_t\) minor requires treewidth at least \(t-1\); take \(t=\max(4,k+2)\). Theorem 3 of [Hickingbotham, Illingworth, Mohar, and Wood, *Treewidth, Circle Graphs, and Circular Drawings*](https://doi.org/10.1137/22M1542854) then gives
\[
  \operatorname{tw}(G)\le 12\max(4,k+2)-23.
\]
There is no planar-input requirement for this transfer. Apply [Korhonen's single-exponential treewidth approximation](https://arxiv.org/abs/2104.07463) directly to \(G\), trying geometrically increasing bounds until a tree decomposition is returned. Its width is \(O(k+1)\); no oracle for computing crossing treewidth, finding a minor, or constructing the circular embedding is needed to run it. One may use the better of this bound and bounds directly observed on \(G\).

**Count, rather than merely decide.** At each column the domain is the at most four tuples of incident bits satisfying the column equation \(c+l+r=t+2d\), with missing endpoint carries fixed to zero. An edge factor checks the equality of each transported bit at its endpoints. On a common edge this is the conjunction of **two distinct equalities**, one for carry and one for selector. Assign each factor to one bag covering its two vertices. For a rooted decomposition, a table at a bag gives the product of its assigned factors and its child tables, projected from each child bag onto the intersection by summation. The connected occurrence condition separates the variables strictly inside different child subtrees. Summing the root table yields the number of global satisfying assignments. Carries are unique once the selector choices are fixed, so the count is exactly the number of subsets, not the number of auxiliary witnesses. Bag and edge tables have \(4^{O(k+1)}\) entries; all counts have \(O(N)\) bits when using 0/1 input factors. This proves the claimed bit complexity, not a general polynomial time bound.

**Why crossing treewidth is only a sufficient parameter.** There is an unbounded family in the same arithmetic class with unbounded crossing treewidth but constant column treewidth. Take odd \(m\ge3\), with \(2m\) endpoint positions around the circle. Make the chords the opposite pairs \(i,i+m\) for \(0\le i<m\), and first consider also the boundary matching \((0,1),(2,3),\ldots,(2m-2,2m-1)\). Alternating a chord and a boundary-matching edge advances an even position by \(m-1\) modulo \(2m\). Since \(\gcd((m-1)/2,m)=1\), the union is one cycle. Remove \((0,1)\) to obtain the numerical path, and label its positions by \(0,\ldots,2m-1\) starting at position \(0\). Each edge changes position parity, so these labels alternate in parity in selector order. The highest label is at position \(1\), adjacent around the circle to position \(0\) and to position \(2\). The numerical predecessor of the highest label is opposite position \(1\), not position \(2\); hence neither of these two selection edges reaches the target. All remaining selection edges have weight below \(2^{2m-1}\), which is already below the target.

The \(m\) chords pairwise interlace, giving crossing treewidth \(m-1\). Yet \(G\) is a twisted ladder: group opposite vertices into pairs, keep pair zero in every bag, and put each consecutive pair of pairs in one bag in linear order. This covers the two wraparound edges as well. Each bag has at most six vertices, proving width at most five. Thus the converse of the structural transfer used above does not hold for this drawing, and one need not enumerate all interlacing chord carries. This distinction holds even when the answer is positive, as the tests illustrate.

The checker below implements finite table elimination on the support, with a simple degree heuristic on small samples and an explicit pair order on the twisted ladders. It does not implement or benchmark the cited decomposition algorithm. It agrees with integer subset sums on 251 sampled legal layouts (95 positive, 214 with a crossing triangle) and on the four smallest twisted ladders. On eleven ladder widths up to 766 it observed elimination width four; it returns count three on the 762-column example, whose crossing graph is \(K_{381}\). This last count is a table result, not a second brute-force comparison.

<details>
<summary>Executable support-graph counter (JavaScript)</summary>

~~~js
const assert=x=>{if(!x)throw Error("check failed");};
const ord=n=>Array.from({length:n},(_,i)=>i);
function supportCount(q,order){
 const n=q.length, pos=Array(n);
 q.forEach((v,i)=>pos[v]=i);
 const D=ord(n).map(v=>{
  const states=[];
  for(let c=0;c<=Number(v>0);c++)for(let d=0;d<=Number(v+1<n);d++)
   for(let l=0;l<2;l++)for(let r=0;r<2;r++)if(c+l+r===(v&1)+2*d)states.push([c,d,l,r]);
  assert(states.length<=4);return states;
 });
 const active=ord(n).map(()=>true),adj=ord(n).map(()=>new Set()),buckets=ord(n).map(()=>[]);
 let count=1n,width=0;
 function add(f){
  if(!f.V.length){count*=f.A[0];return;}
  buckets[f.V[0]].push(f);
  for(const u of f.V)for(const v of f.V)if(u!==v)adj[u].add(v);
 }
 function pair(u,v,i,j){
  if(u>v){[u,v]=[v,u];[i,j]=[j,i];}
  add({V:[u,v],A:D[u].flatMap(a=>D[v].map(b=>BigInt(a[i]===b[j])))});
 }
 for(let v=0;v<n-1;v++)pair(v,v+1,1,0);
 q.forEach((v,i)=>pair(v,q[(i+1)%n],3,2));
 if(order)assert(order.length===n&&new Set(order).size===n);
 for(let t=0;t<n;t++){
  const u=order?.[t]??ord(n).reduce((u,v)=>active[v]&&(u<0||adj[v].size<adj[u].size)?v:u,-1);
  assert(active[u]);active[u]=false;
  // Factors not owned by u can still contain it under a heuristic order.
  const factors=[];
  for(const B of buckets)for(let j=B.length-1;j>=0;j--)
   if(B[j].V.includes(u))factors.push(...B.splice(j,1));
  const V=[...adj[u]].sort((a,b)=>a-b);
  width=Math.max(width,V.length);
  for(const v of V)adj[v].delete(u);
  const x=Array(n).fill(0),A=[];
  function table(j){
   if(j<V.length){const v=V[j];for(x[v]=0;x[v]<D[v].length;x[v]++)table(j+1);return;}
   let sum=0n;
   for(x[u]=0;x[u]<D[u].length;x[u]++){
    let p=1n;
    for(const f of factors){p*=f.A[f.V.reduce((s,v)=>s*D[v].length+x[v],0)];if(p===0n)break;}
    sum+=p;
   }
   A.push(sum);
  }
  table(0);add({V,A});
 }
 return [count,width];
}
function ladder(m){
 assert(m>=3&&m%2===1);
 const n=2*m,q=Array(n);
 let i=0;
 for(let v=0;v<n;v++){
  assert(q[i]===undefined);q[i]=v;
  if(v+1<n)i=v%2===0?(i+m)%n:i^1;
 }
 assert(q[0]===0&&q[1]===n-1);
 const order=ord(n).map(j=>q[(1+(j>>1)+(j%2)*m)%n]);
 return [q,order];
}
function arithmetic(q){
 const E=q.map((v,i)=>(1n<<BigInt(v))+(1n<<BigInt(q[(i+1)%q.length])));
 const T=ord(q.length).reduce((s,i)=>s+(BigInt(i&1)<<BigInt(i)),0n);
 const sums=L=>L.reduce((s,x)=>s.concat(s.map(a=>a+x)),[0n]);
 const k=q.length>>1,A=new Map();
 for(const x of sums(E.slice(0,k)))A.set(x,(A.get(x)||0n)+1n);
 return sums(E.slice(k)).reduce((s,x)=>s+(A.get(T-x)||0n),0n);
}
let maxWidth=0,nonplanar=0,seed=19912062,tests=0,positive=0;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>8)%n;
for(let m=2;m<=9;m++)for(let t=0;t<120;t++){
 const P=ord(m);
 for(let i=m-1;i>0;i--){const j=rand(i+1);[P[i],P[j]]=[P[j],P[i]];}
 const split=rand(m+1),path=ids=>ids.flatMap(j=>[2*j+1,2*j+2]);
 const q=[0,...path(P.slice(0,split)),2*m+1,...path(P.slice(split)).reverse()];
 if(q.filter((v,i)=>Math.abs(v-q[(i+1)%q.length])===1).length!==m)continue;
 const [x,w]=supportCount(q);maxWidth=Math.max(maxWidth,w);assert(x===arithmetic(q));tests++;positive+=x>0n;const at=Array(q.length);q.forEach((v,i)=>at[v]=i);
 const E=ord(q.length-1).filter(v=>Math.abs(at[v]-at[v+1])!==1&&Math.abs(at[v]-at[v+1])!==q.length-1).map(v=>[at[v],at[v+1]].sort((a,b)=>a-b));
 const C=E.map(([a,b])=>E.map(([c,d])=>a<c&&c<b&&b<d||c<a&&a<d&&d<b));
 for(let i=0;i<E.length;i++)if(C[i].some((b,j)=>b&&C[j].some((c,k)=>c&&C[k][i]))){nonplanar++;break;}
}


for(const m of [3,5,7,9,21,23,45,93,189,381,383]){
 const [q,order]=ladder(m),n=q.length;
 const pos=ord(n);q.forEach((v,i)=>pos[v]=i);
 assert(q.every((v,i)=>(v&1)!==(q[(i+1)%n]&1)));
 const T=ord(n).reduce((s,i)=>s+(BigInt(i&1)<<BigInt(i)),0n);
 assert(q.every((v,i)=>((1n<<BigInt(v))+(1n<<BigInt(q[(i+1)%n])))<T));
 assert(ord(n-1).filter(x=>Math.abs(pos[x]-pos[x+1])===m).length===m);
 const [x,w]=supportCount(q,order);assert(w<=5);
 if(m<=9)assert(x===arithmetic(q));
 console.log({columns:n,k:m-1,w,count:x.toString()});
}
console.log({tests,positive,maxWidth,nonplanar});

~~~

</details>

## Exact periodic count for the fully interlaced ladders

The preceding twisted ladders satisfy an exact dichotomy, not just small column treewidth. For every odd \(m\ge3\), the width-\(2m\) alternating instance has **three** solutions if \(3\mid m\), and **none** otherwise. This yields arbitrarily large positive and negative instances whose crossing graph is a clique. A bounded crossing treewidth is not necessary for a simple count.

**The local transfer.** In pair \(j\) use the even-labeled and odd-labeled column, which are the even and odd physical positions of the pair. Along the numerical path the first edge goes from even to odd within the pair. The next goes from the odd column of pair \(j+1\) to the even column of pair \(j\), with indices modulo \(m\), except for the deleted link between pairs zero and one. Between pairs \(j\) and \(j+1\) both selector edges join opposite parities. Label the state there by \((d,e,f)\): numerical carry from the odd column of pair \(j+1\) to the even column of pair \(j\); selector bit from that even column to the odd column of pair \(j+1\); and the other selector bit, respectively. If the preceding state is \((a,b,c)\), and \(v\) is the carry internal to pair \(j\), the column equations for an arbitrary pair of target bits \(t,u\) are
\[
  d+c+e=t+2v,\qquad v+b+f=u+2a.
\]
There is at most one possible \(v\) for each pair of states. This defines an \(8\times8\) transfer \(T_{tu}\) with 0/1 entries. Traverse the pairs \(1,2,\ldots,m-1,0\); the cut between zero and one has no numerical edge, so sum only diagonal entries with carry bit zero. This identifies the two real selector bits crossing the cut, while pinning both endpoint carries to zero. It counts subsets exactly even when the target bits vary: each admitted run is one consistent assignment of selector and carry bits, and the carries are uniquely determined by the selectors.

For the alternating target the same matrix \(T=T_{01}\) is used at every pair. In binary-state order \(000,\ldots,111\), the nonempty outgoing sets are \(0\to\{1,6\}\), \(1\to\{2,4\}\), \(2\to0\), \(6\to7\), and \(7\to\{3,5\}\). The only directed cycle is \(0,1,2,0\); its three states all have carry zero. Closed walks of length \(m\) either trace this cycle, one unique walk per start when \(3\mid m\), or do not exist. Paths that leave the cycle cannot return.

**A count-preserving simplification with target defects.** As a matrix, \(T^{k+3}=T^k\) for \(k\ge3\), but not for \(k=2\). Any length-\(k\) walk with \(k\ge3\) starts on the cycle. It either stays there or ends by an exit of length at most three. Inserting a complete rotation before its terminal segment gives the periodicity, with inverse obtained by removing the first three cycle edges. The closed-walk argument only needs eventual cycles, but this stronger identity preserves all open boundary entries, even when surrounded by nonalternating pairs. Therefore in a sequence with \(r\) nonalternating pairs one may shorten each maximal alternating run of length \(k\ge3\) to \(3+((k-3)\bmod 6)\), leaving shorter runs untouched. The resulting product has at most \(r+8(r+1)\) factors and the same count under the cut pin. The period six keeps the ladder's odd pair count unchanged modulo two. For this statement the output is a compressed transfer computation; it need not be interpreted as a legal alternating-target instance when defects are present. No general complexity implication follows.

The checker uses the immediately preceding section's helpers (`ladder`, `supportCount`, `ord`, `assert`). It verifies 144 exact counts by integer enumeration for the three smallest ladders with different target patterns (some repeat), 120 equal **full** boundary-matrix products after shortening, and the closed-form count on larger examples through \(m=2001\).

<details>
<summary>Executable ladder transfer and tests (JavaScript)</summary>

~~~js

const M=(r,s)=>ord(8).map(i=>ord(8).map(j=>ord(8).reduce((a,k)=>a+r[i][k]*s[k][j],0n)));
const I=ord(8).map(i=>ord(8).map(j=>BigInt(i===j)));
function transfer(t,u){
 return ord(8).map(i=>ord(8).map(j=>BigInt([0,1].some(v=>{
  const [a,b,c]=[i>>2,i>>1&1,i&1], [d,e,f]=[j>>2,j>>1&1,j&1];
  return d+c+e===t+2*v&&v+b+f===u+2*a;
 }))));
}
const T=transfer(0,1);
const P=[I];for(let j=0;j<20;j++)P.push(M(P.at(-1),T));
assert(JSON.stringify(T.map(a=>a.flatMap((v,i)=>v?[i]:[])))===JSON.stringify([[1,6],[2,4],[0],[],[],[],[7],[3,5]]));
for(let j=3;j<=17;j++)assert(P[j].every((r,i)=>r.every((v,k)=>v===P[j+3][i][k])));
assert(P[2].some((r,i)=>r.some((v,j)=>v!==P[5][i][j])));
function compact(ts){
 const out=[];let k=0;
 function flush(){for(let j=0;j<(k<3?k:3+(k-3)%6);j++)out.push([0,1]);k=0;}
 for(const p of ts){if(p[0]===0&&p[1]===1)k++;else{flush();out.push(p);}}
 flush();return out;
}
const count=(R)=>R.slice(0,4).reduce((s,r,i)=>s+r[i],0n);
function product(ts){return ts.reduce((a,[r,s])=>M(a,transfer(r,s)),I);}
function exact(q,targets){
 const N=q.length, edge=q.map((v,i)=>(1n<<BigInt(v))+(1n<<BigInt(q[(i+1)%N])));
 const t=targets.reduce((s,a,i)=>s+(BigInt(a)<<BigInt(i)),0n);
 let res=0n;
 for(let a=0;a<2**N;a++){
  let b=0n;for(let i=0;i<N;i++)if(a>>i&1)b+=edge[i];
  if(b===t)res++;
 }
 return res;
}
let tests=0;
for(const m of [3,5,7]){
 const [q]=ladder(m),N=2*m;
 for(let d=0;d<48;d++){
  const t=ord(N).map(i=>i&1);
  if(d){t[(5*d+1)%N]^=1;if(d%3===0)t[(7*d+3)%N]^=1;}
  // The missing carry is between pairs 0 and 1: label pair order 1,2,...,0.
  const ts=ord(m).map(j=>(j+1)%m).map(j=>{
   const a=q[j],b=q[j+m];
   return a%2?[t[b],t[a]]:[t[a],t[b]];
  });
  assert(count(product(ts))===exact(q,t));tests++;
 }
}
for(const m of [3,5,7,9,21,23,45,93,189,381,383,2001]){
 const ts=ord(m).map(()=>[0,1]);assert(count(product(compact(ts)))===(m%3===0?3n:0n));
 if(m<=381){const [q,o]=ladder(m);assert(count(product(compact(ts)))===supportCount(q,o)[0]);}
}
// Random-looking fixed defects and long stretches: compare entire matrices.
for(let j=0;j<120;j++){
 const ts=ord(41+j).map(()=>[0,1]);
 ts[3+j%19]=[j%2,j%2];ts[28+j%8]=[1,0];
 const a=product(ts),b=product(compact(ts));
 assert(a.every((r,i)=>r.every((v,j)=>v===b[i][j])));
}
console.log({countsAgainstIntegerEnumeration:tests,matrixCompressions:120});

~~~

</details>


## At most four solutions on these ladders, even with arbitrary target bits

Allowing arbitrary target defects does not allow the number of solutions to grow. On the same twisted ladder, **every** \(2m\)-bit target has at most four representing subsets, and the bound is sharp for unbounded odd \(m\). The reverse transfer makes this immediate; it also gives a linear-time witness algorithm without multiplying matrices.

Fix the target bits \(t,u\) and the right state \((d,e,f)\) of the preceding local equations. The even column first determines \(v,c\), since \(2v-c=d+e-t\). The map \((v,c)\mapsto 2v-c\) is a bijection from the four bit pairs to \(\{-1,0,1,2\}\), and \(d+e-t\) lies in this set. Then the odd column determines \(a,b\) in the same way, using \(2a-b=v+f-u\). Thus every right state has exactly one predecessor, including the internal bit needed to reconstruct the witness. The same property holds for the entire product. In particular its entries never exceed one, regardless of the ordering or number of defects.

At the deleted numerical link there are only four admissible cut states \((0,e,f)\). Run the unique reverse transfer for each; a subset is present exactly when the run returns to its starting state. This takes at most \(4m\) table lookups once the target bits are in pair order, and constant working state for the count (excluding input storage). Recording the selected edges also lists all witnesses in linear time. The uniqueness being used here is **conditional on the two selector bits at the cut**, not global uniqueness for a target.

For sharpness, encode target pairs \(00,01,10,11\) by digits \(0,1,2,3\) and read the pair order \(1,2,\ldots,0\) used above. The word \(30201\) has reverse product fixing each of the four carry-zero states. Any odd positive number of repetitions therefore gives four solutions on a ladder with odd \(m\). Its first pair consists of the two highest numerical columns and both target bits there are one. These columns are opposite rather than selector neighbors, so every individual weight is strictly less than the target. For other possible counts, \(301,321,333,303\) give \(0,1,2,3\), respectively, with the same strict weight condition. These tight examples use nonalternating targets. For the alternating target the previous three-or-zero formula still applies. The four-solution bound is for this particular ladder support and orientation, not a bound for general subcubic alternating instances.

The check below uses the preceding helpers. It compares all 17,472 targets on ladders with 6, 10 and 14 columns against independently enumerated integer subset sums.

<details>
<summary>Executable reverse transfer and exhaustive small-target check (JavaScript)</summary>

~~~js
const pred=(k,j)=>{
 const d=j>>2,e=(j>>1)&1,f=j&1,t=k>>1,u=k&1;
 const v=Math.ceil((d+e-t)/2),c=t+2*v-d-e;
 const a=Math.ceil((v+f-u)/2),b=u+2*a-v-f;
 return 4*a+2*b+c;
};
const closes=(word,s)=>{
 let p=s;
 for(let j=word.length-1;j>=0;j--)p=pred(+word[j],p);
 return p===s;
};
const ct=w=>ord(4).filter(s=>closes(w,s)).length;
for(const k of ord(4)) for(const j of ord(8)){
 const incoming=transfer(k>>1,k&1).flatMap((r,i)=>r[j]?[i]:[]);
 assert(incoming.length===1&&incoming[0]===pred(k,j));
}
let tested=0;
for(const m of [3,5,7]){
 const [q]=ladder(m),n=2*m;
 const weights=q.map((v,i)=>(1<<v)+(1<<q[(i+1)%n]));
 const hist=Array(2**n).fill(0);
 let sums=[0];
 for(const w of weights)sums=sums.concat(sums.map(x=>x+w));
 for(const s of sums)if(s<hist.length)hist[s]++;
 function target(word){
  return ord(m).reduce((z,i)=>{
   const j=(i+1)%m;
   const a=q[j],b=q[j+m],even=a&1?b:a,odd=a&1?a:b;
   const k=+word[i];
   return z+((k>>1)<<even)+((k&1)<<odd);
  },0);
 }
 for(let k=0;k<4**m;k++){
  const w=k.toString(4).padStart(m,"0");
  assert(ct(w)===hist[target(w)]);tested++;
 }
 for(const [w,c] of [["301",0],["321",1],["333",2],["303",3],["30201",4]]){
  if(w.length!==m)continue;
  const T=target(w);assert(weights.every(x=>x<T)&&ct(w)===c);
 }
}
for(const r of [1,3,7,101,401])assert(ct("30201".repeat(r))===4);
console.log({tested});
~~~

</details>


## Count by the number of numerical local minima on the selector cycle

Let \(q\) be the cyclic selector order of the \(N\) numerical columns and let \(k\) be the number of vertices smaller than **both** of their selector neighbors. Then for **any** \(N\)-bit target there are at most \(2^k\) representing subsets, and they can be counted in \(O(N2^k)\) time and \(O(N)\) words of working storage in the column representation. No planarity, crossing restriction, or pattern of target bits is required. The parameter is computed from the cyclic order in linear time.

**One bit per local minimum suffices.** At each of the \(k\) minima, guess the selector bit on its clockwise incident edge. These are distinct edges. Scan columns in increasing numerical order with the incoming carry initially zero. If a column is not a local minimum, at least one of its selector neighbors has already been processed, so at least one incident selector bit has been assigned. At a local minimum the guessed bit plays the same role. Write the known bit as \(s\), the other selector bit as \(r\), the incoming carry as \(c\), the target bit as \(t\), and the outgoing carry as \(d\). If \(r\) is unknown, the equation
\[
  2d-r=c+s-t
\]
determines \(d,r\) uniquely: the map on bit pairs on the left has one preimage for each of \(-1,0,1,2\), the only possible values of the right-hand side. If both selector bits are known, check the equation for \(d\in\{0,1\}\) instead. Reject if a check fails or the final carry is nonzero. All accepted assignments pass every column equation, so their weights sum to the target. Conversely, every valid subset gives one seed and its unique reconstruction. The bound controls actual solutions, not the number of ways to visit them. For the decision version one can stop at the first accepted seed.

**Sharp even under alternating targets and a bipartite column graph.** Take \(r\ge2\) blocks of six consecutive numerical columns. In block \(j\) use the local selector path \((4,3,0,1,2,5)\) shifted by \(6j\), concatenate the paths, and close them into one cycle. This order alternates numerical parity, so the selector and numerical edges are bipartite on the same parity classes. The sole local minimum in each block is its column with local label zero; this is also true at the wraparound, giving \(k=r\). Set all inter-block selector bits to zero. The five interior weights of each block, before shifting, are \(24,9,3,6,36\). The first four and the last two are distinct selections with the same sum \(42\), the six-bit alternating target. Independently making either choice in every block yields \(2^r\) solutions. The upper bound proves that there are no others. The weights are distinct and below the global target: an edge not using the highest column is below \(2^{N-1}\), and both selector neighbors of the highest column lie strictly below the second highest set target bit at \(N-3\) for \(r\ge2\). This family does **not** claim a shared matching or a subcubic support. Sharpness of the witness bound is not a time lower bound for counting.

The checker compares 320 counts on small cycles, with arbitrary and alternating targets, to independent meet-in-the-middle integer sums. It also checks the sharp construction by both algorithms where small enough and verifies the local identities through 768 columns.

<details>
<summary>Executable numerical scan and exact checks (JavaScript)</summary>

~~~js
const ord=n=>Array.from({length:n},(_,i)=>i),check=b=>{if(!b)throw Error('check failed');};
const atMin=q=>q.flatMap((v,i)=>v<q[(i+q.length-1)%q.length]&&v<q[(i+1)%q.length]?[i]:[]);
const alternating=n=>ord(n).map(i=>i&1);
const value=bits=>bits.reduce((t,b,j)=>t+(BigInt(b)<<BigInt(j)),0n);
const weights=q=>q.map((v,i)=>(1n<<BigInt(v))+(1n<<BigInt(q[(i+1)%q.length])));
function countByMin(q,bits){
 const n=q.length,pos=ord(n),mins=atMin(q),k=mins.length;
 q.forEach((v,i)=>pos[v]=i);
 let result=0n;
 for(let a=0n;a<1n<<BigInt(k);a++){
  const x=Array(n).fill(-1);let c=0,ok=true;
  mins.forEach((j,i)=>x[j]=Number(a>>BigInt(i)&1n));
  for(let v=0;v<n;v++){
   const j=pos[v],l=(j+n-1)%n,r=j,t=bits[v];
   check(x[l]>=0||x[r]>=0);
   if(x[l]<0)x[l]=((c+x[r]-t)+2)%2;
   if(x[r]<0)x[r]=((c+x[l]-t)+2)%2;
   const d=(c+x[l]+x[r]-t)/2;
   if(d!==0&&d!==1){ok=false;break;}
   c=d;
  }
  if(ok&&c===0)result++;
 }
 return result;
}
function exact(q,bits){
 const w=weights(q),t=value(bits),k=w.length>>1;
 const sums=xs=>xs.reduce((a,x)=>a.concat(a.map(s=>s+x)),[0n]);
 const A=new Map();
 for(const x of sums(w.slice(0,k)))A.set(x,(A.get(x)||0n)+1n);
 return sums(w.slice(k)).reduce((r,x)=>r+(A.get(t-x)||0n),0n);
}
let state=362107;
const rnd=n=>((state=(Math.imul(state,1664525)+1013904223)|0)>>>8)%n;
const shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;};
let cases=0;
for(let n=4;n<=18;n+=2)for(let k=0;k<40;k++){
 const q=shuffle(ord(n)), bits= k&1 ? ord(n).map(()=>rnd(2)) : alternating(n);
 check(countByMin(q,bits)===exact(q,bits));cases++;
}
const block=[4,3,0,1,2,5];
for(const r of [2,3,4,8,12,128]){
 const n=6*r,q=ord(r).flatMap(i=>block.map(j=>6*i+j)), b=alternating(n),w=weights(q),T=value(b);
 check(atMin(q).length===r&&w.every(x=>x<T));
 check(new Set(w).size===w.length&&q.every((v,i)=>(v&1)!==(q[(i+1)%n]&1)));
 for(let j=0;j<r;j++){
  const [a,b,c,d,e]=w.slice(6*j,6*j+5);
  check(a+b+c+d===42n<<BigInt(6*j));
  check(d+e===42n<<BigInt(6*j));
 }
 if(r<=12)check(countByMin(q,b)===1n<<BigInt(r));
 if(r<=4)check(exact(q,b)===1n<<BigInt(r));
}
console.log({cases,largeExampleColumns:768});
~~~

</details>


## A planar shared-matching block with three zero-boundary witnesses

There is a ternary analogue of the earlier twelve-column block with count \(2^t+1\). One may now concatenate \(a\) binary blocks and \(b\) ternary blocks in **any** order, with \(a+b\ge1\). The resulting legal alternating-target instance has one selector cycle, a planar bipartite subcubic support, a shared matching, and exactly \(2^a3^b+1\) solutions.

Use the earlier twelve-column path \((0,9,10,7,8,5,6,3,4,1,2,11)\) and the new eighteen-column path
\[
  (0,5,6,15,16,13,14,11,12,9,10,7,8,3,4,1,2,17).
\]
Shift each path into its consecutive numerical interval, link its last column to the first of the next, and close the final selector edge to column zero. Every interior column shares exactly one numerical edge with the selector, and no endpoint shares an internal edge. The links between consecutive intervals supply the remaining shared edges, while the closing edge is selector-only. Thus the shared edges remain a matching and all simple degrees are at most three. The two edge sets respect numerical parity. In the eighteen-column block, the nonshared numerical edges have lower labels \(0,2,4,6,8,10,12,14,16\) with side colors \(0,1,0,0,1,0,1,0,1\), respectively. These colors separate every interlacing pair. The twelve-column block has the analogous coloring \(0,1,0,1,0,1\); chords in different intervals never interlace. By drawing each color on its own side of the selector cycle this certifies planarity for the whole family. The highest numerical column is only paired in selector edges with local column two and global column zero, both strictly below the second highest set target bit. Therefore the usual strict weight condition holds.

**Exact boundary count.** For a block of length \(n\), let \(S\) be the sum of its internal selected weights, measured from its own column zero. With incoming state \((c,s)\) and outgoing state \((d,e)\), carry first and selector second, the local requirement is
\[
 S = T_n + 2^n d - c - s - 2^{n-1}e,\qquad
 T_n = 2(2^n-1)/3 .
\]
This follows by summing the column equations with place weights; conversely equality gives the ordinary unique carry sequence with the prescribed terminal carry. The transfer entry counts the subsets with that required sum. In state order \(00,01,10,11\) both matrices have the form
\[
 B_z =
 \begin{pmatrix}
 z&0&0&0\\0&1&0&0\\0&1&0&0\\0&0&0&0
 \end{pmatrix},
 \qquad z=2\ \text{or}\ 3 .
\]
For the new block the three subsets for boundary \(00\to00\), using zero-based indices along its seventeen internal selector edges, are \(\{3,4,9,10,13,14\}\), \(\{1,2,7,8,15,16\}\), and \(\{5,6,11,12,13,15,16\}\). The code below checks the complete matrix, not just this entry. On concatenation both outer carries are zero and the closing selector bit is identified, so only diagonal entries \(00,00\) and \(01,01\) are used. They contribute the product of the \(z\)'s and one, respectively. For repeated ternary blocks the local-minimum parameter from the previous section is \(6b+1\), as compared to \(4a+1\) for repeated binary blocks. In these examples the number of solutions remains exponential in that parameter even under all the strong structural restrictions, but is below the upper bound \(2^k\).

**Finite search boundary.** Within the block design with end columns \(0,n-1\), neither endpoint sharing internally, and every interior column incident to exactly one common edge, the shared pairs are forced to be \((1,2),(3,4),\ldots,(n-3,n-2)\). Bipartiteness forces each pair to be traversed odd-first, so there is only a permutation of the pairs to choose. With a \(00\to00\) witness, \(n\) must be a multiple of six: every interior weight is divisible by three, and \(T_n=2\sum_{j=0}^{n/2-1}4^j\) is zero modulo three exactly when \(3\mid n/2\). This design can be joined in a plane cycle if the local numerical chords admit two colors on the local closed selector order. Exhaustive checks at sizes 6, 12, 18 found 0, 1, and 18 such planar admissible permutations; at size 18, five have three zero-boundary solutions, and none has more. This is a minimal size claim **only within this block design**. The mixed counts were also checked using integer subset-sum enumeration independently of the transfer, for one- and two-block instances (up to 36 columns).

<details>
<summary>Executable transfer census and mixed-block checks (JavaScript)</summary>

~~~js
const ord=n=>Array.from({length:n},(_,i)=>i);
const path=p=>[0,...p.flatMap(j=>[2*j+1,2*j+2]),2*p.length+1];
function* perms(a){if(!a.length){yield [];return;} for(const [i,x] of a.entries())for(const p of perms(a.filter((_,k)=>i!==k)))yield [x,...p];}
const mins=q=>q.slice(1,-1).filter((x,j)=>x<q[j]&&x<q[j+2]).length;
function trans(q){
 const n=q.length,H=1<<n,t=(H-1)*2/3, a=Array.from({length:4},()=>Array(4).fill(0));
 const w=q.slice(1).map((v,i)=>(1<<v)+(1<<q[i]));
 const sums=w.reduce((x,k)=>x.concat(x.map(s=>s+k)),[0]),hist=new Map();
 for(const x of sums)hist.set(x,(hist.get(x)||0)+1);
 for(let l=0;l<4;l++)for(let r=0;r<4;r++)a[l][r]=hist.get(t+(r>>1)*H-(l>>1)-(l&1)-(r&1)*(H>>1))||0;
 return a;
}
function colors(q){
 const n=q.length,pos=ord(n),E=[];q.forEach((v,i)=>pos[v]=i);
 for(let i=0;i<n-1;i++){
  const a=Math.min(pos[i],pos[i+1]),b=Math.max(pos[i],pos[i+1]);
  if(b-a!==1&&b-a!==n-1)E.push({a,b,j:i});
 }
 const K=E.map(({a,b})=>E.flatMap(({a:c,b:d},j)=>a<c&&c<b&&b<d||c<a&&a<d&&d<b?[j]:[]));
 const C=E.map(()=>-1);
 for(let i=0;i<E.length;i++)if(C[i]<0){
  C[i]=0;const Q=[i];
  for(const u of Q)for(const v of K[u]){if(C[v]===C[u])return null;if(C[v]<0){C[v]=1-C[u];Q.push(v);}}
 }
 return [E.map((x,j)=>[x.j,C[j]]),K];
}
const check=b=>{if(!b)throw Error('check failed');};
const P12=[0,9,10,7,8,5,6,3,4,1,2,11],P18=[0,5,6,15,16,13,14,11,12,9,10,7,8,3,4,1,2,17];
const form=a=>JSON.stringify([[a,0,0,0],[0,1,0,0],[0,1,0,0],[0,0,0,0]]);
check(JSON.stringify(trans(P12))===form(2));
check(JSON.stringify(trans(P18))===form(3));
let census=[];
for(const n of [6,12,18]){
 let admissible=0,planar=0,buckets=Array(4).fill(0);
 for(const p of perms(ord(n/2-1))){
  if(p.some((v,i)=>p[i+1]===v+1))continue;
  const q=path(p);if(q[1]===1||q.at(-2)===n-2)continue;
  admissible++;if(!colors(q))continue;
  const d=trans(q)[0][0];check(d<=3);planar++;buckets[d]++;
 }
 census.push([n,admissible,planar,buckets]);
}
check(JSON.stringify(census)===JSON.stringify([[6,1,0,[0,0,0,0]],[12,36,1,[0,0,1,0]],[18,13208,18,[1,4,8,5]]]));
function concat(blocks){
 let q=[],s=0;
 for(const p of blocks){q.push(...p.map(v=>s+v));s+=p.length;}
 return q;
}
const T=n=>((1n<<BigInt(n))-1n)*2n/3n;
function legal(q){
 const n=q.length,w=q.map((v,i)=>(1n<<BigInt(v))+(1n<<BigInt(q[(i+1)%n]))),degree=ord(n).map(()=>new Set()),shared=ord(n).map(()=>0);
 const edge=(u,v)=>{degree[u].add(v);degree[v].add(u);};
 for(let i=0;i<n-1;i++)edge(i,i+1);
 q.forEach((v,i)=>{const u=q[(i+1)%n];check((v&1)!==(u&1));if(Math.abs(u-v)===1){shared[u]++;shared[v]++;}edge(u,v);});
 check(degree.every(x=>x.size<=3)&&shared.every(x=>x<=1));
 check(w.every(s=>s<T(n))&&new Set(w).size===n&&colors(q));
 return w;
}
function exact(w){
 const sums=L=>L.reduce((s,x)=>s.concat(s.map(a=>a+x)),[0n]),k=w.length>>1,target=T(w.length),A=new Map();
 for(const x of sums(w.slice(0,k)))A.set(x,(A.get(x)||0)+1);
 return sums(w.slice(k)).reduce((n,x)=>n+(A.get(target-x)||0),0);
}
for(const [p,n] of [[[P12],3],[[P18],4],[[P12,P12],5],[[P12,P18],7],[[P18,P18],10]]){
 check(exact(legal(concat(p)))===n);
}
const big=concat(Array.from({length:48},(_,i)=>i&1?P12:P18));
legal(big);check(mins([big.at(-1),...big,big[0]])===1+24*(4+6));
console.log({census,positive18:trans(P18),largeColumns:big.length});
~~~

</details>

## Count by affine closure and a cover of the nonlinear columns

The number of numerical local minima is not a lower bound on counting
time, even on the family that attains the corresponding witness bound.
There is another parameter computed from the actual target and from
linear implications between carry and selector bits.

Use one binary variable per selector edge and \(N-1\) for the numerical
carries; the two outside carries are zero. Keep parallel selector and
carry wires distinct. For each column its Boolean relation consists of
the rows of
\[
 c+s+r=t+2d
\]
where \(t\) is the target bit and the pinned outside carries are
respected. Any two of the three inputs \(c,s,r\) determine the third by
parity and then determine \(d\). There are at most four rows before any
propagation.

**Affine closure.** Start with the full affine space \(A\) of the wire
bits, incorporating any pins. For each column, discard every allowed
row not in the projection of \(A\) onto its ports. If the remaining
set \(R_i\) is empty, the answer is zero. Otherwise intersect \(A\)
with all affine equations valid on \(R_i\), lifted to the full wire
space. Repeat until nothing changes. Each step retains every true
solution. Each effective step lowers dimension, and the projected
spaces, row membership, and new equations can all be computed by
Gaussian elimination over \(\mathbb F_2\). Testing the at most sixteen
linear forms on the four ports suffices to find the new equations. At
most \(2N-1\) rank increases are possible.

At a fixed point, the local projection is exactly the affine hull of
\(R_i\): the projection contains \(R_i\) by its definition, and the
equations of the hull give the reverse inclusion. Thus any column for
which \(R_i\) is already affine imposes no further restriction in
\(A\). Call the other \(b\) columns nonlinear. If \(b=0\), there are
exactly \(2^{\dim A}\) solutions. There is no overcount from carry
assignments: the selected edges determine carries uniquely with the
initial carry fixed. The same argument applies to a system after pins.

**Cover the nonlinear columns.** A single pin on either incident
selector bit leaves at most two rows at its column, since the free
choice of one other input fixes the final two bits. Thus at a covered
column, after restricting to a branch and closing again, its allowed
rows are empty, a singleton, or an affine pair. Columns already affine
stay affine when their projections are restricted. Pick a maximum
matching of size \(\nu\) on the selector edges whose endpoints are both
nonlinear. Use those matching edges and one incident selector edge per
unmatched nonlinear column as the pin set. There are at most
\(b-\nu\) such bits. The maximum matching is a union-of-paths-and-cycles
computation on the selector cycle, not a general graph optimization.

Let \(\rho\) be the dimension of the projection of \(A\) onto those
pin bits. Enumerate only those \(2^\rho\) assignments (a basis of the
projection gives them without duplicates). For each assignment
restrict \(A\), close, and either return zero or count the resulting
affine space by its dimension. The branches are disjoint and cover all
solutions. In particular
\[
 \rho\le\min(b-\nu,\dim A),\qquad
 \text{time }2^\rho\operatorname{poly}(N),\qquad
 \text{working space }\operatorname{poly}(N).
\]
No special target bits or plane drawing are needed. One can choose
between this bound and the preceding local-minimum bound after the
polynomial preprocessing. This matching is one explicit cover; it is
not claimed to minimize projection rank among all choices of pins.

**Separation even with exponentially many solutions.** Revisit the
six-column path \((4,3,0,1,2,5)\) repeated \(k\) times in consecutive
numerical intervals and closed into a cycle, at the alternating target
with low bit zero. Here closure alone counts the \(2^k\) solutions.
In a block with incoming numerical carry zero, let \(a\) be the
selector bit on \((3,0)\), with local column labels. Starting from the
lowest column gives these affine implications in order:

| Local column | Selector bit determined there | Outgoing carry |
|---|---|---|
| 0 | \((0,1)=a\) | \(a\) |
| 1 | \((1,2)=1\) | \(a\) |
| 2 | \((2,5)=1\oplus a\) | \(1\) |
| 3 | \((3,4)=a\) | \(a\) |
| 4 | selector edge to preceding block \(=0\) | \(a\) |
| 5 | selector edge to following block \(=0\) | \(0\) |

Indeed, at column 0 with target zero the two selector bits must
coincide. At columns 1 and 4 the incoming carry and one selector bit
coincide; at column 5 those two inputs are complementary. These
relations leave only two rows in each corresponding restricted
projection, so each displayed implication is added by affine closure.
At columns 2 and 3 a known input is already sufficient for the two-row
argument. The zero carry into the next block proves the claim by
induction. The closing selector edge agrees with both endpoint
requirements. Each block has exactly one free bit and no remaining
nonlinear column. For \(k\ge2\) all weights are below the target, as in
the earlier construction; the example does not need the shared edges
to be a matching. This gives polynomial-time exact counting despite
unbounded local minima and exponentially many witnesses, without
listing those witnesses.

**Checks.** An implementation using affine row elimination and a
fixed selector cover agreed with an independent integer-sum
meet-in-the-middle count on 842 cases, including all targets for
four small layouts and seeded generated cycles of 3 through 15
columns. The count used all assignments of the chosen cover for these
checks, not a rank-based shortcut. The number of selected cover bits
was checked against exhaustive matching among the nonlinear columns.
The repeated six-column block had no unresolved nonlinear column and
dimension exactly \(k\) in seven checks through 288 columns.

## Count by the residual quadratic span

Linear information can be obtained by combining different columns,
even after the local affine-hull rule stops. An exact polynomial-space
algorithm has time \(2^r\operatorname{poly}(N)\), where \(r\) is the
dimension of the span of the remaining quadratic parts after the
linear consequences described below have been removed. The algorithm
does not require alternation or any graph restriction.

**Boolean equations.** In column \(i\) let \(c_i\) be the incoming
carry and \(s_i,r_i\) its two selector bits. Over \(\mathbb F_2\), the
integer equality \(c_i+s_i+r_i=t_i+2c_{i+1}\) is equivalent to
\[
 c_i+s_i+r_i=t_i,\qquad
 c_{i+1}=c_i s_i+(1+t_i)(c_i+s_i).
\]
The first equation fixes the third input from any chosen two. For
\(t_i=1\) the resulting carry is the AND of those two, and for
\(t_i=0\) it is their OR. This also explains why the second relation
can use any two inputs if parity is imposed. Substitute
\(c_i=t_i+s_i+r_i\) for each incoming carry, impose \(c_0=0\) and use
\(c_N=0\) in the final column. Now only the \(N\) selector bits
remain, with one affine equation and at most \(N\) equations of
degree two. All polynomials are square-free since \(x^2=x\) on
Boolean inputs. Every zero of this system is a solution of the original
instance, with unique carries.

**Remove shared quadratic terms.** Represent the current affine
space by free coordinates \(z\). Row-reduce the equations on
square-free quadratic monomials, carrying their affine parts along.
Every row with zero quadratic part is an affine equation (or an
inconsistency). Restrict to those affine equations by substitution and
repeat, as some earlier quadratic terms may now cancel. Any
nonredundant restriction lowers dimension, so this takes polynomial
time. At stability keep the \(r\) equations \(q_1(z),\ldots,q_r(z)\)
whose quadratic parts are independent. In the current coordinates the
rank is independent of the choice of affine parametrization:
an invertible affine coordinate change induces an invertible linear
map on degree-at-most-two functions modulo affine functions.
This procedure does not purport to find all affine consequences.
The local affine-hull rule can also supply affine equations before
or between these passes.

**Count without guessing coordinates.** On the final affine space
of dimension \(d\), use the character expansion
\[
 \#\{z:q_i(z)=0\ \forall i\}
 =2^{-r}\sum_{\lambda\in\mathbb F_2^r}
       \sum_{z\in\mathbb F_2^d}(-1)^{\sum_i\lambda_i q_i(z)} .
\]
This is the standard character-sum approach to counting zeros of
quadratic equations; see [Luo and Cheng (2025)](https://doi.org/10.3934/math.2025619)
for a treatment over finite fields. Here the structural application
is to the carry/selector equations and to dependencies after
affine substitution, not a new character identity.

For completeness each inner sum costs polynomial time. If there is a
cross term \(xy\), write the exponent as
\(xy+xA(w)+yB(w)+C(w)\) with \(A,B\) affine and \(C\) quadratic. Summing
over \(x,y\) gives \(2(-1)^{C(w)+A(w)B(w)}\), since for each \(y\)
the sum over \(x\) vanishes unless \(y=A(w)\). Remove two variables
and repeat; an affine exponent has sum zero if nonconstant, or
\(\pm2^j\) in its \(j\) remaining variables otherwise. Integer
accumulators use polynomially many bits. The algorithm can choose
between this bound, enumerating the final \(d\) bits, and the previous
local-minimum and affine-cover bounds.

**Strict separation from local affine propagation.** Take selector
order \((3,1,2,0)\), target \(14\), and selector bits \(a,b,c,e\) in
cycle-edge order. All weights \(10,6,5,9\) are below the target.
Column zero imposes \(e=c\) and sends carry \(c\). Column one then
imposes \(b=1+a+c\) and sends carry \(ac\). Using parity at column two
and the carry constraints at the last two columns, the remaining
system in \(a,c\) is
\[
 ac+a=0,\qquad ac+a+c+1=0,\qquad ac=0.
\]
To see the middle equation, column two has target bit one and sends
carry \(bc=ac\) once its parity holds. Column three has target bit one,
so its parity gives the middle equation; its terminal carry condition
can use selectors \(a,e=c\), giving the last equation. On the local
affine space \((a,c)\in\mathbb F_2^2\), the three conditions exclude
three distinct single points. Each surviving local triple spans its
whole local projection (the pair of displayed input values
recovers \(a,c\) in each of columns 1, 2 and 3), so no local affine
restriction can remove those points. In contrast, taking the XOR of
the first two equations gives \(c=1\); then the last yields \(a=0\).
The residual quadratic rank is zero and the unique subset has
weights \(5,9\). The example uses an arbitrary, nonalternating target;
no separation on the whole hard restricted class is claimed.

**Checks.** Boolean substitution, reduction on quadratic monomials,
and exact character summation agreed with independent
meet-in-the-middle integer sums on 1,080 seeded cycle/target cases
of 3 through 14 columns, and for all 16 targets of the displayed
four-column cycle. The single-exponent evaluation separately
matched direct summation for 260 generated quadratic functions of up
to twelve variables. These checks do not imply a bound on \(r\) in
the general case.


## Count by interleaving the two selector chains

In the bipartite shared-matching class, exact counting and decision
take \(O^*(2^{N/4})\) deterministic time **and polynomial working
space**. This retains the worst-case exponent of the two-half table,
without that table's space cost, and improves the earlier
polynomial-space \(O^*(2^{N/3})\) bound. Planarity is not needed; for
planar inputs the separate separator bound is still stronger in the
worst case.

**The bits needed for a pair.** Use the two selector chains from the
bottom to the top singleton and write \(m=(N-2)/2\) for the numerical
pairs. Enumerate the same at most six boundary settings
\((\beta,u,v,\gamma)\), with \(u+v+\gamma=1\) and an empty chain's top
bit equal to \(\beta\). Fix the starting and ending numerical carries
to \(\beta,\gamma\), respectively. Process pairs in any interleaving
that preserves the order of each selector chain. At a processed pair
the incoming selector \(a\) is already determined, either by
\(\beta\) or by its predecessor. Its lower and upper numerical
carries \(c,d\) satisfy \(d=1\oplus a\oplus c\). Therefore knowing
**either** numerical carry determines the other one, and then the
outgoing selector is \(b=\operatorname{NOR}(a,c)\). Check agreement
if both carries were already assigned. Check the last outgoing
selector of each chain against its singleton bit. The internal
choice and intermediate carry are unique by the pair signature.

Call a pair a source of the interleaving if it is interior in
numerical order and neither numerical neighbor precedes it in the
interleaving. The two end pairs have fixed boundary carries and are
not sources. A non-source needs no guess, because any earlier
numerical neighbor has already assigned their shared carry. A
source has no known numerical carry: only its two incident pair
constraints could have assigned one, and neither of its neighbors
has been processed. Branch on its lower carry, then apply the pair
rule. Every solution follows exactly one branch sequence, because
the full solution determines every guessed carry. Conversely, an
accepted branch satisfies the pair equations, wire equalities, and
two singleton conditions, and thus gives exactly one subset. In
particular, the numerical carry shared by two early scans cannot be
silently overwritten when they meet.

**Choose the best interleaving without searching all of them.** A
state \((i,j)\) consists of the processed prefixes of lengths \(i,j\)
of the two chains. Advance by one pair from either chain. The cost
is one if that pair is a source and zero otherwise. This cost can
be evaluated in constant time from its numerical neighbors'
positions in the two chains. The minimum path cost \(s\) in the
prefix grid, and an interleaving attaining it, are computed in
\(O(m^2)\) time and space. This minimizes the number of sources among
all chain-preserving interleavings, not the actual number of
branches surviving consistency checks. Two numerically adjacent
pairs cannot both be sources: the later of them has the earlier
as a neighbor. Hence the sources form an independent set in the
path on the \(m-2\) interior pairs, and
\[
  s\le \left\lfloor\frac{m-1}{2}\right\rfloor.
\]
The full algorithm takes \(O^*(2^s)\) time and polynomial working
space, using depth-first enumeration with rollback. If \(s=0\),
there are at most six solutions (at most three if a selector chain
is empty); there is at most one per boundary setting.

**Separation from a single numerical direction.** In the known
planar descending-run examples of \(m=6t-1\) pairs, scanning in
descending numerical order follows the selector chain and has
\(s=0\), whereas the original selector cycle has \(m\) numerical
local minima. To separate this scan from run compression, put the
even-indexed and the odd-indexed pairs on distinct chains, each in
descending order, indexed from zero. For \(m\ge5\) both chains are
nonempty, the only common edges are the designated pairs, and every
weight is below the alternating target. No consecutive numerical
pairs are linked on a selector chain, so there are \(m\) runs even
before compression. The original selector cycle has \(m-1\)
numerical local minima. Nevertheless a descending numerical scan
preserves both chain orders, so \(s=0\). No planarity assertion is
needed for this second example.

In the two-chain example the descending scan starts at
\((\gamma,\beta,\beta)\) and updates a three-bit state
\((d,a,h)\mapsto(1\oplus a\oplus d,h,\operatorname{NOR}(a,1\oplus a\oplus d))\).
Here \(h\) is the already available selector bit for the next pair;
the bit produced by the present pair is used two positions later.
After \(m\) steps the first bit must be \(\beta\), and the last two
are the top selector bits, in an order that does not affect their
sum. The only directed cycle is \(100\to001\to110\to100\); the other
transitions are \(000\to100,\ 010\to000,\ 011\to010,\ 101\to011,\
111\to110\). For \(m\ge5\), \(m\equiv2\pmod3\), the valid initial
states are \(000,011,111\), with final states \(001,110,100\),
respectively. This gives exactly three solutions. Other widths have
no solution by the modular condition. Thus the polynomial cases
are not merely instances detected as empty.

**Checks.** The checker compares the grid optimum with explicit
enumeration of all interleavings, and the count with independent
integer subset sums, on 1,761 legal layouts (238 positive), including
all pair orders and chain splits through six pairs and a seeded sample
through twelve. This includes 26 two-page layouts. Both growing
families were checked at seven widths through 768 columns. These
checks do not affect the proof or imply a better worst-case bound.

<details>
<summary>Executable interleaving counter and independent checks (JavaScript)</summary>

~~~js
const assert=(x,m)=>{if(!x)throw Error(m)};
const range=n=>Array.from({length:n},(_,i)=>i), bit=i=>1n<<BigInt(i);
const target=n=>2n*(bit(n)-1n)/3n;
function weights(p){return p.map((a,i)=>bit(a)+bit(p[(i+1)%p.length]));}
function layout(A,B,n){
 return [0,...A.flatMap(i=>[2*i+1,2*i+2]),2*n+1,...B.slice().reverse().flatMap(i=>[2*i+2,2*i+1])];
}
function plane(p){let e=p.map((a,i)=>[a,p[(i+1)%p.length]].sort((a,b)=>a-b)).filter(([a,b])=>b>a+1);let adj=e.map(([a,b])=>e.map(([c,d],i)=>a<c&&c<b&&b<d||c<a&&a<d&&d<b?i:-1).filter(i=>i>=0));let col=[];for(let i=0;i<e.length;i++)if(col[i]===undefined){col[i]=0;let q=[i];for(let j of q)for(let k of adj[j])if(col[k]===undefined){col[k]=1-col[j];q.push(k)}else if(col[j]===col[k])return false;}return true;}
function legit(A,B,m){return [A,B].every(v=>!v.length||v[0]!==0&&v.at(-1)!==m-1&&v.every((x,j)=>!j||x!==v[j-1]+1));}
function mins(o){return o.filter((x,i)=>x<o[(i+o.length-1)%o.length]&&x<o[(i+1)%o.length]).length;}
let seed=270042153;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%n};
function dp(A,B){
 let m=A.length+B.length,apos=Array(m).fill(Infinity),bpos=Array(m).fill(Infinity);
 A.forEach((v,i)=>apos[v]=i);B.forEach((v,i)=>bpos[v]=i);
 let F=Array.from({length:A.length+1},()=>Array(B.length+1).fill(Infinity)),prev=new Map;F[0][0]=0;
 for(let a=0;a<=A.length;a++)for(let b=0;b<=B.length;b++){
  const done=v=>apos[v]<a||bpos[v]<b;
  for(let [v,c,d] of [[A[a],a+1,b],[B[b],a,b+1]])if(v!==undefined){
   let delta=Number(v>0&&v<m-1&&!done(v-1)&&!done(v+1));
   if(F[a][b]+delta<F[c][d]){F[c][d]=F[a][b]+delta;prev.set(c+','+d,[a,b,v]);}
  }
 }
 let a=A.length,b=B.length,z=[];while(a||b){let v;[a,b,v]=prev.get(a+','+b);z.push(v);}
 return [F[A.length][B.length],z.reverse()];
}
function count(A,B,p){let m=p.length,who=Array(m),nxt=Array(m),end=Array(m),ans=0n;[A,B].forEach((C,h)=>C.forEach((v,i)=>{who[v]=h;if(i+1<C.length)nxt[v]=C[i+1];else end[v]=h;}));
for(let beta=0;beta<2;beta++)for(let u=0;u<2;u++)for(let v=0;v<2;v++){let g=1-u-v;if(g<0||(!A.length&&u!==beta)||(!B.length&&v!==beta))continue;
let C=Array(m+1),X=Array(m);C[0]=beta;C[m]=g;if(A.length)X[A[0]]=beta;if(B.length)X[B[0]]=beta;
function run(j){if(j===m){ans++;return;}let i=p[j],a=X[i];assert(a!==undefined,'topological');
let ci=C[i],di=C[i+1];
for(let c=0;c<2;c++){let d=1^a^c,b=Number(!(a||c));if(ci!==undefined&&c!==ci||di!==undefined&&d!==di)continue;
if(end[i]!==undefined&&b!==[u,v][end[i]])continue;C[i]=c;C[i+1]=d;if(nxt[i]!==undefined){assert(X[nxt[i]]===undefined,'single input');X[nxt[i]]=b;}
run(j+1);C[i]=ci;C[i+1]=di;if(nxt[i]!==undefined)X[nxt[i]]=undefined;}
}
run(0);}
return ans;
}
function brute(p){let w=weights(p),t=target(p.length),k=w.length>>1;let inc=z=>z.reduce((a,x)=>a.concat(a.map(s=>s+x)),[0n]);
 let c=0n,d=new Map;for(let v of inc(w.slice(0,k)))d.set(v,(d.get(v)||0n)+1n);for(let v of inc(w.slice(k)))c+=d.get(t-v)||0n;return c;
}
function shuffle(a){for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
function costly(p){let m=p.length, seen=new Set,s=0;for(let i of p){if(i>0&&i<m-1&&!seen.has(i-1)&&!seen.has(i+1))s++;seen.add(i);}return s;}
function allMerges(A,B){
 let best=Infinity;
 function rec(i,j,p){if(i+j===A.length+B.length){best=Math.min(best,costly(p));return;}if(i<A.length)rec(i+1,j,p.concat(A[i]));if(j<B.length)rec(i,j+1,p.concat(B[j]));}
 rec(0,0,[]);return best;
}
let checked=0,positive=0,planeCount=0,maxCost=0;
function test(A,D,m){
 if(!legit(A,D,m))return;
 let p=layout(A,D,m),n=p.length;
 assert(p.length===2*m+2&&new Set(p).size===p.length,'cycle');
 assert(p.every((v,i)=>(v^p[(i+1)%n])&1)&&weights(p).every(w=>w<target(n)),'parity/base');
 assert(p.filter((v,i)=>Math.abs(v-p[(i+1)%n])===1).length===m,'shared');
 let [k,ord]=dp(A,D);
 assert(k===allMerges(A,D)&&costly(ord)===k&&k<=Math.floor((m-1)/2),'optimization or bound');
 let got=count(A,D,ord),want=brute(p);
 assert(got===want,'exact mismatch '+p+' '+got+' '+want);
 checked++;positive+=+(want>0);planeCount+=+plane(p);maxCost=Math.max(k,maxCost);
}
function perms(a){if(a.length===0)return [[]];return a.flatMap((x,k)=>perms(a.filter((_,i)=>i!==k)).map(p=>[x,...p]));}
for(let m=2;m<=6;m++)for(let o of perms(range(m)))for(let cut=0;cut<=m;cut++)test(o.slice(0,cut),o.slice(cut),m);
for(let m=7;m<=12;m++)for(let j=0;j<90;j++){let o=shuffle(range(m)),cut=rnd(m+1);test(o.slice(0,cut),o.slice(cut),m);}
let witnesses=[];
for(let m of [5,11,23,47,95,191,383]){
 let A=range(m).reverse(),p=layout(A,[],m);let [s,z]=dp(A,[]);
 assert(legit(A,[],m)&&plane(p)&&s===0&&mins(p)===m&&count(A,[],z)===3n,'known planar family');
 let X=A.filter(i=>i%2),Y=A.filter(i=>!(i%2)),q=layout(X,Y,m);let [ss,zz]=dp(X,Y);
 assert(legit(X,Y,m)&&ss===0&&mins(q)===m-1&&count(X,Y,zz)===3n,'two-chain family');
 witnesses.push({N:2*m+2,k:m,kTwoChain:m-1,guesses:s,count:3});
}
console.log({checked,positive,planeCount,maxCost,witnesses});
~~~

</details>


## Two-ended selector scans give smaller branch certificates

A pair can also be evaluated from the outgoing end of a selector
chain. This may leave more than one candidate local row, but choosing
the scan order to minimize a certified branch bound can be done in
polynomial time. The previous \(O^*(2^{N/4})\)-time,
polynomial-space guarantee remains; no improvement to the general
worst-case exponent is claimed here.

**Local branch factors.** For a fixed admissible boundary setting,
each chain can be processed from either end. Its unprocessed pairs
form one interval. At the front we know the incoming selector \(a\);
at the back we know the outgoing selector \(b\); on a singleton
interval we know both. For pair \(i\), the numerical carries are
known exactly when their respective numerical neighbors have already
been processed, or when they are fixed boundary carries. Inspect the
four rows of the pair relation \((a,b,c,d)\):
\[
 (0,1,0,1),\quad (0,0,1,0),\quad
 (1,0,0,0),\quad (1,0,1,1).
\]
With \(a\) known, at most two rows remain if no carry is known, and
at most one otherwise. With only \(b\) known on the selector side,
at most three, two, or one rows remain when zero, one, or two
numerical carries are known, respectively. If both selector bits
are known, the same bound as for \(a\) alone suffices. These factors
are the maximum fiber sizes of the projections of this four-row
table onto the known positions, so they apply even if the actual
boundary values vary across earlier branches.

**The optimal certificate.** At a state store the endpoints of
the two unprocessed intervals. Each move deletes one endpoint of
a nonempty interval. Its branch factor depends only on the four
endpoints, since the state identifies exactly the processed set.
A shortest-product dynamic program minimizes the product \(P\) of
the local factors from start to finish, with at most
\(O((|A|+1)^2(|B|+1)^2)\) states for chains \(A,B\). Products have
\(O(N)\) bits, and no search tree is stored. Follow the same
optimal endpoint order for each admissible boundary setting,
branching on the compatible rows and assigning their four wire bits
with rollback. At every depth there are at most \(P\) surviving
partial interpretations. An accepted complete branch is exactly a
solution, as all pair and singleton relations and all common wire
values agree. Thus this counts in \(O^*(P)\) time and polynomial
space. This optimizes a certificate, not the size of the actual
tree after pruning. The forward-only schedules are among the
choices, so \(P\le 2^s\): using both selector endpoints at a
singleton can only improve its bound.

**An exponential separation of the certificates.** Take \(m=4k+1\)
pairs, indexed from zero, and one nonempty selector chain with
three consecutive lists:
\[
 (1,3,\ldots,4k-1),\qquad (0,4,\ldots,4k),\qquad
 (2,6,\ldots,4k-2).
\]
The other chain is the direct singleton link. No selector step between
pairs is \(i\to i+1\); the first pair is not zero and the last is not
\(m-1\). Hence the designated pairs are the only common edges.
Traversing each pair low to high yields the usual simple bipartite
subcubic alternating instance with strict weight bound. We do not
require planarity for this family.

The only forward interleaving processes all \(2k\) odd pairs first,
each with neither numerical neighbor known. Its certificate is
\(2^{2k}=4^k\). Instead process the final list from the back before
starting the odd pairs from the front. Each of the \(k\) final-list
pairs has a known \(b\) and initially neither carry known, costing
at most three. Every odd pair then touches a processed pair of
that list; it has a known \(a\) and at least one known carry.
Finally all the multiples-of-four pairs see both carries, including
the fixed exterior ones. The certificate is at most \(3^k\) for the
two-ended optimum, and the displayed schedule itself costs \(3^k\).
This separates the two guaranteed branch bounds, not necessarily
the node counts of implementations with pruning.

The separation occurs for arbitrarily large nonempty instances.
Write \(\mathrm G(c,a)=(1\oplus a\oplus c,\operatorname{NOR}(a,c))\).
Introduce the selector bit \(x\) joining the first list to the
second, and the bit \(y\) joining the second to the third. Given
\((\beta,x,y)\), process pair zero with \(\mathrm G(\beta,x)\);
its carry, the first-list input \(\beta\), the second-list output
of pair zero, and \(y\) form a state of four bits. The remaining
numerical groups of four have list order \(1,3,1,2\); apply
\(\mathrm G\) to the current carry and that list's bit, updating
both. Encode a state \((c,a,b,e)\) as \(c+2a+4b+8e\).
The resulting map, in index order zero through fifteen, is
\[
  (5,13,13,2,0,8,8,3,0,2,2,5,1,3,3,0).
\]
For the eight \((\beta,x,y)\) in lexicographic order, the input
codes are \(5,13,0,8,2,10,3,11\). After one iteration all are on
three-cycles, so it suffices to check \(k=1,2,3\) for the output
condition \(a=x,\ b=y,\ c+\beta+e=1\). Exactly two states pass for
\(k=1\) (initial codes \(5,3\)); none pass for \(k=2,3\).
Thus the family has two solutions when \(k\equiv1\pmod3\) and none
otherwise. This direct transfer also counts the family in
polynomial time; it is a witness about the scan parameters, not a
family hard for all algorithms.

**Checks.** With the earlier interleaving checker's definitions
through its integer subset-sum routine, append the following code
in place of its test loop. It verifies against integer sums on
415 legal layouts, 243 of them nonempty, and independently
enumerates all endpoint schedules on 271 layouts. The certificate
improves on 27 layouts (12 nonempty). Checks also cover \(k\le12\)
with both scan types and the finite-state period through \(k=96\).

<details>
<summary>Executable two-ended scan and independent checks (JavaScript)</summary>

~~~js
const gate=[];
for(const a of [0,1]) for(const c of [0,1])gate.push([a,Number(!(a||c)),c,1^a^c]);
const fcost=[];
for(let mask=0;mask<16;mask++){
 const h=new Map;
 for(const v of gate){const k=v.reduce((x,b,j)=>x+(mask&(1<<j)&&b?1<<j:0),0);h.set(k,(h.get(k)||0)+1);}
 fcost[mask]=Math.max(...h.values());
}
function opt2(A,B){
 const m=A.length+B.length,chains=[A,B],where=[];
 chains.forEach((v,k)=>v.forEach((i,j)=>where[i]=[2*k,j]));
 const seed=[0,A.length,0,B.length], memo=new Map;
 function expand(pos){
  const done=i=>{const [k,j]=where[i];return j<pos[k]||j>=pos[k+1];};
  const out=[];
  for(const k of [0,2])if(pos[k]<pos[k+1]){
   for(const front of pos[k]+1===pos[k+1]?[true]:[true,false]){
    let v=chains[k/2][front?pos[k]:pos[k+1]-1];
    let mask=(front?1:2)|(pos[k]+1===pos[k+1]?2:0)|(v===0||done(v-1)?4:0)|(v===m-1||done(v+1)?8:0);
    const nn=pos.slice();nn[front?k:k+1]+=front?1:-1;out.push([nn,v,fcost[mask]]);
   }
  }
  return out;
 }
 function solve(pos){
  const key=pos.join(),z=memo.get(key);if(z)return z;
  let best=null;for(const [n,v,c] of expand(pos)){
   let z=BigInt(c)*solve(n)[0];
   if(!best||z<best[0])best=[z,n,v];
  }
  const out=best??[1n];memo.set(key,out);return out;
 }
 const opt=solve(seed)[0],order=[];let z=seed;
 while(solve(z)[1]){let i;[,z,i]=solve(z);order.push(i);}
 return [opt,order];
}
function allSchedules(A,B){let best=null;
 let m=A.length+B.length;
 function step(Q,R,used,prod){
  if(!Q.length&&!R.length){if(best===null||prod<best)best=prod;return;}
  for(const [a,b,swap] of [[Q,R,false],[R,Q,true]])if(a.length){
   for(const j of a.length===1?[0]:[0,a.length-1]){
    let p=a[j],n=a.filter((_,k)=>k!==j);
    let known=(j===0?1:2)|(a.length===1?2:0)|(p===0||used.has(p-1)?4:0)|(p===m-1||used.has(p+1)?8:0);
    used.add(p);step(swap?b:n,swap?n:b,used,prod*BigInt(fcost[known]));used.delete(p);
   }
  }
 }
 step(A,B,new Set,1n);return best;
}
function count2(A,B,p){
 const m=p.length;
 // selector wires indexed by contiguous chains, with A's end wire at |A|
 const X=Array(m),Y=Array(m);
 [A,B].forEach((C,j)=>{let b=j?A.length+1:0;C.forEach((v,i)=>{X[v]=b+i;Y[v]=b+i+1;});});
 let sum=0n;
 for(const beta of [0,1])for(const u of [0,1])for(const v of [0,1]){
  const gamma=1-u-v;if(gamma<0||(!A.length&&u!==beta)||(!B.length&&v!==beta))continue;
  const sel=Array(m+2),num=Array(m+1);
  sel[0]=sel[A.length+1]=beta;sel[A.length]=u;sel[m+1]=v;num[0]=beta;num[m]=gamma;
  function go(j){
   if(j===m){sum++;return;}
   const i=p[j],keys=[X[i],Y[i],i,i+1],arr=[sel,sel,num,num],old=keys.map((k,r)=>arr[r][k]);
   for(const row of gate)if(old.every((t,k)=>t===undefined||t===row[k])){
    keys.forEach((k,r)=>arr[r][k]=row[r]);go(j+1);keys.forEach((k,r)=>arr[r][k]=old[r]);
   }
  }
  go(0);
 }
 return sum;
}
function shuffle(a){for(let i=a.length-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
function fam(k){return [range(2*k).map(i=>2*i+1).concat(range(k+1).map(i=>4*i),range(k).map(i=>4*i+2)),[]];}
const G=(d,a)=>[1^a^d,Number(!(a||d))];
const enc=v=>v.reduce((q,x,j)=>q+2**j*x,0);
const dec=(n,k)=>range(k).map(j=>n>>j&1);
const J=range(16).map(i=>{
 const [c,a,b,e]=dec(i,4);
 const [d,a1]=G(c,a),[f,e1]=G(d,e),[g,a2]=G(f,a1),[h,b1]=G(g,b);
 return enc([h,a2,b1,e1]);
});
function fast(k){let out=[];
 for(const beta of [0,1])for(const x of [0,1])for(const y of [0,1]){
  const [c,b]=G(beta,x);let j=enc([c,beta,b,y]),i=j;
  for(let n=0;n<k;n++)i=J[i];const [d,a,v,u]=dec(i,4);
  if(a===x&&v===y&&d+beta+u===1)out.push([beta,x,y,j,i]);
 }
 return out;
}
let checked=0,improved=0,nonzero=0,bidir=0,certified=0;
function test(A,B){
 const m=A.length+B.length;if(!legit(A,B,m))return;
 const p=layout(A,B,m),[s,z]=dp(A,B),[t,w]=opt2(A,B);
 assert(t<=2n**BigInt(s),'forward scan included');
 if(m<=7){assert(t===allSchedules(A,B),'all interval schedules');certified++;}
 let n=brute(p);assert(count2(A,B,w)===n&&count(A,B,z)===n,'integer-sum checks');
 checked++;improved+=+(t<2n**BigInt(s));nonzero+=+(n>0n);bidir+=+(n>0n&&t<2n**BigInt(s));
}
function perms(a){if(a.length===0)return [[]];return a.flatMap((x,k)=>perms(a.filter((_,i)=>i!==k)).map(p=>[x,...p]));}
for(let m=2;m<=5;m++)for(let q of perms(range(m)))for(let c=0;c<=m;c++)test(q.slice(0,c),q.slice(c));
for(let m=6;m<=12;m++)for(let j=0;j<90;j++){let q=shuffle(range(m)),c=rnd(m+1);test(q.slice(0,c),q.slice(c));}
const tr=[];
for(let k=1;k<=12;k++){
 const [A,B]=fam(k),[s]=dp(A,B),[t,p]=opt2(A,B),n=count2(A,B,p);
 assert(legit(A,B,A.length)&&s===2*k&&t===3n**BigInt(k)&&n===BigInt(fast(k).length),'family');
 if(k<=3)assert(n===brute(layout(A,B,A.length)),'integer verification family');
 tr.push([k,s,t.toString(),n.toString()]);
}
let large=0;
for(let k=1;k<=96;k++){
 const [A,B]=fam(k),p=layout(A,B,A.length);
 assert(legit(A,B,A.length)&&p.every((v,i)=>(v^p[(i+1)%p.length])&1)&&weights(p).every(w=>w<target(p.length)),'valid family');
 assert(fast(k).length===(k%3===1?2:0),'periodic family');large++;
}
console.log({checked,improved,nonzero,bidir,certified,tr,large});
~~~

</details>


## Independent witness multiplication in planar blocks

The earlier family \(2^a3^b+1\) leaves the second contribution
equal to one. In the same planar, bipartite, degree-three
shared-matching class one can instead realize **every**
\[
      2^a3^b+2^c3^d\qquad (a,b,c,d\ge0)
\]
with \(O(1+a+b+c+d)\) columns. The two summands count disjoint
sets of witnesses: the wraparound selector bit is zero in one and
one in the other. The construction is by independently
multiplying the two boundary contributions, not by solving an
arbitrary instance or trying to represent every positive integer.

**Three boundary states suffice.** Take any even-width block of the
endpoint form used above: the selector enters at the lowest column
and exits at the highest, and the target bits are \(0,1,\ldots,0,1\).
Every internal selector weight is a multiple of three because its
endpoints have opposite numerical parity. In the boundary sum
formula for a block, reducing modulo three therefore gives
\[
       d+e \equiv c+s-T_n \pmod 3 .
\]
The two incoming states with \(c+s=1\) have identical rows, since
only their sum enters the block. The outgoing combination
\((d,e)=(1,0)\) is impossible: in the final column, target bit one,
the two remaining inputs sum to at most two, not the three needed
for carry one. Thus retain only one output representative for
each boundary sum \(0,1,2\), respectively \(00,01,11\). In this
three-state basis every row can be nonzero only at the column
given by the cyclic shift by \(-T_n\bmod3\). The nonzero entry,
if any, is the number of internal subsets with the required sum.
These transfers compose by ordinary matrix multiplication, since
a state at a joint is the same carry and selector bit for both
blocks. The two physical outer carries are zero, so the count for a
closed selector cycle is the sum of the \(00,00\) and \(01,01\)
entries of the product. There is no third term.

**Explicit planar blocks.** In increasing-width notation use the
following selector paths:
\[
\begin{aligned}
 R &=(0,11,12,9,10,1,2,7,8,13,14,5,6,3,4,15),\\
 E &=(0,7,8,13,14,3,4,11,12,9,10,5,6,1,2,15),\\
 D &=(0,15,16,13,14,1,2,11,12,9,10,7,8,5,6,3,4,17).
\end{aligned}
\]
The transfer for \(R\) routes \(i\) to \(i-1\bmod3\) with
multiplicity one for all three inputs. The transfer for \(E\)
routes the same way, with input multiplicities \(1,1,3\) in
state order \(00,01,11\). The transfer for \(D\) is diagonal
with multiplicities \(2,1,1\). These identities can be checked
by enumerating subsets of the internal selector edges and using
the boundary sum formula. The numerical chords of \(R,E,D\), in
order of their lower numerical endpoints \(0,2,4,\ldots\), can
be colored respectively
\[
 (0,0,1,0,1,0,1,1),\qquad
 (0,1,1,0,0,1,0,1),\qquad
 (0,0,1,0,1,0,1,0,1).
\]
In each block all interlacing chord pairs have different colors.
The selector cycle gives the reference circular order. Upon
concatenation, the chords of one block lie within its own interval
of the circular order. The edges between consecutive blocks are
shared and introduce no chords. Thus the same two-page drawing
works for every product. Within each block the designated common
edges are a matching, and neither terminal is incident to an
internal common edge. Joining consecutive blocks extends that
matching, while the closing selector edge is not numerical. All
edges respect parity, and the highest two columns are not
selector neighbors. Since the total width here is at least six,
a selector edge from the highest column to any other column has
weight strictly below the alternating target. The same holds for
all edges that avoid the highest column.

**Independent amplifiers.** The product \(R^3\) is the identity.
Use \(D\) to multiply the first diagonal entry by two, and \(ER^2\)
to multiply the third diagonal entry by three, leaving the other
entries unchanged. For either amplifier, conjugating by powers of
\(R\) (use a complementary power afterward) puts the multiplication
on any chosen state. These resulting diagonal matrices commute,
so concatenate products to put \(2^a3^b,2^c3^d,1\) on the three
diagonals. Use \(R^3\) if both contributions are one. If desired
one can also choose any product of powers of two and three on the
third diagonal without changing the closed-instance count. Every
multiplication uses bounded width, hence the claimed linear
size bound. For example, the counts \(12=6+6\) and \(30=12+18\)
are not of the preceding mixed-block form \(2^a3^b+1\).

**Checks.** All sixteen boundary conditions of each of the three
blocks were checked both by integer subset sums and by pair scans.
The full cyclic counts of nine constructed cases (up to 672
columns) and 128 mixed products were independently checked via a
numerical scan tracking the open selector wires, without using block
boundaries. The checker verifies the weight, common-edge and
two-page conditions on every checked concatenation.

<details>
<summary>Executable boundary, planarity and independent frontier checks (JavaScript)</summary>

~~~js
const ord=n=>Array.from({length:n},(_,i)=>i);
const path=p=>[0,...p.flatMap(j=>[2*j+1,2*j+2]),2*p.length+1];
function* perms(a){if(!a.length){yield [];return;} for(const [i,x] of a.entries())for(const p of perms(a.filter((_,k)=>i!==k)))yield [x,...p];}
const mins=q=>q.slice(1,-1).filter((x,j)=>x<q[j]&&x<q[j+2]).length;
function trans(q){
 const n=q.length,H=1<<n,t=(H-1)*2/3, a=Array.from({length:4},()=>Array(4).fill(0));
 const w=q.slice(1).map((v,i)=>(1<<v)+(1<<q[i]));
 const sums=w.reduce((x,k)=>x.concat(x.map(s=>s+k)),[0]),hist=new Map();
 for(const x of sums)hist.set(x,(hist.get(x)||0)+1);
 for(let l=0;l<4;l++)for(let r=0;r<4;r++)a[l][r]=hist.get(t+(r>>1)*H-(l>>1)-(l&1)-(r&1)*(H>>1))||0;
 return a;
}
function colors(q){
 const n=q.length,pos=ord(n),E=[];q.forEach((v,i)=>pos[v]=i);
 for(let i=0;i<n-1;i++){
  const a=Math.min(pos[i],pos[i+1]),b=Math.max(pos[i],pos[i+1]);
  if(b-a!==1&&b-a!==n-1)E.push({a,b,j:i});
 }
 const K=E.map(({a,b})=>E.flatMap(({a:c,b:d},j)=>a<c&&c<b&&b<d||c<a&&a<d&&d<b?[j]:[]));
 const C=E.map(()=>-1);
 for(let i=0;i<E.length;i++)if(C[i]<0){
  C[i]=0;const Q=[i];
  for(const u of Q)for(const v of K[u]){if(C[v]===C[u])return null;if(C[v]<0){C[v]=1-C[u];Q.push(v);}}
 }
 return [E.map((x,j)=>[x.j,C[j]]),K];
}
const check=b=>{if(!b)throw Error('check failed');};
const P12=[0,9,10,7,8,5,6,3,4,1,2,11],P18=[0,5,6,15,16,13,14,11,12,9,10,7,8,3,4,1,2,17];
const form=a=>JSON.stringify([[a,0,0,0],[0,1,0,0],[0,1,0,0],[0,0,0,0]]);
check(JSON.stringify(trans(P12))===form(2));
check(JSON.stringify(trans(P18))===form(3));
const legalPath=q=>q[1]!==1&&q.at(-2)!==q.length-2&&!q.slice(1,-2).some((v,i)=>i%2===1&&q[i+2]===v+1);
function dpTrans(q){
 let n=q.length,m=(n-2)/2,order=q.slice(1,-1).filter((_,j)=>!(j%2)).map(v=>(v-1)/2);
 const out=Array.from({length:4},()=>Array(4).fill(0));
 for(let c=0;c<2;c++)for(let s=0;s<2;s++){
  const out0=s^c,first=c|s; // x+c+s=2*carry with x=c^s 
  for(let mask=0;mask<2**m;mask++){
   let x=first,b=[];for(let i=0;i<m;i++){let a=mask>>i&1;b[i]=+(a===0&&x===0);x=1^a^x;}
   let a=out0,ok=true;
   for(let i of order){if((mask>>i&1)!==a){ok=false;break;}a=b[i];}
   if(!ok)continue;
   // x + a + e = 1 + 2*d
   let e=1^x^a,d=(x+a+e-1)/2;
   out[2*c+s][2*d+e]++;
  }
 }
 return out;
}
const R=[0,11,12,9,10,1,2,7,8,13,14,5,6,3,4,15];
const D=[0,15,16,13,14,1,2,11,12,9,10,7,8,5,6,3,4,17];
const E=[0,7,8,13,14,3,4,11,12,9,10,5,6,1,2,15];
function reduce3(t){
 check(JSON.stringify(t[1])===JSON.stringify(t[2]));
 check(t.every(r=>!r[2]));return [t[0],t[1],t[3]].map(r=>[r[0],r[1],r[3]].map(BigInt));
}
const mul=(A,B)=>A.map(r=>ord(3).map(j=>r.reduce((n,x,k)=>n+x*B[k][j],0n)));
const I=ord(3).map(i=>ord(3).map(j=>BigInt(i===j)));
const prod=ls=>ls.reduce((M,q)=>mul(M,reduce3(dpTrans(q))),I);
const pretty=M=>M.map(r=>r.map(String));
const diag=a=>a.map((v,i)=>ord(3).map(j=>i===j?BigInt(v):0n));
const same=(A,B)=>JSON.stringify(pretty(A))===JSON.stringify(pretty(B));
check(same(prod([R,R,R]),I));
check(same(prod([D]),diag([2,1,1])));
check(same(prod([E,R,R]),diag([1,1,3])));
for(const q of [R,D,E]){check(colors(q)!==null);check(JSON.stringify(dpTrans(q))===JSON.stringify(trans(q)));}
function convert(prime,i){
 // Source index i moves to the base amplifier index under a shift down p.
 const target=prime===2?0:2, p=(i-target+3)%3;
 const core=prime===2?[D]:[E,R,R];
 return Array(p).fill(R).concat(core,Array((3-p)%3).fill(R));
}
function construct(exps){
 const ll=[];
 for(let i=0;i<3;i++)for(let g=0;g<2;g++){
  let num=exps[i][g];for(let j=0;j<num;j++)ll.push(...convert(g?3:2,i));
 }
 return ll.length?ll:[R,R,R];
}
function concat(blocks){let q=[],i=0;for(let p of blocks){q.push(...p.map(v=>v+i));i+=p.length;}return q;}
function checkLegal(q){
 const n=q.length,W=1n<<BigInt(n),u=2n*(W-1n)/3n,l=ord(n).map(()=>0);
 check(q.length===new Set(q).size&&colors(q)!==null);
 q.forEach((v,j)=>{let b=q[(j+1)%n];check((v&1)!==(b&1));check((1n<<BigInt(v))+(1n<<BigInt(b))<u);
 if(Math.abs(v-b)===1){l[v]++;l[b]++;}});
 check(l.every((v,i)=>v===Number(i>0&&i<n-1)));
}
function frontier(q){
 // Independent numerical scan of the full selector cycle; no block boundaries are used.
 let n=q.length,pr=ord(n).map(()=>[]);
 q.forEach((v,j)=>{let u=q[(j+1)%n],l=Math.min(v,u),r=Math.max(v,u);pr[l].push([j,true]);pr[r].push([j,false]);});
 let tab=new Map([[0n,1n]]),peak=1;
 for(let i=0;i<n;i++){
  const out=new Map;
  for(let [state,k] of tab)for(let l=0;l<2;l++)for(let r=0;r<2;r++){
   let c=Number(state&1n),d=(c+l+r-(i&1))/2;if(d!==0&&d!==1)continue;
   let b=state&~1n,ok=true;
   for(let z=0;z<2;z++){
    const [j,open]=pr[i][z],bit=2n<<BigInt(j),y=z?r:l;
    if(open){check(!(b&bit));if(y)b|=bit;}
    else {if(+(!!(b&bit))!==y){ok=false;break;}b&=~bit;}
   }
   if(!ok)continue;b|=BigInt(d);out.set(b,(out.get(b)||0n)+k);
  }
  tab=out;peak=Math.max(peak,tab.size);
 }
 return [tab.get(0n)||0n,peak];
}
let cfgs=[[[0,0],[0,0],[0,0]],[[1,0],[0,1],[0,0]],[[0,1],[1,0],[0,0]],[[1,1],[1,1],[2,1]],[[2,1],[1,2],[0,0]],[[3,0],[0,2],[0,0]],[[4,2],[3,1],[1,1]],[[1,0],[1,0],[1,0]],[[0,1],[0,1],[0,1]]];
let tests=[];
for(const exps of cfgs){
 let p=construct(exps),q=concat(p);checkLegal(q);
 let val=exps.map(([a,b])=>2n**BigInt(a)*3n**BigInt(b));
 check(same(prod(p),diag(val)));
 let [got,peak]=frontier(q);check(got===val[0]+val[1]);tests.push([q.length,got.toString(),peak]);
}
let mixed=0;
for(let i=1;i<=128;i++){
 let xs=[R,D,E],j=i;
 let blocks=ord(3+(i%6)).map((_,k)=>{j=(Math.imul(j,1664525)+1013904223)>>>0;return xs[j%3];});
 let q=concat(blocks);checkLegal(q);let M=prod(blocks),[c]=frontier(q);
 check(c===M[0][0]+M[1][1]);mixed++;
}
console.log({tests,mixed,colors:[R,D,E].map(q=>colors(q)[0])});
~~~

</details>


## Every nonnegative integer occurs as an exact witness count

For each integer \(K\ge1\) there is a planar, bipartite, subcubic
alternating instance with a single selector cycle and shared edges
forming a matching, with exactly \(K\) witnesses and
\[
           N=24\lfloor\log_2 K\rfloor+18
\]
columns. There is also an eight-column instance with zero witnesses.
No individual weight reaches the target. The construction reads the
binary expansion of \(K\), so its output has polynomial bit length
in the input and can be written in polynomial time. This is a
realizability result for an **explicitly given integer**, not a
reduction from the unknown number of satisfying assignments of a
formula.

**A different kind of tile.** Take \(m\) consecutive numerical pairs
with target bits \(1,0\) in each pair. The tile is specified by two
nonempty lists \(A,B\) partitioning the pair indices
\(\{0,\ldots,m-1\}\). Traverse each listed pair from low column to
high column. Unlike the preceding construction, the numerical wire
and both selector wires go through the tile. Index the eight states
\((c,a_1,a_2)\) or \((d,b_1,b_2)\) by their binary value, carry first.
For a pair the relation is \(d-c=a+2b-1\). Summing over the tile,
the two selector lists telescope. If \(P,Q\) are the sums of
incoming and outgoing selector bits over all its pairs, then
\(Q-P=b_1+b_2-a_1-a_2\) and \(d-c=P+2Q-m\). Hence the weight of the
outgoing three-bit state equals the weight of the incoming state
minus \(m\), modulo three. In particular a tile product with total
pair count divisible by three preserves the set \(\{000,111\}\),
which is exactly the zero-residue class. Here two distinct states
share a residue, allowing transitions between them. The previous
one-selector boundary had only one admissible outgoing state per
residue.

The transfer entry of a tile counts its internal choices, given
the boundary bits. To compute it, one can enumerate the \(m\)
incoming selector bits of the \(m\) pairs, then scan the numerical
order from the boundary carry. Each pair fixes its internal bits and
its outgoing selector bit. Retain the assignment exactly when the
two selector chains agree at every join and at all four selector
terminals. Distinct accepted assignments are distinct choices.
An independent check uses ordinary integer subset sums of the
internal selector edges, including each boundary selector bit as
its one contribution at the corresponding terminal column.

**Planarity under arbitrary concatenation.** Use the following
conditions on a tile. Neither chain starts at pair zero or ends at
pair \(m-1\); no chain has a step \(j\to j+1\). For the planarity
test only, attach a virtual low and a virtual high singleton to
both lists, forming one circular selector order: low singleton,
\(A\), high singleton, reverse \(B\). Add the numerical links from
these singletons to the numerical endpoints. The nonshared
numerical links must have a two-coloring with different colors on
each interlacing pair. The conditions ensure those two boundary
links are chords in this local test.

In the full instance concatenate the \(A\) lists in numerical
tile order, concatenate the \(B\) lists in the same order, and
close them at the two real singletons. In the full circular order,
the two intervals of an earlier tile surround both intervals
of every later tile: the order is \(A_i,A_j,B_j,B_i\) for \(i<j\).
Internal chords of distinct tiles therefore never interlace. At
a tile, the far endpoint of its incoming numerical link lies in
the outer gap between its two intervals; the far endpoint of its
outgoing link lies in their inner gap. These are precisely the
positions represented by the two virtual singletons. This preserves
the local interlacing tests involving either boundary chord,
including the test between those two chords. A numerical link
not incident to a tile has both endpoints within just one of these
gaps; two boundary links that do not touch a common tile never
interlace. Consequently local colorings can be stitched by flipping
all colors of the next tile, if needed, to make its incoming link
agree with the outgoing link of the preceding tile. There is no
last-to-first numerical link, so no closing condition on colors.
This gives a two-page embedding of the whole graph.

The chain restrictions leave exactly the designated numerical pairs
as common edges, also at the joins and the two real singletons.
Every interior column belongs to one pair, so the simple degree is
at most three. All selector edges connect columns of opposite
parity and are distinct; the two chains give one simple cycle.
The two highest columns are not selector neighbors, so every
weight is strictly below the alternating target at these widths.

**Binary digits and a terminal filter.** Use the tiles below,
with zero-based pair indices. The colors, in each row, are listed
by increasing lower numerical endpoint of the nonshared numerical
links in that tile's local singleton test.
    
| Tile | \(A\) | \(B\) | Colors |
|---|---|---|---|
| \(L_0\) | \(2,4,1,0\) | \(3\) | \(010111\) |
| \(L_1\) | \(2\) | \(3,0,4,1\) | \(000111\) |
| \(R\) | \(1\) | \(2,5,0,6,4,3\) | \(00110110\) |
| \(Z\) | \(2,1,0,3\) | \(4,7,6,5\) | \(010100101\) |

In the zero-residue state order \(000,111\), the two twelve-pair
products, and the eight-pair terminal's sums into weight-one states,
are
\[
        L_0R:\begin{pmatrix}2&0\\0&1\end{pmatrix},
 \qquad L_1R:\begin{pmatrix}2&0\\1&1\end{pmatrix},
 \qquad Z:\begin{pmatrix}1\\0\end{pmatrix}.
\]
The rightmost vector is the restriction to incoming states \(000,111\)
and a sum over outgoing states \(001,010,100\), not the full transfer.
These equalities follow from the finite transfer checks below.
The zero bottom target bit with outside carry zero admits just
\(000,111\), with multiplicity one each; the one top target bit
with outside carry zero admits exactly the weight-one states.
There are thus no external pins or conditions on the constructed
instance.

Starting with the row \((1,1)\), read the binary digits of \(K\)
after the leading one, appending \(L_0R\) or \(L_1R\) accordingly.
The row \((x,1)\) becomes \((2x,1)\) or \((2x+1,1)\).
Finally \(Z\) reads out the first coordinate, giving exactly \(K\).
The resulting width is two columns per pair plus the two
singletons. The bound is of optimal order in \(\log K\), since even
without the restrictions an instance on \(N\) selector edges has
at most \(2^N\) subsets. For zero use the single three-pair tile
\(A=(1),B=(2,0)\), with local chord colors \(0011\). Its three
pairs preserve residue zero, so the weight-one terminal cannot be
reached.

**Checks.** All 64 boundary settings of each of the five tiles
were checked by two independent methods: an integer subset-sum
histogram and the pair scan. The full cyclic count was checked
independently by a numerical frontier algorithm, which has no
notion of tiles, on 104 explicit values including every \(K\) from
0 to 99 and a 256-bit value on 6,138 columns. The glued chord
coloring was also checked directly against interlacing pairs on
all those examples through 2,500 columns.

<details>
<summary>Executable tile, gluing and exact witness-count checks (JavaScript)</summary>

~~~js
const ord=n=>Array.from({length:n},(_,i)=>i);
const path=p=>[0,...p.flatMap(j=>[2*j+1,2*j+2]),2*p.length+1];
function* perms(a){if(!a.length){yield [];return;} for(const [i,x] of a.entries())for(const p of perms(a.filter((_,k)=>i!==k)))yield [x,...p];}
const mins=q=>q.slice(1,-1).filter((x,j)=>x<q[j]&&x<q[j+2]).length;
function trans(q){
 const n=q.length,H=1<<n,t=(H-1)*2/3, a=Array.from({length:4},()=>Array(4).fill(0));
 const w=q.slice(1).map((v,i)=>(1<<v)+(1<<q[i]));
 const sums=w.reduce((x,k)=>x.concat(x.map(s=>s+k)),[0]),hist=new Map();
 for(const x of sums)hist.set(x,(hist.get(x)||0)+1);
 for(let l=0;l<4;l++)for(let r=0;r<4;r++)a[l][r]=hist.get(t+(r>>1)*H-(l>>1)-(l&1)-(r&1)*(H>>1))||0;
 return a;
}
function colors(q){
 const n=q.length,pos=ord(n),E=[];q.forEach((v,i)=>pos[v]=i);
 for(let i=0;i<n-1;i++){
  const a=Math.min(pos[i],pos[i+1]),b=Math.max(pos[i],pos[i+1]);
  if(b-a!==1&&b-a!==n-1)E.push({a,b,j:i});
 }
 const K=E.map(({a,b})=>E.flatMap(({a:c,b:d},j)=>a<c&&c<b&&b<d||c<a&&a<d&&d<b?[j]:[]));
 const C=E.map(()=>-1);
 for(let i=0;i<E.length;i++)if(C[i]<0){
  C[i]=0;const Q=[i];
  for(const u of Q)for(const v of K[u]){if(C[v]===C[u])return null;if(C[v]<0){C[v]=1-C[u];Q.push(v);}}
 }
 return [E.map((x,j)=>[x.j,C[j]]),K];
}
const check=b=>{if(!b)throw Error('check failed');};
const P12=[0,9,10,7,8,5,6,3,4,1,2,11],P18=[0,5,6,15,16,13,14,11,12,9,10,7,8,3,4,1,2,17];
const form=a=>JSON.stringify([[a,0,0,0],[0,1,0,0],[0,1,0,0],[0,0,0,0]]);
check(JSON.stringify(trans(P12))===form(2));
check(JSON.stringify(trans(P18))===form(3));
const gp=(c,a)=>[1^a^c,Number(!(a||c))];
const enc=(c,a,b)=>4*c+2*a+b;
function mat(A,B){
 const m=A.length+B.length, O=ord(8).map(()=>ord(8).map(()=>0));
 const z=[0,0],v=ord(m).map(()=>0);
 for(const c0 of [0,1])for(const x of [0,1])for(const y of [0,1]){
 let a0=[x,y];for(let mask=0;mask<2**m;mask++){
  let ok=true;let c=c0;for(let i=0;i<m;i++){let a=mask>>i&1;[c,v[i]]=gp(c,a);}
  for(let t=0;t<2;t++){let a=a0[t];for(const i of [A,B][t]){if((mask>>i&1)!==a){ok=false;break;}a=v[i];}z[t]=a;if(!ok)break;}
  if(ok)O[enc(c0,x,y)][enc(c,z[0],z[1])]++;
 }
 }
 return O;
}
const edges=(A,B)=>[0,...A.flatMap(i=>[2*i+1,2*i+2]),2*(A.length+B.length)+1,...B.slice().reverse().flatMap(i=>[2*i+2,2*i+1])];
const good=(A,B)=>[A,B].every(v=>v.length&&v[0]!==0&&v.at(-1)!==A.length+B.length-1&&v.every((x,j)=>!j||x!==v[j-1]+1));
const sub=(t)=>[0,7].map(i=>[0,7].map(j=>t[i][j]));
const S=[1,2,4];
const terminals=t=>[0,7].map(i=>S.reduce((a,j)=>a+t[i][j],0));
function frontier(q){
 // Independent numerical scan of the full selector cycle; no block boundaries are used.
 let n=q.length,pr=ord(n).map(()=>[]);
 q.forEach((v,j)=>{let u=q[(j+1)%n],l=Math.min(v,u),r=Math.max(v,u);pr[l].push([j,true]);pr[r].push([j,false]);});
 let tab=new Map([[0n,1n]]),peak=1;
 for(let i=0;i<n;i++){
  const out=new Map;
  for(let [state,k] of tab)for(let l=0;l<2;l++)for(let r=0;r<2;r++){
   let c=Number(state&1n),d=(c+l+r-(i&1))/2;if(d!==0&&d!==1)continue;
   let b=state&~1n,ok=true;
   for(let z=0;z<2;z++){
    const [j,open]=pr[i][z],bit=2n<<BigInt(j),y=z?r:l;
    if(open){check(!(b&bit));if(y)b|=bit;}
    else {if(+(!!(b&bit))!==y){ok=false;break;}b&=~bit;}
   }
   if(!ok)continue;b|=BigInt(d);out.set(b,(out.get(b)||0n)+k);
  }
  tab=out;peak=Math.max(peak,tab.size);
 }
 return [tab.get(0n)||0n,peak];
}
const L0={A:[2,4,1,0],B:[3]},L1={A:[2],B:[3,0,4,1]},R={A:[1],B:[2,5,0,6,4,3]};
const Z={A:[2,1,0,3],B:[4,7,6,5]}, NIL={A:[1],B:[2,0]};
const chosen=[L0,L1,R,Z,NIL];
function exactMat(A,B){
 const m=A.length+B.length, n=2*m,H=2**n,t=(H-1)/3;
 const paths=[A,B].map(p=>p.flatMap(x=>[2*x,2*x+1]));
 const w=paths.flatMap(p=>p.slice(1).map((v,j)=>2**v+2**p[j]));
 const hist=w.reduce((x,k)=>x.concat(x.map(s=>s+k)),[0]).reduce((h,s)=>h.set(s,(h.get(s)||0)+1),new Map);
 return ord(8).map(i=>ord(8).map(j=>{
  let c=i>>2,d=j>>2, ins=(i>>1&1)*2**paths[0][0]+(i&1)*2**paths[1][0],outs=(j>>1&1)*2**paths[0].at(-1)+(j&1)*2**paths[1].at(-1);
  return hist.get(t+H*d-c-ins-outs)||0;
 }));
}
const mm=(A,B)=>A.map(r=>ord(8).map(j=>r.reduce((n,x,k)=>n+x*B[k][j],0)));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const {A,B} of chosen){
 check(good(A,B)&&colors(edges(A,B))!==null&&eq(mat(A,B),exactMat(A,B)));
}
const M0=mm(mat(L0.A,L0.B),mat(R.A,R.B)),M1=mm(mat(L1.A,L1.B),mat(R.A,R.B));
check(eq(sub(M0),[[2,0],[0,1]])&&eq(sub(M1),[[2,0],[1,1]])&&eq(terminals(mat(Z.A,Z.B)),[1,0]));
function tiles(n){if(n===0n)return [NIL];return n.toString(2).slice(1).split('').flatMap(b=>[b==='0'?L0:L1,R]).concat(Z);}
function stitch(tiles){let A=[],B=[],u=0;for(let s of tiles){A.push(...s.A.map(x=>u+x));B.push(...s.B.map(x=>u+x));u+=s.A.length+s.B.length;}
 check(good(A,B));return edges(A,B);}
function proofColor(ts){
 const clr=[];let d=0;
 for(let tile of ts){
  let q=edges(tile.A,tile.B), [cs]=colors(q);
  const local=new Map(cs);
  check(local.has(0)&&local.has(q.length-2));
  let flip=local.get(0)^(clr[d]??0);
  for(const [j,z] of cs){
   check(clr[d+j]===undefined||clr[d+j]===(z^flip));clr[d+j]=z^flip;
  }
  d+=q.length-2;
 }
 return clr;
}
function legal(q,t,runPairwise=true){
 const n=q.length,c=proofColor(t);let d=ord(n).map(()=>0),T=2n*((1n<<BigInt(n))-1n)/3n;
 check(q.length===new Set(q).size);q.forEach((v,i)=>{const u=q[(i+1)%n];check((v&1)!==(u&1));check((1n<<BigInt(v))+(1n<<BigInt(u))<T);if(Math.abs(u-v)===1){d[u]++;d[v]++;}});
 check(d.every((x,j)=>x===+(j>0&&j<n-1)));
 if(!runPairwise)return;
 const at=ord(n);q.forEach((x,i)=>at[x]=i);
 let ee=ord(n-1).filter(j=>Math.abs(at[j]-at[j+1])!==1).map(j=>[Math.min(at[j],at[j+1]),Math.max(at[j],at[j+1]),j]);
 check(ee.every(([a,b,j])=>c[j]===0||c[j]===1));
 for(const [a,b,j] of ee)for(const [x,y,k] of ee)if(a<x&&x<b&&b<y)check(c[j]!==c[k]);
}
let checks=0,large=[];
for(const n of ord(100).map(BigInt).concat([1234n,1n<<64n,(1n<<80n)+987654321n,(1n<<256n)-1n])){
 const t=tiles(n),q=stitch(t);legal(q,t,q.length<=2500);
 const [v,s]=frontier(q);check(v===n);checks++;
 if(n>=100n)large.push([q.length,s,v.toString()]);
}
console.log({checks,large,colors:chosen.map(({A,B})=>colors(edges(A,B))[0].map(x=>x[1]).join(''))});
~~~

</details>

### Shorter digit tiles and the limit of serial gluing

The binary construction above can use one nine-pair tile per
nonterminal digit and absorb the final digit into the terminal.
For \(K\ge2\) and \(\ell=\lfloor\log_2 K\rfloor\) it gives
\[
 N=\begin{cases}
 18\ell & K\text{ even},\\
 18\ell-6 & K\text{ odd}.
 \end{cases}
\]
The previous eight- and eighteen-column examples for \(K=0,1\)
remain available. The selector construction and all promises are
unchanged.

| Tile | \(A\) | \(B\) | Colors |
|---|---|---|---|
| \(D_0\) | \(2,4,6\) | \(5,7,0,8,1,3\) | \(0000011111\) |
| \(D_1\) | \(1,4,6,3,2,7\) | \(8,0,5\) | \(0010100011\) |
| \(F_0\) | \(1,5,7,4,3\) | \(6,0,2\) | \(000010111\) |
| \(F_1\) | \(1,3\) | \(4,0,2\) | \(000011\) |

The two \(D_b\) have exactly the respective two-by-two restrictions
of \(L_bR\). The \(F_b\) have terminal vectors \((2,b)^{\mathsf T}\),
obtained by summing entries at outgoing weight one as before. Read
all digits strictly between the leading one and the last digit with
the \(D_b\); the last bit chooses \(F_b\). For the initial row
\((1,1)\) this also covers the two-digit numbers with no middle tile.
There are \(\ell-1\) middle tiles and either eight or five terminal
pairs, giving the displayed sizes. The appendix checks all boundary
entries against the independent subset-sum definition, checks
gluing, and counts all 260 test instances without using tile
boundaries. The largest test integer is \(2^{256}-1\), on 4,584
columns.

**What this architecture cannot do by itself.** Suppose a family
is supplied as an explicit list of bounded-size two-chain tiles
with this serial gluing, including a terminal condition. Then its
count, even if not given in advance, is computable by an eight-state
transfer product. Each of the two selector wires and the numerical
wire contributes one bit at a cut; every global witness corresponds
to exactly one sequence of cut states and one set of local choices
per tile. Multiplication and summation therefore neither lose
witnesses nor introduce multiplicity. There are linearly many
constant-dimension operations; counts have \(O(N)\) bits because
they count assignments to \(O(N)\) edges. The family has a direct
graph certificate as well. If each tile has at most \(s\) pairs,
make one bag per tile with its columns plus the left endpoints of
its at most three incoming wire edges, and include the two singleton
columns as end bags, with incoming endpoints as needed. Internal
edges are covered by a tile bag, external edges by the next bag,
and each column appears in one bag and possibly the next. Thus
the column graph has pathwidth at most \(2s+2\). The same
polynomial-time counting conclusion holds if larger tiles are used
but their eight-state matrices are computable in polynomial time.
In particular, a parsimonious polynomial reduction to an explicit
serial list of such tiles would already give a polynomial-time
algorithm for its source counting problem. The short realization
of each known count does not provide such a reduction. A useful
next target is a composition with an interface that grows, rather
than adding more constant-size digit operations.

<details>
<summary>Verification addendum (append to the JavaScript above)</summary>

~~~js

const D0={A:[2,4,6],B:[5,7,0,8,1,3]},D1={A:[1,4,6,3,2,7],B:[8,0,5]};
const F0={A:[1,5,7,4,3],B:[6,0,2]},F1={A:[1,3],B:[4,0,2]};
const tested=[D0,D1,F0,F1];
for(const {A,B} of tested)check(good(A,B)&&colors(edges(A,B))!==null&&eq(mat(A,B),exactMat(A,B)));
check(eq(sub(mat(D0.A,D0.B)),[[2,0],[0,1]]));
check(eq(sub(mat(D1.A,D1.B)),[[2,0],[1,1]]));
check(eq(terminals(mat(F0.A,F0.B)),[2,0]));
check(eq(terminals(mat(F1.A,F1.B)),[2,1]));
function shorter(n){if(n<2n)return n===0n?[NIL]:[Z];const b=n.toString(2);return b.slice(1,-1).split('').map(x=>x==='0'?D0:D1).concat(n%2n===0n?F0:F1);}
let nc=0,shortPeak=0;
for(let n of ord(256).map(BigInt).concat([1234n,1n<<64n,(1n<<80n)+987654321n,(1n<<256n)-1n])){
 const t=shorter(n),q=stitch(t);legal(q,t,q.length<=2500);const [v,s]=frontier(q);check(v===n);
 const l=n.toString(2).length-1;check(q.length===(n===0n?8:n===1n?18:18*l-(n%2n===0n?0:6)));
 nc++;shortPeak=Math.max(shortPeak,s);
}
console.log({counts:nc,peak:shortPeak,colors:tested.map(({A,B})=>colors(edges(A,B))[0].map(x=>x[1]).join(''))});
~~~

</details>

## A modular flow relaxation with exponentially many false positives

Retain the shared-matching layout and orient all numerical and
selector pair wires forward in their respective chains. A pair
has incoming bits \(a,c\) and outgoing bits \(b,d\). Dropping
the local distinction between the selector and numerical wire
gives the binary modular flow condition
\[
 b+d-a-c\equiv-1\pmod3.
\]
Use the original singleton conditions. This relaxation keeps all
witnesses, but must not be used as a decision or count oracle.
Even in the strong planar class it can have exponentially many
assignments on an instance with no witnesses.

**The only extra row and an exact cardinality repair.** The
residue condition permits \(b+d-a-c=-1\) or \(2\). At value
\(2\) it forces both outputs to one and both inputs to zero, a
valid pair. At value \(-1\) the valid rows are precisely those
with \(b=0\). There is one extra row, \(a=b=c=1,d=0\).
Equivalently each relaxed row has
\[
 b+d-a-c=3b-1-3e_i,\qquad
 e_i=\mathbf 1\{(a,b,c,d)=(1,1,1,0)\}.
\]
Summing across all \(m\) pairs cancels the internal wires, with
net boundary value \(1-3\beta\), where \(\beta\) is the common
bottom bit. For \(Q=\sum_i b_i\), the number of relaxed defects
is exactly
\[
 \sum_i e_i=Q-(m+1)/3+\beta.
\]
Consequently the true count at fixed \(\beta\) is the coefficient
at \(Q=(m+1)/3-\beta\) in the relaxed generating polynomial by
outgoing selector ones. This is a global repair, not a claim that
the polynomial can be computed efficiently. All higher layers are
false positives; lower layers are empty. In particular neither an
unweighted relaxation count nor its nonzeroness is sufficient.

**A planar exponential separation.** Use the three-wire serial
layout and local chord-color certificates from above. Besides
\(D_0\) and \(Z\), take the nine-pair tile \(H\) with lists
\(A=(1,3)\), \(B=(4,7,6,5,0,8,2)\) and chord colors
\(0000101011\) in the same order as above. The residue rule is
unchanged for relaxed transfers. In the zero-residue state order
\(000,111\), the exact transfer on \(H\) is zero and its relaxed
transfer is \(\operatorname{diag}(1,3)\). The corresponding
matrices on \(D_0\) are \(\operatorname{diag}(2,1)\) and
\(\operatorname{diag}(3,3)\). The terminal vectors on \(Z\) are
\((1,0)^{\mathsf T}\) and \((1,7)^{\mathsf T}\), respectively.
Each relaxed matrix can be obtained by exhaustively assigning bits
on the internal selector wires and using the recurrence
\(d\equiv c+a-b-1\pmod3\), rejecting a carry of two.

Thus \(H^k Z\), \(k\ge1\), has **zero witnesses** but
\(1+7\cdot3^k\) relaxed assignments. The positive comparison family
\(D_0^k Z\) has \(2^k\) witnesses and \(8\cdot3^k\) relaxed
assignments. Both use \(18k+18\) columns, and the original and
relaxed counts use the same singleton restrictions, with no free
external pins. The same full graphs retain the designated shared
matching, bipartiteness, and the stitched plane embedding; the
relaxation changes only the pair relation used in the computation.

For an arbitrary set of pairs the wire sum also gives a cut
condition: outgoing minus incoming crossing bits is \(-|S|\)
modulo three. Known crossing bits can be subtracted first. With
one unknown bit this pins it or rejects the partial assignment;
with two it pins both or imposes equality or complementation,
depending on their signs and the residue. These constraints may
be added in affine preprocessing, but the exponential example
rules out using the entire relaxed system alone as a certificate.
It does not rule out algorithms that also enforce the cardinality
layer or another equivalent condition.

**Checks.** All exact tile boundary matrices were computed by
independent integer subset sums and the pair scan. The modular
matrices were enumerated by selector wires rather than by witness
choices. Direct enumeration without tile cuts on the four
instances at \(k=0,1\) also checked the relaxed count, the defect
formula and the cardinality repair. The ordinary numerical
frontier checker agreed with exact counts in both families for
\(0\le k\le64\), including 1,170 columns.

<details>
<summary>Verification addendum (append to the original tile JavaScript)</summary>

~~~js

const H={A:[1,3],B:[4,7,6,5,0,8,2]},J={A:[2,4,6],B:[5,7,0,8,1,3]};
function rawMod(A,B){
 const m=A.length+B.length,S=ord(8).map(()=>Array(8).fill(0));
 const s=[A,B].map(p=>p.slice(1).map((v,i)=>[p[i],v]));
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let x=0;x<2**(m-2);x++){
  const a=Array(m),b=Array(m);let h=0;
  [A,B].forEach((C,t)=>{a[C[0]]=i>>(1-t)&1;b[C.at(-1)]=j>>(1-t)&1;for(const [v,w] of s[t])a[w]=b[v]=x>>h++&1;});
  let c=i>>2,ok=true;
  for(let k=0;k<m;k++){const d=(c+a[k]-b[k]+2)%3;if(d===2){ok=false;break;}c=d;}
  if(ok&&c===(j>>2))S[i][j]++;
 }
 return S;
}
for(const t of [H,J,Z]){
 check(eq(mat(t.A,t.B),exactMat(t.A,t.B)));
}
check(eq(sub(rawMod(H.A,H.B)),[[1,0],[0,3]]));
check(eq(sub(rawMod(J.A,J.B)),[[3,0],[0,3]]));
check(eq(terminals(rawMod(Z.A,Z.B)),[1,7]));
check(eq(sub(mat(H.A,H.B)),[[0,0],[0,0]]));
check(eq(sub(mat(J.A,J.B)),[[2,0],[0,1]]));
function direct(A,B){
 const m=A.length+B.length, out=[0n,0n,0n];
 for(let beta=0;beta<2;beta++)for(let u=0;u<2;u++)for(let v=0;v<2;v++){
  const end=1-u-v;if(end<0)continue;
  for(let x=0;x<2**(m-2);x++){
   let h=0,a=[],b=[],c=beta,Q=0,exc=0;
   [A,B].forEach((C,t)=>{a[C[0]]=beta;b[C.at(-1)]=[u,v][t];for(let j=1;j<C.length;j++)a[C[j]]=b[C[j-1]]=x>>h++&1;});
   for(let j=0;j<m;j++){const d=(c+a[j]-b[j]+2)%3;if(d===2){c=-1;break;}exc+=+(d-c!==a[j]+2*b[j]-1);c=d;Q+=b[j];}
   if(c===end){out[0]++;out[1]+=BigInt(!exc);out[2]+=BigInt(Q===(m+1)/3-beta);check(Q===(m+1)/3-beta+exc);}
  }
 }
 return out;
}
let cases=0,full=0;
for(let k=0;k<=64;k++)for(const type of [H,J]){
 const ts=Array(k).fill(type).concat(Z),q=stitch(ts);
 legal(q,ts,q.length<160);
 const exact=type===H&&k>0?0n:2n**BigInt(k);
 const relax=type===H?1n+7n*3n**BigInt(k):8n*3n**BigInt(k);
 check(frontier(q)[0]===exact);
 if(k<=1){
  let A=[],B=[],m=0;
  for(const t of ts){A.push(...t.A.map(i=>i+m));B.push(...t.B.map(i=>i+m));m+=t.A.length+t.B.length;}
  const [a,b,c]=direct(A,B);check(a===relax&&b===exact&&c===exact);full++;
 }
 cases++;
}
console.log({cases,full,colors:[H,J,Z].map(t=>colors(edges(t.A,t.B))[0].map(x=>x[1]).join('')),maxN:18*64+18});
~~~

</details>

## Ordered coverage and the exact-one face

There is a direct reformulation on the original simple column
graph. In the shared-matching class this graph is cubic and
bipartite with even variable vertices \(0,2,\ldots,2m\) and odd
clause vertices \(1,3,\ldots,2m+1\), where \(N=2m+2\).
Pick a binary label \(s\) on the even vertices. For odd vertex
\(2i-1\), write \(r_i\) for the sum of the three labels in its
neighborhood, for \(i=1,\ldots,m+1\). Define prefix discrepancy
\[
 h_0=0,\qquad h_i=\sum_{j=1}^i(r_j-1).
\]
The following conditions characterize the witnesses **bijectively**:
1. \(h_i\in\{0,1\}\) for \(1\le i\le m\), and \(h_{m+1}=0\);
2. if \(h_i=1\) for \(1\le i\le m\), then the label at even
   vertex \(2i\) is zero.

In particular the chosen even vertices always number
\((m+1)/3\), since each contributes to three clause totals.
This can be viewed as an exact cover of the odd vertices with
ordered overlaps and gaps: a double coverage and a zero coverage
must alternate, beginning with a double, and an open discrepancy
blocks the selection of its paired even column. Neither a mere
cardinality test nor ordinary exact cover gives this condition.

**Proof.** Give the bottom even singleton label \(\beta\).
For a common pair, give its upper even vertex the outgoing
selector label \(s=b\). The pair truth table has \(d=b\)
except in the row \(a=c=1,b=0,d=1\). Write \(h=d-b\).
The four rows are exactly
\[
 a+c+b=1+h,\qquad d=b+h,\qquad b+h\le1
\]
on binary \(a,b,c,d,h\). At the lower odd vertex, \(a\) is
its selector predecessor's label; \(c\) is the numerical
predecessor's label plus the previous \(h\) (take zero
discrepancy at the bottom singleton); \(b\) is the label of
its neighboring even vertex in the common pair. These are three
distinct graph neighbors: equality of the two predecessor
vertices would be a common edge outside the designated matching.
Thus the pair equation becomes \(r_i=1+h_i-h_{i-1}\).
At the top odd singleton the equation is \(r_{m+1}=1-h_m\),
including the possibility of a direct selector edge from the
bottom. This proves necessity. Conversely, compute the \(h_i\)
from the labels; the two conditions make all reconstructed wire
bits binary and satisfy these same equations, including both
singletons. The pair truth table recovers the internal choice and
carry uniquely. This also proves uniqueness.

**The fractional relaxation cannot detect infeasibility.**
On this face \(h_i=0\) for all \(i\), counting witnesses is
literally the exact-one problem on the cubic bipartite graph:
select even vertices such that every odd vertex has exactly one
selected neighbor. At the level of local convex hulls the point
\(s_v=1/3\), \(h_i=0\) is feasible for every graph in the class.
For each pair its marginal tuple is the average of the three
allowed rows with \(h=0\); at the bottom it is the average of
the \(\beta=0,1\) settings with weights \(2/3,1/3\); at the top
it is the average of the three allowed settings. Hence gluing
the exact pair hulls by equality of wire marginals, and even
imposing the global cardinality, still leaves this fractional
point whenever \(m+1\) is divisible by three. The family
\(H^kZ\) from the modular-flow section has that divisibility
and no witnesses. This is a failure of the local relaxation,
not a claim about higher-order hierarchies.

**The exact-one face can lose all witnesses on positive inputs.**
Use the same serial gluing and two-page certificates. Take the
nine-pair tile \(Q\) with
\(A=(1)\), \(B=(2,8,7,5,4,3,0,6)\) and chord colors
\(0010101101\). On the zero-residue states \(000,111\) its
transfer is
\[
 \begin{pmatrix}1&0\\1&0\end{pmatrix}.
\]
If one keeps only rows with \(d=b\) at each pair, the transfer
on those states is zero. This last assertion is obtained by
the same boundary enumeration with the row \(a=c=1\) removed.
For \(D_0^k Q Z\) the ordinary count is
\((1,1)\operatorname{diag}(2,1)^k(1,1)^{\mathsf T}=2^k+1\);
the count of exact-one labelings is zero because every path
through \(Q\) needs a discrepancy. This uses \(18k+36\)
columns for \(k\ge0\), with no external pins and all the
previous strong planar promises.

**Checks.** The label counter was compared with the independent
numerical frontier count on 695 layouts, 34 with plane certificates,
and an additional exhaustive eight-pair scan through the 263
two-page layouts with the list-order symmetry removed. The family
\(D_0^kQZ\) was checked numerically for \(0\le k\le64\), up to
1,188 columns. Direct graph counting at \(k=0,1\) found
\((2,0)\), \((3,0)\) for ordinary and exact-one counts. These
are finite checks of the representation and tile data, not a
general complexity claim about ordered coverage.

<details>
<summary>Verification addendum (append to the original tile JavaScript)</summary>

~~~js
function matFace(A,B){
 const m=A.length+B.length, O=ord(8).map(()=>ord(8).map(()=>0));
 const z=[0,0],v=ord(m).map(()=>0);
 for(const c0 of [0,1])for(const x of [0,1])for(const y of [0,1]){
 let a0=[x,y];for(let mask=0;mask<2**m;mask++){
  let ok=true;let c=c0;for(let i=0;i<m;i++){let a=mask>>i&1;if(a&&c){ok=false;break;}[c,v[i]]=gp(c,a);}
  if(!ok)continue; for(let t=0;t<2;t++){let a=a0[t];for(const i of [A,B][t]){if((mask>>i&1)!==a){ok=false;break;}a=v[i];}z[t]=a;if(!ok)break;}
  if(ok)O[enc(c0,x,y)][enc(c,z[0],z[1])]++;
 }
 }
 return O;
}

function graphForm(q){
 const n=q.length/2, v=ord(n).map(j=>2*j), prop=ord(n).map(j=>new Set());
 const link=(x,y)=>{if(x&1)[x,y]=[y,x];prop[(y-1)>>1].add(x>>1);};
 for(let i=1;i<q.length;i++)link(i-1,i);
 q.forEach((x,i)=>link(x,q[(i+1)%q.length]));
 check(prop.every(x=>x.size===3));return prop.map(x=>[...x]);
}
function graphCount(q){
 const p=graphForm(q),n=p.length;
 let exact=0,face=0,device=Array(n).fill(0);
 if(n%3)return [0,0];
 function visit(i,k){
  if(k===0){
   let h=0,z=true;
   for(let j=0;j<n;j++){
    h+=p[j].reduce((a,v)=>a+device[v],0)-1;
    if(h<0||h>1||(h&& (j===n-1||device[j+1])))return;
    if(h)z=false;
   }
   exact++;face+=Number(z);return;
  }
  for(let j=i;j<=n-k;j++){device[j]=1;visit(j+1,k-1);device[j]=0;}
 }
 visit(0,n/3);
 return [exact,face];
}
let layoutN=0,planar=0,positive=0,strict=null,faceYes=null;
function trial(A,B){
 if(!good(A,B))return;
 const q=edges(A,B),[exact,face]=graphCount(q);
 check(BigInt(exact)===frontier(q)[0]);layoutN++;
 if(exact)positive++;
 if(colors(q)){planar++;if(exact>0&&face===0&&!strict)strict={A,B,q,exact,face};if(face>0&&!faceYes)faceYes={A,B,q,exact,face};}
}
for(let m=2;m<=6;m++)for(let p of perms(ord(m)))for(let k=1;k<m;k++){
 if(p[0]<p[k])trial(p.slice(0,k),p.slice(k));
}
let j=78391;const step=()=>j=(Math.imul(j,1664525)+1013904223)>>>0;
for(let m of [8,11,14,17,20])for(let t=0;t<100;t++){
 let p=ord(m);for(let n=m-1;n>0;n--){let k=step()%(n+1);[p[k],p[n]]=[p[n],p[k]];}
 let k=1+step()%(m-1);trial(p.slice(0,k),p.slice(k));
}
for(const t of [Z,L0,L1,R,NIL])trial(t.A,t.B);
check(layoutN===695 && planar===34 && positive===220);
let planar18=0;
for(const p of perms(ord(8)))for(let k=1;k<8;k++){
 if(p[0]>p[k])continue;const A=p.slice(0,k),B=p.slice(k);if(!good(A,B))continue;
 const q=edges(A,B);if(!colors(q))continue;
 check(BigInt(graphCount(q)[0])===frontier(q)[0]);planar18++;
}
check(planar18===263);


const Q={A:[1],B:[2,8,7,5,4,3,0,6]},J={A:[2,4,6],B:[5,7,0,8,1,3]};
for(const t of [Q,J,Z])check(eq(mat(t.A,t.B),exactMat(t.A,t.B)));
check(eq(sub(mat(Q.A,Q.B)),[[1,0],[1,0]]));
check(eq(sub(matFace(Q.A,Q.B)),[[0,0],[0,0]]));
for(let k=0;k<=64;k++){
 const ts=Array(k).fill(J).concat(Q,Z),q=stitch(ts);legal(q,ts,q.length<160);
 const expect=2n**BigInt(k)+1n;
 check(frontier(q)[0]===expect);
 if(k<=1){const [x,y]=graphCount(q);check(BigInt(x)===expect&&y===0);}
}
~~~

</details>

## Exact discrepancy profiles in planar families

Call a pair discrepant if \(h=d-b=1\) in the ordered-coverage
formulation. This is a property of a genuine witness, not the
invalid row in the earlier modular relaxation. Write \(z\) for
a marker of the number of discrepant pairs and weight every
true local row by \(z^h\). A weighted transfer entry is now
the polynomial summing these monomials over internal choices.
At a gluing, discrepancies add and the same three-bit states
must match, so ordinary polynomial matrix multiplication
composes these profiles with no extra multiplicity.

In the zero-residue states \(000,111\) the weighted matrices for
the already certified tiles are
\[
 D_0(z)=\begin{pmatrix}2&0\\0&1\end{pmatrix},\qquad
 D_1(z)=\begin{pmatrix}z^2+z^3&0\\1&z\end{pmatrix},\qquad
 Q(z)=\begin{pmatrix}z&0\\z&0\end{pmatrix}.
\]
The terminal \(Z\), after summing into the weight-one states,
still gives \((1,0)^{\mathsf T}\), and the starting row remains
\((1,1)\). These entries are finite enumerations. In one
implementation, enumerate incoming selectors and scan forward
using NOR and parity. Independently, enumerate bits of the
internal selector edges, directly apply \(d=c+a+2b-1\), and
reject any value outside the binary range. In each algorithm
record \(d-b\) after every accepted pair. The check below
compares all coefficients at all 64 boundary settings.

**A single discrepancy can be compatible with arbitrarily many
witnesses, and a linear number can be unavoidable.** For
\(D_0^k Q^r Z\), \(k\ge0,r\ge1\), the profile is
\((2^k+1)z^r\) on \(18(k+r)+18\) columns. Thus every witness
in one instance can be required to have the same specified
positive number of discrepancies. In contrast, the profile of
\(D_1^k Z\), \(k\ge1\), is
\[
 (z^2+z^3)^k+
 \sum_{j=0}^{k-1}z^j(z^2+z^3)^{k-1-j}.
\]
Indeed a path either starts in \(000\) and stays there, or starts
in \(111\) and switches to \(000\) once after \(j\) self-loops.
This gives \(2^{k+1}-1\) witnesses on \(N=18k+18\) columns,
with minimum discrepancy count \(k-1\) and maximum \(3k\).
The minimum follows from the term \(j=k-1\); the maximum comes
from choosing \(z^3\) in every factor of the first term.
The latter witness starts in \(000\), hence has \(\beta=0\).

For any layout, \(h=1\) needs \(a=1\), so the total discrepancy
is at most \(P=\sum a\). From the shared-matching cardinality
identity, \(P=(m+1)/3+\beta-u-v\le N/6+1\). The maximum
\(3k=N/6-3\) in the planar example is therefore within a
constant of this general bound. Conversely a search for witnesses
with sublinear discrepancy cannot handle all positive instances,
even in the strong planar class. This does not bound the time
of general counting algorithms.

Besides the independent weighted tile checks, the ordinary
full numerical frontier checked the sums of coefficients for
both families at \(0\le k\le64\), using \(r=2\) in the first
family. Those checks count without any tile cuts; the profile
proof uses the checked local coefficients.

<details>
<summary>Verification addendum (append to the original tile JavaScript)</summary>

~~~js

function weightMat(A,B){
 const m=A.length+B.length, O=ord(8).map(()=>ord(8).map(()=>Array(m+1).fill(0)));
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let mask=0;mask<2**m;mask++){
  let c=i>>2, defects=0, y=Array(m);
  for(let k=0;k<m;k++){const a=mask>>k&1;defects+=a&c;[c,y[k]]=gp(c,a);}
  if(c!==(j>>2))continue;
  if([A,B].every((C,t)=>C.every((v,p)=>(mask>>v&1)===(p===0?(i>>(1-t)&1):y[C[p-1]]))&&y[C.at(-1)]===(j>>(1-t)&1)))O[i][j][defects]++;
 }
 return O;
}

const P0={A:[2,4,6],B:[5,7,0,8,1,3]},P1={A:[1,4,6,3,2,7],B:[8,0,5]},Q={A:[1],B:[2,8,7,5,4,3,0,6]};
function independentProfiles(A,B){
 const m=A.length+B.length, O=ord(8).map(()=>ord(8).map(()=>Array(m+1).fill(0)));
 for(let i=0;i<8;i++)for(let j=0;j<8;j++)for(let mask=0;mask<2**(m-2);mask++){
  let a=[],b=[],z=0,c=i>>2,defects=0;
  [A,B].forEach((C,t)=>{a[C[0]]=i>>(1-t)&1;b[C.at(-1)]=j>>(1-t)&1;for(let p=1;p<C.length;p++)a[C[p]]=b[C[p-1]]=mask>>z++&1;});
  for(let k=0;k<m;k++){
   let d=c+a[k]+2*b[k]-1;if(d<0||d>1){c=-1;break;}
   defects+=d-b[k];c=d;
  }
  if(c===(j>>2))O[i][j][defects]++;
 }
 return O;
}
const WH=t=>weightMat(t.A,t.B), nz=p=>p.map((v,k)=>v?[k,v]:null).filter(Boolean);
const coeff=t=>[0,7].map(i=>[0,7].map(j=>nz(WH(t)[i][j])));
for(const t of [P0,P1,Q,Z])check(eq(WH(t),independentProfiles(t.A,t.B)));
check(eq(coeff(P0),[[[[0,2]],[]],[[],[[0,1]]]]));
check(eq(coeff(P1),[[[[2,1],[3,1]],[]],[[[0,1]],[[1,1]]]]));
check(eq(coeff(Q),[[[[1,1]],[]],[[[1,1]],[]]]));
const zz=WH(Z);
check(eq([0,7].map(i=>nz(zz[i][1].map((x,k)=>x+zz[i][2][k]+zz[i][4][k]))),[[[0,1]],[]]));
for(let k=0;k<=64;k++)for(let t of [0,1]){
 const ts=t===0?[...Array(k).fill(P0),Q,Q,Z]:[...Array(k).fill(P1),Z],q=stitch(ts);
 legal(q,ts,q.length<160);
 const exact=t===0?2n**BigInt(k)+1n:2n**BigInt(k+1)-1n;
 check(frontier(q)[0]===exact);
}
~~~

</details>

## Count a prescribed discrepancy pattern on a binary affine slice

Let \(n=m+1=N/2\), let \(A\) be the odd-by-even adjacency
matrix in the ordered-coverage formulation and prescribe a binary
profile \(h_0,\ldots,h_n\) with \(h_0=h_n=0\). Put
\(t_i=1+h_i-h_{i-1}\), using ordinary integers here. There is a
binary affine space \(V_h\), computable by elimination, such that
the witnesses of profile \(h\) are exactly its vectors of Hamming
weight \(n/3\). If \(3\nmid n\), the count is zero.

Construct \(V_h\) over \(\mathbb F_2\):
1. Impose \(As=t\bmod2\).
2. Impose \(s_i=0\) for \(h_i=1\) (label \(s_i\) is at even
   column \(2i\)).
3. At a rise (\(t_i=2\)), pin the two neighbors other than \(s_i\)
   to one. At a fall (\(t_i=0\)), pin all three neighbors to zero.

Every witness satisfies these equations. Conversely, at a rise
or fall the actual neighbor sum is exactly \(t_i\); at a flat
step it is either one or three. Consequently
\[
 3|s|=\sum_i (As)_i^{\rm int}
     = n+2\#\{i:t_i=1,\ (As)_i^{\rm int}=3\},
\]
where the superscript means use the ordinary integer neighbor sum.
Thus weight \(n/3\) excludes precisely the extra rows and gives the
prescribed profile by the ordered-coverage bijection. This avoids
guessing which flat clauses violate exact-one: for a consistent
slice of nullity \(\nu_h\), enumerate its \(2^{\nu_h}\) points and
test just their weights (polynomial extra work and space).
The weight condition cannot in general be discarded.

**Run endpoint filter.** Write \(e_i\) for the \(i\)-th clause
coordinate vector, \(\pi:\mathbb F_2^n\to
\mathbb F_2^n/\operatorname{im}A\), \(\sigma_i=\pi(e_i)\), and
\(\tau=\pi(\mathbf1)\). A run \(h_l=\cdots=h_{f-1}=1\)
contributes \(e_l+e_f\) to \(t\bmod2\) relative to \(\mathbf1\).
Therefore any \(k\)-run witness must have
\[
 \bigoplus_{j=1}^k(\sigma_{l_j}\oplus\sigma_{f_j})=\tau.
\]
The signatures use one elimination on \(A\), independently of
the pins. In the one-run case a scan in increasing fall index
can list the eligible earlier rises by looking up
\(\sigma_f\oplus\tau\) in a table of signatures. This costs
polynomial preprocessing and polynomial work per candidate;
it is an exact filter for the *unpinned parity equations*, not
an exact feasibility or counting test. There is also a local
filter: \(l_{j+1}\ge f_j+2\). The fall pins \(s_{f_j}=0\) when
a next rise is possible, whereas a rise at \(f_j+1\) would pin
that same numerical predecessor to one.

Summing the fixed-profile counts does not overcount, since an
assignment determines its unique profile. For a prescribed run
count \(k\), at most \(\binom n{2k}\) endpoint sets are considered,
with polynomial overhead plus the affine enumeration only for
consistent remaining slices. This is a joint run/nullity bound;
few runs alone do not control the cost of the weight layer. In
particular, the zero-run slice already contains the ordinary
exact-one face.

**Checks.** On 88 legal layouts with at most eight common pairs,
the fixed-profile counts matched enumeration of all even labels
for all 8,056 binary profiles, including impossible ones.
Their sum also matched the independent numerical frontier count
on each layout. Among the 64 smaller layouts there were 56
profiles with a nonempty affine slice containing assignments of
larger weight. The checks test the affine-slice identity; the
endpoint filters follow from the preceding derivations.

<details>
<summary>Verification addendum (append to the original tile JavaScript and graphForm)</summary>

~~~js

function fixedDiscrepancy(p,h){
 const n=p.length, one=i=>1n<<BigInt(i), rhs=one(n), rows=[];
 if(n%3)return [0n,0,0n];
 for(let i=1;i<=n;i++){
  const t=1+h[i]-h[i-1];
  rows.push(p[i-1].reduce((r,j)=>r^one(j),t%2?rhs:0n));
  if(h[i])rows.push(one(i));
  if(t===2)for(const j of p[i-1])if(j!==i)rows.push(one(j)|rhs);
  if(t===0)for(const j of p[i-1])rows.push(one(j));
 }
 const piv=[],free=[]; let k=0;
 for(let j=0;j<n;j++){
  const v=rows.findIndex((r,i)=>i>=k&&(r&one(j)));
  if(v<0){free.push(j);continue;}
  [rows[v],rows[k]]=[rows[k],rows[v]];
  for(let i=0;i<rows.length;i++)if(i!==k&&(rows[i]&one(j)))rows[i]^=rows[k];
  piv.push(j);k++;
 }
 if(rows.includes(rhs))return [0n,free.length,0n];
 let count=0n;
 const parity=x=>{let b=0;while(x){b^=1;x&=x-1n;}return b;};
 function visit(j,x,w){
  if(w>n/3)return;
  if(j<free.length){visit(j+1,x,w);visit(j+1,x|one(free[j]),w+1);return;}
  for(let i=0;i<k;i++)w+=parity(rows[i]&(x|rhs));
  if(w===n/3)count++;
 }
 visit(0,0n,0);
 return [count,free.length,1n<<BigInt(free.length)];
}
function allDiscrepancies(p){
 const n=p.length, h=Array(n+1).fill(0), c=new Map();
 for(let mask=0;mask<2**n;mask++){
  let ok=true;for(let i=1;i<=n;i++){
   h[i]=h[i-1]+p[i-1].reduce((s,j)=>s+(mask>>j&1),0)-1;
   if(h[i]<0||h[i]>1||h[i]&&(i===n||(mask>>i&1))){ok=false;break;}
  }
  if(ok){const key=h.join('');c.set(key,(c.get(key)||0n)+1n);}
 }
 return c;
}
let layouts=0,patterns=0,rejected=0,surplus=0,peak=0;
for(let m=2;m<=5;m++)for(let v of perms(ord(m)))for(let cut=1;cut<m;cut++){
 const A=v.slice(0,cut),B=v.slice(cut);if(A[0]>B[0]||!good(A,B))continue;
 const q=edges(A,B),p=graphForm(q),c=allDiscrepancies(p),n=p.length;
 let total=0n;
 for(let mask=0;mask<2**(n-1);mask++){
  const h=[0,...ord(n-1).map(j=>mask>>j&1),0], [x,nu,aff]=fixedDiscrepancy(p,h);
  check(x===(c.get(h.join(''))||0n));
  total+=x; patterns++; rejected+=Number(!aff); surplus+=Number(aff>x); peak=Math.max(peak,nu);
  if(x)for(let i=1;i<n;i++)check(!(h[i-1]&&!h[i]&&h[i+1]));
 }
 check(total===frontier(q)[0]);layouts++;
}

let large=0,largePatterns=0,largePeak=0,seed=663851;
for(let trial=0;trial<120;trial++){
 const m=8,v=ord(m);for(let j=m-1;j>0;j--){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  let k=(seed>>>8)%(j+1);[v[j],v[k]]=[v[k],v[j]];
 }
 let cut=1+trial%(m-1),A=v.slice(0,cut),B=v.slice(cut);
 if(!good(A,B))continue;
 const q=edges(A,B),p=graphForm(q),c=allDiscrepancies(p),n=p.length;
 let total=0n;
 for(let mask=0;mask<2**(n-1);mask++){
  const h=[0,...ord(n-1).map(j=>mask>>j&1),0], [x,nu]=fixedDiscrepancy(p,h);
  check(x===(c.get(h.join(''))||0n));
  total+=x;largePatterns++;largePeak=Math.max(largePeak,nu);
 }
 check(total===frontier(q)[0]); large++;
}
check(layouts===64&&patterns===1912&&rejected===1788&&surplus===56);

check(large===24&&largePatterns===6144);
~~~

</details>

## Factor the weight test into independent affine coordinates

In a consistent fixed-profile slice \(V_h\), use elimination to
parametrize its points by independent bits \(u\in\mathbb F_2^\nu\).
Write even label \(s_j=b_j\oplus L_j(u)\) with \(b_j\) constant and
\(L_j\) linear. As an integer,
\[
 |s|=\sum_j b_j+\sum_{L\ne0}w_L L(u),\qquad
 w_L=\#\{j:L_j=L,\ b_j=0\}-\#\{j:L_j=L,\ b_j=1\}.
\]
In particular, complementary coordinates cancel in the varying
part of the **weight**, although neither may be constant on the
slice. Discard forms with \(w_L=0\), and take a basis of the span
of those remaining, of rank \(r\). The basis values range over
all bit vectors with exactly \(2^{\nu-r}\) preimages each.

For any such basis, join two basis coordinates when some
remaining form uses both in its expansion. Each form stays in
one connected component of this auxiliary graph. In component
\(C\), enumerate its \(2^{|C|}\) values and compute the minimum
\(m_C\) of its signed contribution and the number \(a_C\) of
attainers. The minimum weight on the slice is then
\(\sum_j b_j+\sum_C m_C\). The previous identity guarantees
that this number is at least \(n/3\), since even the relaxed
points can add only positive surplus. If it is larger, the
slice contains no witnesses. If equal, all components must be
at their minima, and the witness count is
\[
 2^{\nu-r}\prod_C a_C .
\]
In particular **no convolution across components is needed**.
Empty support is the constant-weight case, with an empty product
of one. Time is polynomial overhead times
\(1+\sum_C 2^{|C|}\) and space is polynomial; the basis may be
picked by ordinary elimination. A small number of runs does not
by itself certify a small largest component.

**Checks and scope.** The factorized count matched direct affine
enumeration on 81,664 profiles sampled by generating legal layouts
with five, eight or eleven common pairs and taking all their
profiles (247 nonzero counts, counted with repetition). Only three
consistent profiles had smaller rank after cancellation and only
two had more than one component in the chosen basis. In a positive
instance with \(A=(6,0,2)\), \(B=(10,3,9,1,5,7,4,8)\) and only
\(h_{10}=1\), one free bit disappears from the weight entirely:
both points attain the target. No planarity is claimed for this
example. For the planar \(D_0^k Z\) family at \(k=0,\ldots,8\),
the all-zero profile gives nullity \(k+1\), and the chosen basis
still has one component of that full size; the count is \(2^k\).
This last observation is a finite check, not an asymptotic
claim. The method is an exact optional shortcut, not an
empirical improvement on most tested profiles.

<details>
<summary>Verification addendum (append with the earlier helpers, in a fresh test scope)</summary>

~~~js
function affineProfile(p,h){
 const n=p.length, one=i=>1n<<BigInt(i), rhs=one(n), rows=[];
 if(n%3)return null;
 for(let i=1;i<=n;i++){
  const t=1+h[i]-h[i-1];
  rows.push(p[i-1].reduce((r,j)=>r^one(j),t%2?rhs:0n));
  if(h[i])rows.push(one(i));
  if(t===2)for(const j of p[i-1])if(j!==i)rows.push(one(j)|rhs);
  if(t===0)for(const j of p[i-1])rows.push(one(j));
 }
 const piv=[],free=[]; let k=0;
 for(let j=0;j<n;j++){
  const v=rows.findIndex((r,i)=>i>=k&&(r&one(j)));
  if(v<0){free.push(j);continue;}
  [rows[v],rows[k]]=[rows[k],rows[v]];
  for(let i=0;i<rows.length;i++)if(i!==k&&(rows[i]&one(j)))rows[i]^=rows[k];
  piv.push(j);k++;
 }
 if(rows.includes(rhs))return null;

 const phi=Array(n);free.forEach((v,j)=>phi[v]=[0,one(j)]);
 piv.forEach((v,i)=>phi[v]=[Number(!!(rows[i]&rhs)),free.reduce((x,u,j)=>x|((rows[i]&one(u))?one(j):0n),0n)]);
 return {nu:free.length,phi};
}

function countWeightBlocks(S,T,scanLimit=20){
 if(!S)return [0n,0,0];
 const {nu,phi}=S, map=new Map(), bm=new Map(), parent=[];
 let constant=0;
 for(const [b,v] of phi){
  if(v)map.set(v,(map.get(v)||0)+1-2*b);
  constant+=b;
 }
 const list=[...map].filter(([,w])=>w!==0), rep=[];
 const find=i=>parent[i]===i?i:(parent[i]=find(parent[i]));
 for(const [v,w] of list){
  let x=v,z=0n;
  while(x){
   const b=x&(-x),e=bm.get(b);
   if(!e){const j=parent.length;parent.push(j);bm.set(b,[x,z^(1n<<BigInt(j))]);z=1n<<BigInt(j);break;}
   x^=e[0];z^=e[1];
  }
  let ids=ord(parent.length).filter(i=>z>>BigInt(i)&1n);
  for(const i of ids)parent[find(i)]=find(ids[0]);
  rep.push([z,w,ids[0]]);
 }
 const groups=new Map();
 for(const [z,w,i] of rep){const k=find(i);if(!groups.has(k))groups.set(k,[]);groups.get(k).push([z,w]);}
 const ranks=new Map();parent.forEach((_,i)=>ranks.set(find(i),(ranks.get(find(i))||0)+1));
 const max=Math.max(0,...ranks.values());if(max>scanLimit)return [null,parent.length,max];
 let minimum=constant,multiplicity=1n;
 for(const [k,g] of groups){
  let ids=ord(parent.length).filter(i=>find(i)===k);
  let best=Infinity,ways=0n;const parity=x=>{let b=0;while(x){b^=1;x&=x-1n;}return b;};
  function scan(i,y){
   if(i<ids.length){scan(i+1,y);scan(i+1,y|(1n<<BigInt(ids[i])));return;}
   const q=g.reduce((s,[z,w])=>s+w*parity(z&y),0);
   if(q<best){best=q;ways=1n;}else if(q===best)ways++;
  }
  scan(0,0n);
  minimum+=best;multiplicity*=ways;
 }
 check(minimum>=T);
 return [(minimum===T?multiplicity:0n)<<BigInt(nu-parent.length),parent.length,max];
}

{

let cases=0,positive=0,shrink=0,split=0,best=null,seed=612303;
function trial(A,B){
 if(!good(A,B))return;
 const q=edges(A,B),p=graphForm(q),n=p.length;
 for(let mask=0;mask<2**(n-1);mask++){
  const h=[0,...ord(n-1).map(j=>mask>>j&1),0], S=affineProfile(p,h),[c,r,d]=countWeightBlocks(S,n/3);
  const old=fixedDiscrepancy(p,h);
  check(c===old[0]);cases++;positive+=+(c>0n);
  if(S&&r<S.nu){shrink++;if(c>0n&&(!best||S.nu-d>best.nu-best.d))best={A,B,h,nu:S.nu,r,d,c:String(c),planar:!!colors(q)};}
  if(d<r)split++;
 }
}
for(let m of [5,8,11])for(let t=0;t<100;t++){
 let p=ord(m);for(let j=m-1;j>0;j--){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  let k=(seed>>>8)%(j+1);[p[j],p[k]]=[p[k],p[j]];
 }
 let cut=1+t%(m-1);trial(p.slice(0,cut),p.slice(cut));
}
check(cases===81664&&positive===247&&shrink===3&&split===2&&best.c==='2');
const J={A:[2,4,6],B:[5,7,0,8,1,3]};
for(let k=0;k<=8;k++){
 const p=graphForm(stitch([...Array(k).fill(J),Z])),n=p.length;
 const S=affineProfile(p,Array(n+1).fill(0));
 const [c,r,d]=countWeightBlocks(S,n/3);
 check(S.nu===k+1&&r===S.nu&&d===r&&c===2n**BigInt(k));
}

}
~~~

</details>

## Count a fixed profile by a weighted syndrome trellis

The connected-component shortcut can leave one large block.
Instead retain the \(M\) distinct nonzero forms with \(w_L\ne0\)
in their first-occurrence order. Let their joint value vector be
\(y\), whose possible values form the binary linear code
\(C\subseteq\mathbb F_2^M\) of dimension \(r\); each value has
\(2^{\nu-r}\) preimages in the affine slice. Let \(H\) be any
full-row-rank parity-check matrix of \(C\). In the preferred
vector \(p\), a coordinate is one exactly when its coefficient
is negative. For \(e=y\oplus p\), the label weight is
\[
  W_0+\sum_{j=1}^M |w_j| e_j,\qquad
  W_0=\sum_j b_j+\sum_{j:w_j<0}w_j,\qquad He=Hp .
\]
Thus we need a minimum-cost syndrome and its multiplicity.
If the minimum is greater than \(n/3-W_0\), there are no
witnesses. It cannot be smaller by the fixed-profile identity.
If equal, multiply the number of minimum-cost error vectors
by \(2^{\nu-r}\). This is an application of the classical
[syndrome trellis for linear codes](https://ocw.mit.edu/courses/6-451-principles-of-digital-communication-ii-spring-2005/resources/chap10/),
not a new trellis construction.

**Dynamic program.** At a cut retain the prefix syndromes that
can be completed to \(Hp\) by the suffix columns. Each prefix
syndrome stores only its lowest cost and the count attaining it.
For either value of the next bit add its cost and XOR its
column if selected; discard states that fail the suffix span
test, take the lower cost on collision, and add counts on ties.
Higher-cost prefixes with the same syndrome cannot lead to a
minimum. One may also prune above \(n/3-W_0\).
Let \(U\) and \(V\) be the syndrome-column spans on the two
sides of a cut. The admissible syndromes lie in
\(U\cap(Hp+V)\), a coset of \(U\cap V\).
If \(w\) is the maximum intersection dimension in the fixed
order, time and space are \(O^*(2^w)\), with all rank tests
performed by binary elimination. The bound also covers the
empty code and singleton slices.

**A bound from the original constraints.** Order the full
label coordinates numerically before grouping equal forms.
For a cut in the retained forms, take the cut just after the
original first occurrence of its last prefix form. Each
retained span is a subspace of its full-side span. Let \(B\)
be the coefficient matrix of the full affine slice, including
pins. For the full label cut \((L,R)\), the dimension of
the intersection of the two linear-form spans is
\[
 \operatorname{rank} B_L+\operatorname{rank} B_R
       -\operatorname{rank} B.
\]
Indeed, the projection to \(L\) of the homogeneous kernel of
\(B\) has dimension \(\nu-(|R|-\operatorname{rank}B_R)\);
use also the symmetric formula and subtract \(\nu\).
The displayed rank difference is the dimension of the
intersection of the two column spans of \(B\), so is bounded
by the number of rows of \(B\) touching both sides. Pins
never count as such rows. The intersection dimension for
the retained forms equals that for their parity-check
syndrome columns: for example
\(\operatorname{rank}H_L=|L|-r+\dim\operatorname{proj}_R C\);
add the symmetric formula and subtract \(M-r\).
Consequently the weighted syndrome trellis width is no
larger than the maximum number of mixed neighborhood rows
in the original numerical label order. Cancellation and
retention of a single representative do not invalidate
this bound.

For \(D_0^k Z\) with \(h=0\), the numerical blocks have bounded
size and the graph has only a constant number of links between
adjacent blocks (the two selector chains and the numerical
path). At a cut, mixed rows are among the bounded number of
rows of the cut block and the rows incident to its boundary
links, or just boundary rows at a block boundary. Hence this
trellis is polynomial on this family, even though its affine
slice has dimension at least \(k\) by the already verified
\(2^k\) witnesses. This recovers the family’s tractability by
a different representation. It gives no general width bound
for arbitrary planar layouts, nor a polynomial count over all
profiles.

**Checks.** Counts in the forward and reverse form orders
matched direct affine enumeration over 8,056 profiles, as
well as the full numerical frontier after summing profiles.
Both orders respected the mixed-row bound. On \(D_0^kZ\) for
\(0\le k\le64\), the numerical form order has computed width
\(\min(k,2)\); at most two prefix states survive cost pruning
and the ordinary frontier gives the same count \(2^k\).
The exact small width values here are checked on that range,
not asserted for all \(k\).

<details>
<summary>Verification addendum (run with the earlier helpers in a fresh test scope)</summary>

~~~js

function weightSignature(S,T){
 const G=new Map(), B=new Map(),syndrome=[],cost=[];let lower=0n, rhs=0n;
 for(const [b,z] of S.phi){if(z)G.set(z,(G.get(z)||0)+1-2*b);lower+=BigInt(b);}
 let rank=0,k=0;
 for(const [form,w] of G){
  if(!w)continue;
  const e=1n<<BigInt(k++); let a=form,z=e;
  while(a){
   const b=a&-a,v=B.get(b);
   if(!v){B.set(b,[a,z]);rank++;break;}
   a^=v[0];z^=v[1];
  }
  if(!a)syndrome.push(z);
  if(w<0){rhs|=e;lower+=BigInt(w);}
  cost.push(Math.abs(w));
 }
 // Transpose the independent relations into one packed syndrome per form.
 const sig=cost.map((_,j)=>syndrome.reduce((acc,row,k)=>acc|((row>>BigInt(j)&1n)<<BigInt(k)),0n));
 const target=sig.reduce((z,x,j)=>((rhs>>BigInt(j))&1n)?z^x:z,0n);
 return {target,sig,cost,E:T-Number(lower),rank,nullity:S.nu};
}

function trellisProfile(S,T,order){
 if(!S)return [0n,0,0,0];
 let {target,sig,cost,E,rank,nullity}=weightSignature(S,T), n=sig.length;
 if(E<0)return [0n,0,0,rank];
 if(order){const p=order(n);sig=p.map(j=>sig[j]);cost=p.map(j=>cost[j]);}
 function insert(map,x){while(x){const b=x&-x;if(!map.has(b)){map.set(b,x);return;}x^=map.get(b);}}
 function contains(map,x){while(x){const b=x&-x;if(!map.has(b))return false;x^=map.get(b);}return true;}
 const suf=ord(n+1).map(()=>new Map());let pre=new Map();
 for(let i=n-1;i>=0;i--){suf[i]=new Map(suf[i+1]);insert(suf[i],sig[i]);}
 const d=suf[0].size;check(d===n-rank&&contains(suf[0],target));
 let width=0;
 for(let i=0;i<n;i++){insert(pre,sig[i]);width=Math.max(width,pre.size+suf[i+1].size-d);}
 let tab=new Map([[0n,[0,1n]]]),peak=1;
 for(let i=0;i<n;i++){
  const out=new Map();
  for(const [a,[w,count]] of tab)for(let bit=0;bit<=1;bit++){
   const x=bit?a^sig[i]:a, c=w+bit*cost[i];
   if(c>E||!contains(suf[i+1],x^target))continue;
   const old=out.get(x);
   if(!old||c<old[0])out.set(x,[c,count]);else if(c===old[0])old[1]+=count;
  }
  tab=out;peak=Math.max(peak,tab.size);
  if(!tab.size)return [0n,width,peak,rank];
 }
 const last=tab.get(target);
 check(!last||last[0]===E);
 return [last?last[1]<<BigInt(nullity-rank):0n,width,peak,rank];
}

{

function splitWidth(p){
 return Math.max(...ord(p.length).map((_,k)=>p.filter(row=>row.some(v=>v<k)&&row.some(v=>v>=k)).length));
}
let trials=0,positive=0,largest=0,biggest=0;
function trellisTrial(A,B){
 if(!good(A,B))return;
 const q=edges(A,B),p=graphForm(q),n=p.length,mixed=splitWidth(p);
 let sum=0n;
 for(let mask=0;mask<2**(n-1);mask++){
  const h=[0,...ord(n-1).map(j=>mask>>j&1),0], S=affineProfile(p,h);
  const a=trellisProfile(S,n/3),b=trellisProfile(S,n/3,n=>ord(n).reverse());
  check(a[0]===fixedDiscrepancy(p,h)[0]&&b[0]===a[0]);
  check(a[1]<=mixed&&b[1]<=mixed&&BigInt(a[2])<=1n<<BigInt(a[1]));
  trials++;positive+=+(a[0]>0n);sum+=a[0];largest=Math.max(largest,a[1]);biggest=Math.max(biggest,a[2]);
 }
 check(sum===frontier(q)[0]);
}
for(let m=2;m<=5;m++)for(let v of perms(ord(m)))for(let cut=1;cut<m;cut++)
 if(v[0]<v[cut])trellisTrial(v.slice(0,cut),v.slice(cut));
let seed=663851;
for(let trial=0;trial<120;trial++){
 const m=8,v=ord(m);for(let j=m-1;j>0;j--){
  seed=(Math.imul(seed,1664525)+1013904223)>>>0;
  let k=(seed>>>8)%(j+1);[v[j],v[k]]=[v[k],v[j]];
 }
 let cut=1+trial%(m-1);trellisTrial(v.slice(0,cut),v.slice(cut));
}
const J={A:[2,4,6],B:[5,7,0,8,1,3]};
for(let k=0;k<=64;k++){
 const q=stitch([...Array(k).fill(J),Z]),p=graphForm(q),n=p.length;
 const S=affineProfile(p,Array(n+1).fill(0));
 const [c,w,peak,r]=trellisProfile(S,n/3);
 check(S.nu===k+1&&r===S.nu&&w===Math.min(k,2)&&peak<=2&&c===2n**BigInt(k));
 check(frontier(q)[0]===c);
}

check(trials===8056&&positive===175);

}
~~~

</details>

## Parity plus a selector-only binary formula

The ordered-coverage formulation can dispense with the
Hamming-weight test if we retain a sparse set of binary guards.
Use \(s_0,\ldots,s_{n-1}\) for the even labels and
\(h_0=h_n=0\) for the endpoint discrepancies. At an interior
clause \(i=1,\ldots,n-1\), let \(a_i\) be the remaining neighbor
label beside \(s_{i-1},s_i\), namely its selector predecessor.
At the top clause let \(u,v\) be the labels at the two selector
ends beside its numerical neighbor \(s_{n-1}\). Impose
\[
 As+\Delta h=\mathbf1\pmod2,\qquad
 s_i\ \Longrightarrow\ \neg a_i,\qquad
 h_i\ \Longrightarrow\ a_i,\qquad
 \neg(u\land v),
\]
where \((\Delta h)_i=h_i\oplus h_{i-1}\); the two interior
implications are imposed at each interior pair, and the final
guard only once. There is a bijection with genuine witnesses.
Thus the nonlinear clauses use no numerical adjacency.

**Local proof.** The two guards say that \(a_i=0\) forces
\(h_i=0\), whereas \(a_i=1\) forces \(s_i=0\).
In both cases \(d_i=s_i+h_i\) and \(c_i=s_{i-1}+h_{i-1}\)
are binary, including \(c_1=s_0\).
The parity row therefore reads \(d_i=1\oplus a_i\oplus c_i\).
If \(a_i=0\), \(s_i=d_i\); if \(a_i=1\), \(h_i=d_i\).
This gives exactly the four earlier valid local rows.
At the top \(s_{n-1}+h_{n-1}+u+v\) is odd by parity and
at most two by the final guard, hence is one. Conversely the
four rows and top singleton imply all guards and parity.
The \(h_i\) are also uniquely determined by the \(s_i\) by
starting from the bottom and taking prefix parities.

When \(3\mid n\), the final guard is redundant. Indeed, the
interior exact rows sum to \(n-1+h_{n-1}\) in the original
neighbor totals. If the top guard fails, the top singleton's
odd sum \(s_{n-1}+h_{n-1}+u+v\) must be three, and the sum of
all original neighbor totals is \(n+2\). The latter must be
divisible by three, because every selected even label is
seen by three odd clauses. This contradicts \(3\mid n\).
Instances with \(3\nmid n\) already give no genuine witnesses
by the same degree count with a valid top.

**Exact description of the opposite relaxation.** Drop parity
but keep the final guard. The selector paths meet at the bottom
and their ends are linked by the final guard. The \(s\) labels
form an independent set on this cycle. Each \(h_i\) is a leaf
conditioned only on \(a_i=1\), and otherwise must be zero.
If \(y\) marks selected \(s\) and \(z\) marks positive \(h\),
the two selector paths use the same one-step matrix
\[
 T(y,z)=\begin{pmatrix}1&y\\1+z&0\end{pmatrix}.
\]
For path lengths \(L,R\) (their numbers of visited common
pairs), the relaxation polynomial is
\[
 \sum_{x\in\{0,1\}} y^x
  \sum_{\substack{u,v\in\{0,1\}\\ uv=0}}
          (T^L)_{xu}(T^R)_{xv}.
\]
It depends on the lengths but not on the numerical
interleaving. This includes a length-zero selector path
via the identity matrix. Extracting the coefficient of
\(y^{n/3}\) imposes even the true cardinality without
recovering the witnesses in general.

For example, the earlier impossible planar family \(H^k Z\)
has \(n=9(k+1)\), \(L=2k+4\), \(R=7k+4\). Set the root
and both ends to zero. On each path take all odd-indexed
nonterminal positions as available, a total of
\(t=\lfloor L/2\rfloor+\lfloor R/2\rfloor\) independent
positions. Choose any \(n/3\) of those. Their respective
successor discrepancies may independently be zero or one.
Thus even at cardinality \(n/3\) the selector-only
relaxation has at least \(\binom{t}{n/3}2^{n/3}\)
assignments, while the actual count is zero. This does
not imply hardness of the general conjunction beyond the
already established class: it pinpoints what the numerical
parity coupling adds to an otherwise small formula.

**Checks.** Counts match the independent numerical frontier
on 558 layouts, including 29 with two-page certificates.
The guard-dropping ablation finds a planar six-label instance
\(A=(1,3)\), \(B=(2,4,0)\) where removing \(h_i\Rightarrow a_i\)
changes the count from four to nine even with the true weight
constraint. The clausal transfer was checked by direct counts
with markers \(z=0,1,3\) on smaller layouts, and the zero actual
counts for \(H^kZ\) were checked for \(1\le k\le64\).

<details>
<summary>Verification addendum (append to the tile and graph helpers in a fresh test scope)</summary>

~~~js
{

function relaxedClausal(A,B,z){
 const T=[[1n,1n],[1n+z,0n]], id=[[1n,0n],[0n,1n]];
 function power(k){let M=id;while(k--)M=M.map(row=>ord(2).map(j=>row[0]*T[0][j]+row[1]*T[1][j]));return M;}
 const L=power(A.length),R=power(B.length);
 return ord(2).reduce((out,x)=>out+L[x][0]*(R[x][0]+R[x][1])+L[x][1]*R[x][0],0n);
}
function directClauses(A,B,z){
 const n=A.length+B.length+1, q=edges(A,B),p=graphForm(q);
 const a=ord(n-1).map(j=>p[j].find(k=>k!==j&&k!==j+1));
 const tail=p.at(-1).filter(k=>k!==n-1);
 let total=0n;
 for(let mask=0;mask<2**n;mask++){
  if(tail.every(j=>mask>>j&1))continue;
  let ok=true;let p=0;
  for(let i=1;i<n;i++)if(mask>>a[i-1]&1){
   if(mask>>i&1){ok=false;break;}p++;
  }
  if(ok)total+=(1n+z)**BigInt(p);
 }
 return total;
}

function countGuards(q,mode=-1,restrictSize=false){
 const p=graphForm(q),n=p.length;
 const a=ord(n-1).map(j=>p[j].find(k=>k!==j&&k!==j+1));
 const tail=p.at(-1).filter(k=>k!==n-1);
 check(a.every(j=>j!==undefined)&&tail.length===2);
 let total=0n, first=null;
 for(let mask=0;mask<2**n;mask++){
  const s=ord(n).map(j=>mask>>j&1);
  if(restrictSize&&3*s.reduce((z,x)=>z+x,0)!==n)continue;
  const h=[0];let ok=true;
  for(let i=1;i<n;i++){
   const u=s[i-1],v=s[i],b=s[a[i-1]];
   h[i]=1^h[i-1]^u^v^b;
   if((mode!==1&&b&&v)||(mode!==2&&h[i]&&!b)){ok=false;break;}
  }
  if(!ok||((1^h[n-1]^s[n-1]^s[tail[0]]^s[tail[1]])!==0)||(mode!==3&&s[tail[0]]&&s[tail[1]]))continue;
  total++;
  if(!first){const actual=p.map(row=>row.reduce((z,j)=>z+s[j],0));let sum=0;const actualH=actual.map(r=>sum+=r-1);if(actualH.some((z,i)=>z<0||z>1||z&&(i+1===n||s[i+1]))||sum!==0)first={s,actual,actualH};}
 }
 return {total,first};
}
let layouts=0,planar=0,ablate=ord(4).map(()=>null),sameWeight=ord(4).map(()=>null);
function guardTrial(A,B){
 if(!good(A,B))return;
 const q=edges(A,B),p=graphForm(q),n=p.length,c=countGuards(q),expected=frontier(q)[0];
 check(c.total===expected&&!c.first);layouts++;
 if(n<=10)for(const z of [0n,1n,3n])check(relaxedClausal(A,B,z)===directClauses(A,B,z));
 if(n%3===0)check(countGuards(q,3).total===expected);
 const pl=colors(q);if(!pl)return;planar++;
 for(let i=0;i<4;i++){
  const a=countGuards(q,i),b=countGuards(q,i,true);
  check(a.total>=expected&&b.total>=expected);
  if(a.total>expected&&!ablate[i])ablate[i]={A,B,total:String(a.total),exact:String(expected),s:a.first.s,actualH:a.first.actualH};
  if(b.total>expected&&!sameWeight[i])sameWeight[i]={A,B,total:String(b.total),exact:String(expected),s:b.first.s,actualH:b.first.actualH};
 }
}
for(let m=2;m<=6;m++)for(let v of perms(ord(m)))for(let cut=1;cut<m;cut++)
 if(v[0]<v[cut])guardTrial(v.slice(0,cut),v.slice(cut));
let rng=648277;
for(let m of [8,11,14])for(let t=0;t<45;t++){
 const v=ord(m);
 for(let j=m-1;j>0;j--){
  rng=(Math.imul(rng,1664525)+1013904223)>>>0;
  let k=(rng>>>8)%(j+1);[v[j],v[k]]=[v[k],v[j]];
 }
 let cut=1+t%(m-1);guardTrial(v.slice(0,cut),v.slice(cut));
}

const H={A:[1,3],B:[4,7,6,5,0,8,2]};
function choose(n,k){let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n+1-i)/BigInt(i);return r;}
for(let k=1;k<=64;k++){
 const blocks=[...Array(k).fill(H),Z],q=stitch(blocks);
 const l=2*k+4,r=7*k+4,t=Math.floor(l/2)+Math.floor(r/2),n=q.length/2;
 check(q.length===18*k+18&&frontier(q)[0]===0n);
 check(relaxedClausal(ord(l),ord(r),1n)>=choose(t,n/3)*(2n**BigInt(n/3)));
}
check(layouts===558&&planar===29&&sameWeight[2].total==='9'&&sameWeight[2].exact==='4');

}
~~~

</details>

## The parity obstruction also holds in characteristic two

The earlier proof used a multiplicative parity operator that
degenerates to the identity in characteristic two. Its
conclusion for an isolated pair, and for tree groupings of
pairs, nevertheless holds over **every** field of characteristic
two. This is a restriction on local changes of basis, not a
hardness result for the parity of the number of witnesses.

Use \(D=\operatorname{diag}(0,1)\). On the tensor product of
binary legs the sum of the copies of \(D\) acting one leg at a
time is diagonal with eigenvalue equal to the weight modulo two.
If a change of basis made the support single-parity, then in
the original basis the tensor would be an eigenvector of
\(\sum_i D_i^{(i)}\), where \(D_i=S_i^{-1} D S_i\) is a
rank-one idempotent and has trace one. Superscript \((i)\)
means acting on leg \(i\) alone.

In the normalized support
\(\{1110,1001,0101,0011\}\) no two supported tuples differ on
exactly one leg. Thus at a supported tuple \(x\) only diagonal
entries of the \(D_i\) contribute to the coefficient of
\(\sum_i D_i^{(i)}T\). Writing \(c=\sum_i(D_i)_{00}\) and
\(\tau_i=\operatorname{tr}D_i\), the common eigenvalue must be
\[
  \lambda=c+\sum_{i:x_i=1}\tau_i
\]
for each of the four tuples. This calculation works for
**arbitrary** local endomorphisms, regardless of idempotence.
Comparing \(1001,0101,0011\) gives
\(\tau_1=\tau_2=\tau_3=t\). Comparing any of these with \(1110\)
gives \(t+\tau_4=3t=t\), hence \(\tau_4=0\).
The fourth leg is the selector output. Taking all traces one
is impossible, proving the isolated-pair assertion over any
extension field as well.

**Tree groupings.** Cut an internal wire. As in the
characteristic-not-two argument, the two side maps \(Q_A,Q_B\)
from the cut leg into their open legs are injective, since every
pair has one-leg rank two and the internal graph is a tree.
Use any invertible wire pairing, represented by a full rank
two-leg tensor at the cut. For a hypothetical fixed-parity
grouping, let \(E_A,E_B\) be the sums of the corresponding
conjugated grading operators on the open legs of its sides.
The equation \((E_A^{(A)}+E_B^{(B)})T=\lambda T\)
implies that \(E_A\) preserves \(\operatorname{im}Q_A\):
project onto the quotient by that image on side \(A\);
the right-hand side and the term acting on \(B\) vanish,
and full rank on the \(B\) side forces
\(E_A Q_A\) to have image within \(\operatorname{im}Q_A\).
Likewise on side \(B\). Thus the action on each branch
descends to an endomorphism of its cut leg. Transport it
across the nondegenerate pairing (transpose in a dual basis)
to get the effective action on the adjoining vertex.

At any vertex, express the full tensor by embedding the
vertex tensor through its branch maps and the identities on
its free legs. Acting by the additive grading and cancelling
the injective embedding yields the same eigenvalue equation
on that vertex, with effective endomorphisms on the internal
legs and the original grade operators on its free legs.
By the local trace identity, its selector-output endomorphism
has trace zero. In a tree of \(m\) vertices there are \(m\)
selector outputs and only \(m-1\) internal wires, each using
at most one such output. A free selector output therefore
exists, where the conjectured grade operator has trace one,
a contradiction. This does not cover groupings that contain
an internal cycle or attach singleton boundary constraints.

**Checks.** All \(6^4=1,296\) independent invertible binary
basis changes over \(\mathbb F_2\) leave both parities in the
isolated support. An independent binary linear feasibility
check allows arbitrary local endomorphisms with prescribed
trace one at the boundary, and rejects both parities on 126
tree contractions with two to five vertices, including
complemented internal wire pairings. The proof, not this
finite check, covers all characteristic-two fields.

<details>
<summary>Characteristic-two checks (standalone JavaScript)</summary>

~~~js

const support=[14,9,5,3], bits=(n,i)=>n>>(3-i)&1;
function addGradeConsistent(supp,k,lambda){
 let basis=new Map();
 function add(row,r){
  while(row){const b=row&-row;if(!basis.has(b)){basis.set(b,[row,r]);return true;}const [a,c]=basis.get(b);row^=a;r^=c;}
  return r===0;
 }
 const eq=new Map(),one=i=>1n<<BigInt(i);
 for(const x of supp)for(let i=0;i<k;i++)for(let y=0;y<=1;y++){
  const w=k-i-1,b=x>>w&1,z=x^((b^y)<<w);
  eq.set(z,(eq.get(z)||0n)^one(4*i+2*y+b));
 }
 const S=new Set(supp);
 for(const [z,r] of eq)if(!add(r,lambda*Number(S.has(z))))return false;
 for(let i=0;i<k;i++)if(!add(one(4*i)|one(4*i+3),1))return false;
 return true;
}
function treeTensor(m,edges){
 const free=Array.from({length:4*m},(_,i)=>i).filter(i=>!edges.some(([a,b])=>i===a||i===b));
 const acc=new Set(), tuple=Array(4*m);
 function recur(i){
  if(i===m){
   if(edges.some(([a,b,w])=>(tuple[a]^tuple[b])!==w))return;
   const o=free.reduce((n,j)=>2*n+tuple[j],0);
   if(acc.has(o))acc.delete(o);else acc.add(o);
   return;
  }
  for(const x of support){for(let j=0;j<4;j++)tuple[4*i+j]=bits(x,j);recur(i+1);}
 }
 recur(0);return {k:free.length,s:[...acc]};
}
function parityTreeCheck(m,e){
 const {s,k}=treeTensor(m,e);
 if(!s.length||addGradeConsistent(s,k,0)||addGradeConsistent(s,k,1))throw Error('tree grading check');
}
const GL=[];
for(let n=0;n<16;n++){const q=[3,2,1,0].map(i=>n>>i&1);if((q[0]&q[3])^(q[1]&q[2]))GL.push(q);}
let cases=0;
for(const a of GL)for(const b of GL)for(const c of GL)for(const d of GL){
 const out=Array.from({length:16},(_,i)=>i).filter(x=>support.reduce((v,s)=>v^([a,b,c,d].every((M,j)=>M[2*bits(x,j)+bits(s,j)])?1:0),0));
 if(new Set(out.map(x=>[0,1,2,3].reduce((z,j)=>z^bits(x,j),0))).size!==2)throw Error('local basis check');
 cases++;
}
let trees=0;
for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==3||j!==3)for(let b=0;b<=1;b++){parityTreeCheck(2,[[i,4+j,b]]);trees++;}
for(let k=3;k<=5;k++)for(let t=0;t<32;t++){
 const e=[],used=new Set();
 for(let i=1;i<k;i++){
  const u=(t+i)%i;
  const a=[0,1,2,3].map(x=>(x+t)%4).find(x=>!used.has(4*u+x));
  const b=(t+i)%(a===3?3:4);
  e.push([4*u+a,4*i+b,(t>>i)&1]);used.add(4*u+a);used.add(4*i+b);
 }
 parityTreeCheck(k,e);trees++;
}
if(cases!==1296||trees!==126)throw Error('counts');

~~~

</details>

## Parity on ordinary-port rings in characteristic two

A cyclic grouping can behave differently from a tree. Take
\(n\ge3\) normalized pair tensors on a ring. At each pair use
two of its three symmetric legs for the ring connections,
leaving the third symmetric leg and the selector output open.
Each internal edge is independently equality or complemented
equality. Over any characteristic-two field, no independent
binary basis changes on the open legs can produce single-parity
support if \(n\ge4\). For \(n=3\) this still holds unless all
three edges are complemented, in which case the ring already
has even support. These are assertions about the open tensor
with the specified wire type, not about arbitrary cyclic
groupings or the computational complexity of parity counting.

**How the proof sees the ring.** For the two local internal
bits \(00\), \(11\), or unequal, the open two-bit word is
respectively \(C=11\), \(A=10\), or \(B=01\). Write \(w_i=1\)
if edge \(i\) is complemented. The number of \(B\)'s is
congruent to \(\sum_i w_i\) modulo two: it is the sum of all
local internal bits. A prescribed boundary word with at least
one non-\(B\) position fixes both incident bits there, and then
determines each remaining bit around the ring. Thus if
consistent, its coefficient is one. The all-\(B\) boundary has
either zero or two completions, so has coefficient zero.

Any supported boundary with **at least two non-\(B\) positions**
is isolated under one-bit changes to the open bits. A change
\(B\leftrightarrow C\) changes the parity of the number of
\(B\)'s. A change \(A\leftrightarrow C\) cannot work because
the unchanged non-\(B\) position fixes all the internal bits
using only the otherwise unchanged positions. These are the
only one-bit changes staying inside \(\{A,B,C\}\). For two
isolated supported words of opposite parity, the diagonal
equations in the preceding section give incompatible
eigenvalues if all open-leg traces are one. Indeed the
diagonal contribution at an isolated supported word is the
sum of the upper-left entries plus its weight modulo two.
The contradiction does not depend on entries outside the
prime field.

For \(n\ge5\), choose the two local internal bits at vertex
\(0\) to be zero. At each of its two neighbors set its
*other* local bit (away from \(0\)) to zero. At vertex \(2\)
use its still unassigned edge towards vertex \(3\) to make
its two local bits equal. This is possible for any wire
twists, and fixes a non-\(B\) vertex not adjacent to \(0\).
Now flip the physical bits of the two edges incident to
vertex \(0\), so both endpoint bits on each of those edges
flip while preserving its pairing. Vertex \(0\) changes
\(C\) to \(A\); each neighbor switches between \(B\) and
\(C\); the remaining boundary bits do not change. The two
boundary words differ in exactly three bits, and both are
isolated because vertex \(0\) and vertex \(2\) stay non-\(B\).
This gives the required opposite parities.

The \(n=3,4\) verification is finite: the code below lists
the \(2^n\) physical edge-bit tuples for each twist mask,
cancels duplicate words over characteristic two, and checks
for witnesses of opposite parity. For the exceptional triangle
the support, with each two-bit block written as a symbol, is
exactly the six permutations of \(A,B,C\), all even. This
removes the parity obstruction for this particular triangle;
it does not assert that its signature satisfies matchgate
identities or that it can occur as an admissible gadget of
the original instances.

**Checks.** All 508 twist profiles for lengths 2 through 8
were tested, with no obstruction asserted for length two.
For 56 profiles at lengths 3 through 5, an independent
contraction enumerating the four vertex rows, rather than
the wire assignments, gave identical boundary supports.
The arbitrary-local-operator linear system from the preceding
section was also infeasible in both parities on all 55
obstructed profiles of that independent check.

<details>
<summary>Ordinary-port ring checker (standalone JavaScript)</summary>

~~~js
const bit=(x,i)=>(x>>i)&1;
const parity=x=>{let p=0;while(x){p^=1;x&=x-1;}return p;};
function boundary(n,u,w){
 let y=0;
 for(let i=0;i<n;i++){
  const a=bit(u,(i+n-1)%n)^bit(w,(i+n-1)%n),b=bit(u,i);
  y=(y<<2)|(a!==b?1:a?2:3);
 }
 return y;
}
function support(n,w){
 const S=new Set();
 for(let u=0;u<2**n;u++){
  const y=boundary(n,u,w);if(S.has(y))S.delete(y);else S.add(y);
 }
 return S;
}
function isolated(S,n){
 return [...S].filter(x=>Array.from({length:2*n},(_,i)=>x^(1<<i)).every(y=>!S.has(y)));
}
let profiles=0, obstructions=0;
for(let n=2;n<=8;n++)for(let w=0;w<2**n;w++){
 const S=support(n,w), iso=isolated(S,n);
 const forbidden=new Set(iso.map(parity)).size===2;
 if(forbidden!==(n>=4||(n===3&&w!==7)))throw Error('obstruction classification');
 if(!forbidden&&new Set([...S].map(parity)).size!==1&&n===3)throw Error('triangle parity');
 if(n>=5){
  const u=(bit(w,n-1)<<(n-1))|(bit(w,n-2)<<(n-2))|(bit(w,1)<<2);
  const a=boundary(n,u,w), b=boundary(n,u^1^(1<<(n-1)),w);
  if(!iso.includes(a)||!iso.includes(b)||parity(a)===parity(b))throw Error('explicit witness');
 }
 profiles++;obstructions+=Number(forbidden);
}
if(profiles!==508||obstructions!==503)throw Error('totals');
~~~

</details>
