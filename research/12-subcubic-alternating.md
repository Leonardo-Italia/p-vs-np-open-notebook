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

Require bipartiteness, maximum simple degree three, and assume the common edges of the numerical path and the selection cycle form a matching. The degree-three hardness construction above does not satisfy this last requirement. In this more restricted class, an exact prefix formulation gives deterministic decision and counting in \(O^*(2^{N/3})\) time and polynomial working space, where \(O^*\) suppresses polynomial factors. This does not classify the class as polynomial-time or hard. If the graph is also planar, the separator algorithm in Note 11 is asymptotically better.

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
