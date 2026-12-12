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
