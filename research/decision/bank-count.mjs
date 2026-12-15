import assert from "node:assert/strict";

const B=[0,1], tri=n=>[n>>2,(n>>1)&1,n&1];
const P=[[6,5,2,7,4,1],[0,3]],Z=[[8,3],[0,5,6,9,10,7,4,11,2,1]],M=[[6,1,8,7],[4,3,0,5,2,9]];
const F=[[[4,1,2,3,0,5]],[[2,3,4,5,0,1]],[[0,5,2,1,4,3]]];
const L=[[0,5,2,3,4,1]],R=[[2,3,0,1,4,5]],S=[[2,1,4,3,6,7,10,9,8,11,0,5]],X=[[2,1,4,3,10,9],[6,7,8,11,0,5]];
const prog=[[0,1,P],[0,2,P],[0,1,Z],[0,2,M],[0,1,M]];
const enumerate = function(g,c,d,l,r){
 const n=g.flat().length, T=2*((1<<n)-1)/3; let need=T+(d<<n)-c;
 let w=[];for(let i=0;i<g.length;i++){
  const p=g[i];need-=(l[i]<<p[0])+(r[i]<<p.at(-1));
  for(let h=1;h<p.length;h++)w.push((1<<p[h-1])+(1<<p[h]));
 }
 let ss=[0];for(let q of w)ss=ss.concat(ss.map(z=>z+q));
 return ss.filter(z=>z===need).length;
};
const kernel=Array.from({length:8},(_,a)=>{
 let s=Array(8).fill(0);s[a]=1;
 for(const [i,j,g] of prog){
  const n=Array(8).fill(0),T=B.flatMap(x=>B.map(y=>B.flatMap(z=>B.map(w=>enumerate(g,0,0,[x,y],[z,w])))));
  for(let u=0;u<8;u++)for(let v=0;v<8;v++){
   const x=tri(u),y=tri(v),h=3-i-j;
   if(x[h]===y[h])n[v]+=s[u]*T[2*x[i]+x[j]][2*y[i]+y[j]];
  }
  s=n;
 }
 return s;
});

const bits=n=>Array.from({length:1<<n},(_,i)=>Array.from({length:n},(_,j)=>(i>>(n-1-j))&1));
// Filter modes: pinned zero, pinned one, free.
const modes=['li','lo','ri','ro'];
const free=k=>Object.fromEntries(modes.map(p=>[p,Array(k).fill(2)]));
const filt=(f,b)=>enumerate(F[f],0,0,[b],[b]);
for(const b of B){
 assert(enumerate(L,0,b,[b],[0])===1);
 assert(enumerate(R,b,0,[0],[b])===1);
 assert(enumerate(S,0,0,[b],[b])===1);
 assert(enumerate(X,0,0,[b,0],[0,b])===1);
}
assert(filt(0,0)===1&&filt(1,1)===2);
// Scan the two banks interleaved by channel, retaining two registers and x_i.
function joint(f,k,z){
 let sum=0n;
 for(const start of B){
  let p=Array(32).fill(0n);
  p[16*start+2*z]=1n;
  for(let i=0;i<k;i++){
   const q=Array(32).fill(0n);
   for(let j=0;j<32;j++)if(p[j]){
    const x=j>>4,l=(j>>2)&3,r=j&3;
    for(const y of B)for(const nx of B){
     const w=filt(f.li[i],x)*filt(f.lo[i],y)*filt(f.ri[i],y)*filt(f.ro[i],nx);
     if(!w)continue;
     for(let nl=0;nl<4;nl++)for(let nr=0;nr<4;nr++){
      const pl=kernel[x*4+l][y*4+nl],pr=kernel[y*4+r][nx*4+nr];
      if(pl&&pr)q[nx*16+nl*4+nr]+=p[j]*BigInt(w*pl*pr);
     }
    }
   }
   p=q;
  }
  sum+=p[16*start+8*z];
 }
 return sum;
}
function shape(left,f,k){
 let n=0;
 function block(g){const res=g.map(p=>p.map(i=>n+i));n+=g.flat().length;return res;}
 const src=left?f.li:f.ri, out=left?f.lo:f.ro, arr=[];
 const spacer=()=>arr.push(...block(S)[0]);
 const cap=left?null:block(R)[0];spacer();
 const ins=Array(k),outs=Array(k);
 for(let j=0;j<k;j++){
  const i=left?j:k-1-j;
  ins[i]=block(F[src[i]])[0];spacer();outs[i]=block(F[out[i]])[0];spacer();
 }
 const end=block(F[0])[0];spacer();
 const a=block(X);spacer();const b=block(X);spacer();
 const u=[],v=[],ds=[];
 for(let i=0;i<k;i++){
  const h=[], ls=[h,u,v];ds.push(h);
  for(const [a,b,g] of prog){const [p,q]=block(g);ls[a].push(...p);ls[b].push(...q);spacer();}
 }
 if(left)u.push(...block(L)[0]);else u.unshift(...cap);
 v.push(...end);
 const result=ds.map((h,i)=>i===0?arr.concat(ins[i],a[0],u,a[1],b[0],v,b[1],h,outs[i]):ins[i].concat(h,outs[i]));
 assert(new Set(result.flat()).size===144*k+84&&n===144*k+84);
 return result;
}
// Independent carry scan: never looks up block signatures or the register.
function rawBank(g){
 const n=g.flat().length, starts=Array.from({length:n},()=>[]),ends=Array(n).fill(0n);
 const startPort=new Int16Array(n).fill(-1),endPort=new Int16Array(n).fill(-1);
 let j=0n;
 for(const [gi,path] of g.entries()){
  startPort[path[0]]=gi;endPort[path.at(-1)]=gi;
  for(let i=1;i<path.length;i++){
   const a=Math.min(path[i],path[i-1]),b=Math.max(path[i],path[i-1]),m=1n<<j++;
   starts[a].push(m);ends[b]|=m;
  }
 }
 const op=starts.map(bs=>{
  let r=[[0n,0]];
  for(const b of bs)r=r.concat(r.map(([m,d])=>[m|b,d+1]));
  return r;
 });
 return function(x,y,c,d){
  const mem=Array.from({length:n},()=>new Map());
  function visit(i,c,m){
   if(i===n){assert(m===0n);return BigInt(c===d);}
   const key=m*3n+BigInt(c);
   if(mem[i].has(key))return mem[i].get(key);
   let w=m&ends[i],w0=w,q=c+(startPort[i]===-1?0:x[startPort[i]])+(endPort[i]===-1?0:y[endPort[i]]);
   while(w){q++;w&=w-1n;}
   let r=0n;
   for(const [v,a] of op[i])if(((q+a)&1)===(i&1))r+=visit(i+1,(q+a)>>1,(m^w0)|v);
   mem[i].set(key,r);return r;
  }
  return visit(0,c,0n);
 };
}
function physical(f,k,z){
 const l=rawBank(shape(true,f,k)),r=rawBank(shape(false,f,k));
 let ans=0n;
 for(const x of bits(k))for(const y of bits(k)){
  const nl=l(x,y,0,z);if(!nl)continue;
  const nr=r(y,[...x.slice(1),x[0]],z,0);ans+=nl*nr;
 }
 return ans;
}
let tests=0,zeros=0;
let rng=123745;
const rnd=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>8)%n;};
let counts=[];
for (let k=1;k<=2;k++){
 const all=free(k), cases=k===1 ? Array.from({length:81},(_,i)=>Object.fromEntries(modes.map((p,j)=>[p,[Math.floor(i/3**j)%3]]))) : [all];
 for(let i=0;i<(k===1?0:32);i++){
  let f=free(k);for(let p of modes)f[p]=f[p].map(()=>rnd(7)<3?rnd(2):2);
  cases.push(f);
 }
 for(let z of B)for(let f of cases){
  let a=joint(f,k,z),b=physical(f,k,z);assert(a===b,`k=${k}, carry=${z}, transfer=${a}, direct=${b}`);
  tests++;zeros+=Number(a===0n);
 }
 counts.push(B.map(z=>String(joint(all,k,z))));
}
console.log({tests,zeros,freeCounts:counts});

// p[i] is the right input fed by left output i; q[j] is the left input fed by right output j.
function rewire(f,k,z,p,q){
 const inv=Array(k);p.forEach((j,i)=>{inv[j]=i;});
 const mask=j=>1n<<BigInt(j), Y=i=>k+i;
 let vector=[new Map([[0n,1n]])];
 vector=Array.from({length:16},(_,i)=>i===2*z?vector[0]:new Map());
 let live=0n, width=0;
 for(let i=0;i<k;i++){
  const ports=[i,Y(i),Y(inv[i]),q[i]];
  let next=live;for(const j of ports)next^=mask(j);
  const out=Array.from({length:16},()=>new Map());
  for(const [a,tab] of vector.entries())for(const [key,count] of tab)
   for(let b=0;b<16;b++){
    let ones=0n,seen=0n,ok=true;
    const x=(b>>3)&1,y=(b>>2)&1,u=(b>>1)&1,w=b&1;
    for(const [h,bit] of [x,y,u,w].entries()){
     const m=mask(ports[h]),val=bit?m:0n;
     if(((seen&m)&&(ones&m)!==val)||((live&m)&&(key&m)!==val)){ok=false;break;}
     seen|=m;ones|=val;
    }
    if(!ok)continue;
    const weight=filt(f.li[i],x)*filt(f.lo[i],y)*filt(f.ri[i],u)*filt(f.ro[i],w);
    if(!weight)continue;
    const newKey=((key&~seen)|ones)&next, l=a>>2,r=a&3;
    for(let s=0;s<4;s++)for(let t=0;t<4;t++){
     const g=weight*kernel[4*x+l][4*y+s]*kernel[4*u+r][4*w+t];
     if(g){const dest=out[4*s+t];dest.set(newKey,(dest.get(newKey)??0n)+count*BigInt(g));}
    }
   }
  live=next;vector=out;
  width=Math.max(width,live.toString(2).replaceAll("0","").length);
 }
 return [vector[8*z].get(0n)??0n,width];
}
function orderings(xs){
 if(!xs.length)return [[]];
 return xs.flatMap((x,i)=>orderings(xs.filter((_,j)=>j!==i)).map(rest=>[x,...rest]));
}
function single(p,q){
 const seen=new Set();let i=0;
 while(!seen.has(i)){seen.add(i);i=q[p[i]];}
 return seen.size===p.length;
}
function bankProduct(f,left,k,z){
 const from=f[left?"li":"ri"],to=f[left?"lo":"ro"];
 return (x,y)=>{
  let state=[0n,0n,0n,0n];state[left?0:2*z]=1n;
  for(let i=0;i<k;i++){
   const Fw=filt(from[i],x[i])*filt(to[i],y[i]);
   state=B.flatMap(a=>B.map(b=>state.reduce((s,n,j)=>s+n*BigInt(Fw*kernel[4*x[i]+j][4*y[i]+2*a+b]),0n)));
  }
  return state[left?2*z:0];
 };
}
let checked=0, legalSeams=0, smallest=null;
for(let k=1;k<=4;k++){
 const ids=Array.from({length:k},(_,i)=>i), os=orderings(ids), shift=ids.map(i=>(i+1)%k);
 // With carry anchored, the reverse map sends a left output to a right output.
 const left=ids.flatMap(i=>["i"+i,"o"+i]);left.push(left.shift());
 const right=ids.flatMap(i=>["i"+i,"o"+i]);
 for(const reverse of [false,true]){
  const R=reverse?right.toReversed():right;
  if(left.every((x,j)=>x[0]!==R[j][0])){
   for(const i of ids){assert(R[left.indexOf("o"+i)]==="i"+i);assert(R[left.indexOf("i"+shift[i])]==="o"+i);}
   legalSeams++;
  }
 }
 const all=free(k), cases=[all];
 for(let i=0;i<2;i++){
  let f=free(k);for(let p of modes)f[p]=f[p].map(()=>rnd(7)<3?rnd(2):2);cases.push(f);
 }
 for(const f of cases)for(const z of B){
  const lb=k<=2?rawBank(shape(true,f,k)):bankProduct(f,true,k,z),rb=k<=2?rawBank(shape(false,f,k)):bankProduct(f,false,k,z);
  const rows=bits(k).flatMap(x=>bits(k).map(y=>({x,y,v:lb(x,y,0,z)}))).filter(row=>row.v);
  const cache=new Map();
  const base=joint(f,k,z);
  for(const p of os)for(const q of os){
   let total=0n;
   for(const {x,y,v} of rows){
    const u=Array(k);p.forEach((j,i)=>{u[j]=y[i];});
    const w=q.map(i=>x[i]), key=u.join("")+w.join("");
    if(!cache.has(key))cache.set(key,rb(u,w,z,0));
    total+=v*cache.get(key);
   }
   const [got]=rewire(f,k,z,p,q);
   assert(got===total);checked++;
   if(f===all&&single(p,q)&&got!==base&&!smallest)smallest={k,z,p,q,base:String(base),other:String(got)};
  }
 }
}
assert(smallest!==null);
console.log({rewiredChecks:checked,legalSeams,smallest});

const wt=[0,1,1,2];
const mod=x=>(x+6)%3;
const sym=Array.from({length:8},(_,a)=>[a>>2,a>>1&1,a&1]);
function build(K,z,start){
 const keys=[];
 for(let x of B)for(let l=0;l<4;l++)for(let r=0;r<4;r++)
  if(mod(x+wt[l]+wt[r])===mod(start+z))keys.push([x,l,r]);
 const M=sym.map(([x,y,nx])=>keys.map(([a,l,r])=>keys.map(([b,s,t])=>a===x&&b===nx?BigInt(K[4*x+l][4*y+s]*K[4*y+r][4*nx+t]):0n)));
 const e=(x,l,r)=>keys.map(([a,b,c])=>BigInt(x===a&&l===b&&r===c));
 return {M,F:e(start,0,2*z),G:e(start,2*z,0),keys};
}
const dot=(u,v)=>u.reduce((a,x,i)=>a+x*v[i],0n);
const row=(u,m)=>m[0].map((_,j)=>u.reduce((a,x,i)=>a+x*m[i][j],0n));
const col=(m,u)=>m.map(v=>dot(v,u));
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
function basis(m,v,back=false){
 const idx=[], lin=[],words=[],queue=back?[[v,[]]]:m.map((a,j)=>[row(v,a),[j]]);
 for(let i=0;i<queue.length;i++){
  const [u,w]=queue[i];let a=u.slice();
  for(let j=0;j<lin.length;j++){
   const k=idx[j],r=lin[j];if(a[k])a=a.map((x,h)=>x*r[k]-a[k]*r[h]);
   const d=a.reduce(gcd,0n);if(d>1n)a=a.map(x=>x/d);
  }
  const k=a.findIndex(x=>x!==0n);if(k<0)continue;
  idx.push(k);lin.push(a);words.push([u,w]);
  for(let j=0;j<m.length;j++)queue.push(back?[col(m[j],u),[j,...w]]:[row(u,m[j]),[...w,j]]);
 }
 return words;
}
function det(A){
 A=A.map(a=>[...a]);let d=1n,sgn=1n;
 for(let i=0;i<A.length-1;i++){
  const j=A.findIndex((a,k)=>k>=i&&a[i]);if(j<0)return 0n;
  if(j!==i){[A[j],A[i]]=[A[i],A[j]];sgn=-sgn;}
  const p=A[i][i];
  for(let r=i+1;r<A.length;r++)for(let c=i+1;c<A.length;c++){
   const n=A[r][c]*p-A[r][i]*A[i][c];assert(n%d===0n);A[r][c]=n/d;
  }
  for(let r=i+1;r<A.length;r++)A[r][i]=0n;
  d=p;
 }
 return sgn*A.at(-1).at(-1);
}

const witnesses=[[0,0,"11577567507380938580287165562880",[[0],[1],[2],[3],[1,4],[1,5],[2,0],[2,2],[2,3],[1,4,1],[1,5,7]],[[],[2],[4],[6],[0,2],[2,2],[6,2],[1,4],[5,4],[6,0,2],[7,6,2]]],[0,1,"-155267279694122742448128",[[4],[5],[6],[7],[4,0],[4,1],[5,4],[5,5],[6,0],[6,3]],[[],[1],[3],[5],[0,1],[4,1],[0,3],[2,3],[6,3],[5,5]]],[1,0,"103027913975594533996940230656",[[0],[1],[2],[3],[0,0],[0,3],[1,4],[1,5],[2,2],[2,3]],[[],[0],[2],[4],[6],[6,0],[2,2],[6,2],[1,4],[5,4]]],[1,1,"-364791569817010176",[[4],[5],[6],[7],[4,0],[4,1],[4,3],[5,4],[5,5],[5,6],[7,4]],[[],[1],[3],[5],[7],[0,1],[4,1],[2,3],[6,3],[3,5],[1,7]]]];
function streamWord(u,w,M){for(const j of w)u=row(u,M[j]);return u;}
for(const [z,x,d,U,V] of witnesses){
 const {M,F,G,keys}=build(kernel,z,x);
 assert(U.length===keys.length && V.length===keys.length);
 assert(U.every(u=>u.length>0));
 const H=U.map(u=>V.map(v=>dot(streamWord(F,u.concat(v),M),G)));
 assert(det(H)===BigInt(d));
 const reached=basis(M,F), observed=basis(M,G,true);
 assert(reached.length===keys.length && observed.length===keys.length);
}
function compressed(f,k,z){
 let sum=0n;
 for(const x0 of B){
  const {M,F,G}=build(kernel,z,x0);
  let u=F;
  for(let i=0;i<k;i++){
   const next=u.map(()=>0n);
   for(const [j,[x,y,nx]] of sym.entries()){
    const q=filt(f.li[i],x)*filt(f.lo[i],y)*filt(f.ri[i],y)*filt(f.ro[i],nx);
    if(!q)continue;
    row(u,M[j]).forEach((a,h)=>{next[h]+=a*BigInt(q);});
   }
   u=next;
  }
  sum+=dot(u,G);
 }
 return sum;
}
let rankChecks=0, rankSeed=297013;
const rankRnd=n=>{rankSeed=(Math.imul(rankSeed,1664525)+1013904223)>>>0;return (rankSeed>>>8)%n;};
for(let k=1;k<=24;k++){
 for(let j=0;j<5;j++){
  const f=free(k);
  if(j)for(const p of modes)f[p]=f[p].map(()=>rankRnd(7)<3?rankRnd(2):2);
  for(const z of B){assert(compressed(f,k,z)===joint(f,k,z));rankChecks++;}
 }
}
console.log({rankChecks,hankel:witnesses.map(([z,x,d,U])=>({z,x,order:U.length,det:d}))});

const one=(w)=>w.reduce((v,j)=>{
 const a=j>>1,b=j&1;
 return row(v,kernel.slice(4*a,4*a+4).map(r=>r.slice(4*b,4*b+4).map(BigInt)));
},[1n,0n,0n,0n])[0];
const us=[[0],[2],[2,0],[2,2]],vs=[[],[1],[0,1],[1,1]];
assert(det(us.map(u=>vs.map(v=>one(u.concat(v)))))===5184n);

{
 const W=[2n,1n], PRIME=1000000007n;
 const expected=[["1","-1700","565474","-60579432","1887733945","-17468092628","19837870148","144449472","262144"],["1","-1809","1041864","-207029752","16444057296","-440630340624","-188118744064","-21142454272","16777216"],["1","-1164","486894","-88760944","6805620257","-201911971140","1328049504512","-86051389440","1073741824"]].map(p=>p.map(BigInt));
 const brackets=[[1300017n,1300018n],[782883n,782884n],[455431n,455432n]];
 const all=[];
 const ml=(A,B)=>A.map(a=>B[0].map((_,j)=>a.reduce((s,n,i)=>s+n*B[i][j],0n)));
 const pm=(A,B)=>{
  let C=Array(A.length+B.length-1).fill(0n);
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)C[i+j]+=A[i]*B[j];
  return C;
 };
 function characteristic(T){
  let A=T.map((r,i)=>r.map((_,j)=>BigInt(i===j))),p=[1n];
  for(let j=1;j<=T.length;j++){
   A=ml(T,A);const tr=A.reduce((s,r,i)=>s+r[i],0n);
   assert(tr%BigInt(j)===0n);
   const c=-tr/BigInt(j);p.push(c);A=A.map((r,i)=>r.map((n,k)=>i===k?n+c:n));
  }
  assert(A.every(r=>r.every(n=>n===0n)));
  return p;
 }
 for(const z of B){
  const count=Array(64).fill(0n);
  for(const x of B){
   const {M,F,G}=build(kernel,z,x);
   const T=M[0].map((r,i)=>r.map((_,j)=>M.reduce((a,m,h)=>{
    const [x,y,t]=sym[h];return a+m[i][j]*W[x]*W[y]*W[y]*W[t];
   },0n)));
   const C=z+x,p=characteristic(T);
   assert(p.slice(0,9).every((a,i)=>a===expected[C][i])&&p.slice(9).every(a=>a===0n));
   const arc=T.map((r,i)=>r.map((a,j)=>i===j||a>0n));
   assert(T.some((r,i)=>r[i]>0n));
   for(let k=0;k<T.length;k++)for(let i=0;i<T.length;i++)for(let j=0;j<T.length;j++)
    arc[i][j]||=arc[i][k]&&arc[k][j];
   assert(arc.every(r=>r.every(Boolean)));
   let u=T.map(()=>1n);for(let i=0;i<256;i++)u=col(T,u);
   const v=col(T,u),[l,h]=brackets[C];
   assert(u.every((a,j)=>l*a<1000n*v[j]&&1000n*v[j]<h*a));
   u=F;for(let i=0;i<count.length;i++){count[i]+=dot(u,G);u=row(u,T);}
  }
  const ref=z?[8n,14544n,14962328n,14546261152n]:[1297n,1685377n,2190574849n,2847350019457n];
  assert(ref.every((n,i)=>n===count[i+1]));
  const rec=pm(expected[z],expected[z+1]);
  for(let k=3;k+16<count.length;k++)assert(rec.reduce((a,c,i)=>a+c*count[k+16-i],0n)===0n);
  const D=Array.from({length:16},(_,i)=>count.slice(i+3,i+19));
  const minor=(det(D)%PRIME+PRIME)%PRIME;
  assert(minor===(z?340957446n:599781803n));
  for(let k=1;k<=8;k++)assert(count[k]===joint(free(k),k,z));
  all.push({carry:z,first:count.slice(1,5).map(String),minor:String(minor)});
 }
 console.log({freeCarryRecurrences:all,rootBracketsThousandths:brackets.map(r=>r.map(String))});
}

{
 const SCALE=1000000000n,N=64n;
 const kernels=[build(kernel,0,0).M,build(kernel,0,1).M,build(kernel,1,1).M];
 function weighted(C,a,flip){
  const [l,r]=flip?[a,N]:[N,a],mats=kernels[C];
  return mats[0].map((r0,i)=>r0.map((_,j)=>mats.reduce((s,m,h)=>{
   const [x,y,t]=sym[h];const q=BigInt(x+2*y+t);
   return s+m[i][j]*l**(4n-q)*r**q;
  },0n)));
 }
 // An integer candidate vector is enough; estimates are never used as certificates.
 function bracket(T,lower){
  let u=T.map(()=>SCALE);
  for(let i=0;i<96;i++){
   const v=col(T,u),m=v.reduce((a,b)=>a>b?a:b,1n);
   u=v.map(a=>lower?a*SCALE/m:1n+a*SCALE/m);
  }
  let bound=null;
  const den=N**4n;
  col(T,u).forEach((a,i)=>{
   if(!u[i]){assert(lower);return;}
   const b=u[i]*den;
   const q=lower?(a*SCALE/b):((a*SCALE+b-1n)/b);
   bound=bound===null?q:lower?(q<bound?q:bound):(q>bound?q:bound);
  });
  assert(bound!==null && bound>0n);
  return bound;
 }
 let cert=[];let minGap=10n**20n,ratio01=0n,ratio12=0n;
 for(const flip of [false,true]){
  const lo=[],hi=[];
  for(let a=0n;a<=N;a++){
   lo.push([0,1].map(C=>bracket(weighted(C,a,flip),true)));
   hi.push([1,2].map(C=>bracket(weighted(C,a,flip),false)));
  }
  for(let i=0;i<Number(N);i++){
   const L=lo[i],U=hi[i+1];
   assert(L[0]>U[0]&&L[1]>U[1]);
   for(const g of [L[0]-U[0], L[1]-U[1]])if(g<minGap)minGap=g;
   const ceil=(x,y)=>(x+y-1n)/y;
   const a=ceil(U[0]*SCALE,L[0]),b=ceil(U[1]*SCALE,L[1]);
   if(a>ratio01)ratio01=a;if(b>ratio12)ratio12=b;
   cert.push([flip,i,...L.map(String),...U.map(String)]);
  }
 }
 const equal=[0,1,2].map(C=>[bracket(weighted(C,N,false),true),bracket(weighted(C,N,false),false)].map(String));
 assert(ratio01<916000000n&&ratio12<793000000n);
 console.log({equalWeightNanos:equal,intervals:cert.length,minGapNanos:String(minGap),ratio01Nanos:String(ratio01),ratio12Nanos:String(ratio12)});
}
