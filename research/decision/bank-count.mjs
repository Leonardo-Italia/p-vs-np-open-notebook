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
