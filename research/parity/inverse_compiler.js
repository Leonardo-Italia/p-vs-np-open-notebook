const T={"L16":[[12,13,10,11,8,9,6,7,4,5,2,3,0,1,14,15]],"L22":[[10,11,20,21,0,1,18,19,16,17,6,7,14,15,12,13,8,9,4,5,2,3]],"X":[[14,17,16,5,10,9,6,7,8,15,12,13,0,11,4,3,2,1]],"F":[[2,3,4,1,8,7,10,9,0,11,6,5]],"P":[[2,1,4,3,6,7,10,9,8,11,0,5]],"S":[[2,1,4,3,10,9],[6,7,8,11,0,5]]};
const {L16,L22,X,F,P,S}=T;
const edges=(p,s=0)=>new Set(p.flatMap(q=>q.slice(1).map((b,i)=>[q[i]+s,b+s].sort((a,b)=>a-b).join(","))));
const n=p=>p.flat().length, R=m=>Array.from({length:m},(_,i)=>i);
function ok(a){if(!a)throw Error("check failed");}
let checks=0;
for(const G of [[L16,L22],[X,F],[X,P,S],[P,S]]){
 for(const A of G)for(const B of G)for(let s=0;s<n(A);s++){
  if(s===0&&A===B)continue;
  const e=edges(A),f=edges(B,s),D=R(n(A)+n(B)).fill(0);
  ok([...new Set([...e,...f])].some(k=>{
   const [u,v]=k.split(",").map(Number);
   return ++D[u]>2||++D[v]>2||(v<n(A)&&!e.has(k))||(u>=s&&v<s+n(B)&&!f.has(k));
  }));checks++;
 }
}
function graph(q){
 const g=q.map(()=>[]);
 ok(new Set(q).size===q.length&&q.every(v=>Number.isInteger(v)&&v>=0&&v<q.length));
 q.forEach((v,i)=>g[v].push(q[(i+q.length-1)%q.length],q[(i+1)%q.length]));
 return g;
}
function has(g,s,T){
 if(s<0||s+n(T)>g.length)return false;
 const e=edges(T,s);
 for(let a=s;a<s+n(T);a++)for(const b of g[a])if(b>a&&b<s+n(T)&&!e.delete(a+","+b))return false;
 return !e.size;
}
function strip(q){
 const g=graph(q), label=[0];let i=1,j=1;
 while(i<q.length-1){
  const found=[L16,L22].filter(t=>i+n(t)<q.length&&has(g,i,t));
  ok(found.length===1);
  for(let k=0;k<n(found[0]);k++)label[i++]=j;
  j++;
 }
 label[i]=j;
 const a=q.filter((v,k)=>label[v]!==label[q[(k+q.length-1)%q.length]]).map(v=>label[v]);
 graph(a);return a;
}
function unx(q){
 const g=graph(q),end=q.length-12;ok(!(end%2)&&has(g,end,F));
 const map=R(q.length).fill(-1);let j=0;
 for(let i=0;i<end;){if(i+18<=end&&has(g,i,X)){i+=18;}else{map[i++]=j++;}}
 const a=q.map(v=>map[v]).filter(v=>v>=0);graph(a);return a;
}
let seed=3904172;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%n;
const perm=n=>{const a=R(n);for(let i=n-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;};
const canon=q=>{const i=q.indexOf(0),f=q.slice(i).concat(q.slice(0,i));return [0,...(f[1]<f.at(-1)?f.slice(1):f.slice(1).reverse())].join(",");};
let columns=0,maxColumn=0,baseCases=0;
for(let trial=0;trial<180;trial++){
 const p=2+rand(11),offset=R(p).map(j=>j*14),w=14*p;
 const b=perm(p),c=perm(p);
 const old=b.flatMap((v,j)=>[offset[v],offset[c[j]]+1]).flatMap((v,j)=>j===0?
  [v,...offset.flatMap(a=>[...P[0]].reverse().map(x=>x+a+2))]:[v]);
 const gaps=R(w+1).map(()=>[]),at=R(w).map(()=>[]),num=[];
 for(let j=rand(22);j;j--)gaps[1+rand(w-1)].push([rand(w-1),X]);
 gaps[w].push([rand(w-1),F]);
 let a=0;
 for(let j=0;j<=w;j++){
  for(const [e,t] of gaps[j]){
   const order=(a+t[0][0]+old[e])%2?t[0]:[...t[0]].reverse();
   at[e].push(...order.map(x=>x+a));a+=n(t);
  }
  if(j<w)num[j]=a++;
 }
 let q=old.flatMap((v,e)=>[num[v],...at[e]]);
 const pin=q.indexOf(0);q=q.slice(pin).concat(q.slice(0,pin));
 ok(q.every((v,i)=>(v^q[(i+1)%q.length])&1));
 const highest=q.indexOf(a-1),block=[];let h=1;
 for(let j=1;j<a-1;j++){const t=rand(2)?L16:L22;block[j]=t[0].map(x=>x+h);h+=n(t);}
 const z=q.flatMap((v,i)=>v===0?[0]:v===a-1?[h]:i<highest?block[v]:[...block[v]].reverse());
 const d=strip(z);ok(canon(d)===canon(q));const r=unx(d);ok(canon(r)===canon(old));
 const g=graph(r);
 ok(offset.every(a=>has(g,a+2,P)));
 ok(R(w).filter(a=>has(g,a,P)||has(g,a,S)).join(",")===offset.map(a=>a+2).join(","));
 baseCases++;columns+=z.length;maxColumn=Math.max(maxColumn,z.length);
}
console.log(JSON.stringify({checks,baseCases,columns,maxColumn}));
