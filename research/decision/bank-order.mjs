import assert from "node:assert/strict";

function wires(k,shift){
 const es=[];
 for(let i=0;i<k-1;i++)es.push([i,i+1,4]); // Two two-bit registers.
 for(let i=0;i<k;i++)es.push([i,(i+shift)%k,1]);
 return es;
}
function width(order,edges){
 const pos=new Int32Array(order.length);
 order.forEach((v,i)=>{pos[v]=i;});
 const d=new Int32Array(order.length+1);
 for(const [u,v,w] of edges){const a=Math.min(pos[u],pos[v]),b=Math.max(pos[u],pos[v]);d[a]+=w;d[b]-=w;}
 let max=0,s=0;for(const x of d){s+=x;max=Math.max(max,s);}
 assert.equal(s,0);
 return max;
}
function opt(k,edges){
 const n=1<<k,dp=Array(n).fill(Infinity);
 dp[0]=0;
 for(let S=1;S<n;S++){
  let cut=0;
  for(const [i,j,w] of edges)if(((S>>i)^(S>>j))&1)cut+=w;
  for(let i=0;i<k;i++)if((S>>i)&1)dp[S]=Math.min(dp[S],Math.max(cut,dp[S^(1<<i)]));
 }
 return dp[n-1];
}
let half=0,grid=0,maxOrbit=0,checks=0,witnesses=[];
const seq=k=>Array.from({length:k},(_,i)=>i);
for(let r=1;r<=200;r++){
 const k=2*r+1,E=wires(k,r),order=seq(k).map(i=>i*r%k);
 assert.equal(new Set(order).size,k);
 assert.ok(width(seq(k),E)>=2*r);
 const w=width(order,E);assert.ok(w<=18);maxOrbit=Math.max(maxOrbit,w);
 // Ring-neighborhood interpretation checked directly for every wire.
 const pos=Array(k);order.forEach((v,i)=>pos[v]=i);
 for(const [u,v] of E){
  const d=Math.abs(pos[u]-pos[v]);assert.ok(Math.min(d,k-d)<=2);
 }
 if(k<=13){
  const best=opt(k,E);assert.ok(best<=w&&best<=width(seq(k),E));
  witnesses.push({k,shift:r,natural:width(seq(k),E),orbit:w,optimumPaired:best});checks++;
 }
 half++;
}
for(let m=2;m<=45;m++){
 const k=m*m+1,E=wires(k,m),adj=new Set(E.map(([u,v])=>[Math.min(u,v),Math.max(u,v)].join(',')));
 for(let a=0;a<m;a++)for(let b=0;b<m;b++){
  const i=a*m+b;
  if(b<m-1)assert.ok(adj.has([i,i+1].join(',')));
  if(a<m-1)assert.ok(adj.has([i,i+m].join(',')));
 }
 assert.ok(width(seq(k),E)<=2*m+4);
 if(k<=13){const best=opt(k,E);assert.ok(best>=m-1);checks++;}
 grid++;
}
console.log(JSON.stringify({half,grid,maxOrbit,checks,witnesses},null,2));
