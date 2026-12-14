import assert from "node:assert/strict";

// -1 is free; null is an incompatible pair of pins.
function merge(a,b) { return a===-1 ? b : b===-1 || a===b ? a : null; }
function mod(n) { return (n%3+3)%3; }
const delta = [[2,-1,-1],[1,1,-2],[-1,2,-1],[-2,1,1],[-1,-1,2],[1,-2,1]];

function count(x,y,z=-1) {
  let shift=0, m=0;
  for (let i=0;i<x.length;i++) {
    if (x[i]===null || y[i]===null) return 0n;
    if (x[i]===-1) m++; else shift+=x[i];
    if (y[i]===-1) {m++; shift--;} else shift-=y[i];
  }
  const total=1n << BigInt(m);
  const hits=r=>(total+BigInt(delta[m%6][mod(r-shift)]))/3n;
  return z===-1 ? hits(0)+hits(1) : hits(z);
}

function masks(n) {
  if (n===0) return [[]];
  return masks(n-1).flatMap(a=>[-1,0,1].map(b=>[...a,b]));
}
function literal(x,y) {
  const d=[0n,0n,0n];
  if (x.includes(null)||y.includes(null)) return d;
  function scan(i,s) {
    if (i===2*x.length) {d[mod(s)]++; return;}
    const v=i<x.length?x[i]:y[i-x.length], h=i<x.length?1:-1;
    if (v!==1) scan(i+1,s);
    if (v!==0) scan(i+1,s+h);
  }
  scan(0,0);
  return d;
}
let merged=0;
for(let k=1;k<=5;k++) for(const a of masks(2*k)) {
  const x=a.slice(0,k), y=a.slice(k), c=literal(x,y);
  assert.equal(count(x,y,0),c[0]);
  assert.equal(count(x,y,1),c[1]);
  assert.equal(count(x,y),c[0]+c[1]);
  merged++;
}
let pairs=0; const yes=[];
for(let k=1;k<=3;k++) {
  const all=masks(2*k);
  const legal=[];
  for(let w=0;w<1<<(2*k);w++){
    const x=Array.from({length:k},(_,i)=>(w>>i)&1);
    const y=Array.from({length:k},(_,i)=>(w>>(k+i))&1);
    const z=mod(x.reduce((s,v,i)=>s+v-y[i],0));
    if(z<2) legal.push({left:[...x,...y],right:[...y,...x.slice(1),x[0]],z});
  }
  const fits=(p,b)=>p.every((v,i)=>v===-1||v===b[i]);
  const L=all.map(p=>legal.reduce((s,w,i)=>fits(p,w.left)?s|(1n<<BigInt(i)):s,0n));
  const R=all.map(p=>legal.reduce((s,w,i)=>fits(p,w.right)?s|(1n<<BigInt(i)):s,0n));
  const z0=legal.reduce((s,w,i)=>w.z===0?s|(1n<<BigInt(i)):s,0n);
  const pop=b=>{let c=0n;while(b) {b&=b-1n;c++;}return c;};
  let yesK=0;
  for(let i=0;i<all.length;i++) for(let j=0;j<all.length;j++) {
    const l=all[i],r=all[j], w=L[i]&R[j];
    const x=l.slice(0,k).map((v,h)=>merge(v,r[k+(h+k-1)%k]));
    const y=l.slice(k).map((v,h)=>merge(v,r[h]));
    assert.equal(count(x,y),pop(w));
    assert.equal(count(x,y,0),pop(w&z0));
    assert.equal(count(x,y,1),pop(w&~z0));
    if(w) yesK++;
    pairs++;
  }
  yes.push(yesK);
}
assert.equal(count([0],[1]),0n);
assert.equal(count([-1],[1]),1n);
assert.equal(count([null],[0]),0n);
console.log({merged,pairs,yes});
