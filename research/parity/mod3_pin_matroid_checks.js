"use strict";
const {solve}=require("./mod3_pin_matroid");
const assert=require("node:assert/strict");
let state=19381;
function rnd(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Number((BigInt(state)*BigInt(n))>>32n);}
const p=(1n<<61n)-1n;
// Seeded synthetic draws for reproducible checks, not a proof of the bound.
function draw(p){return ((BigInt(rnd(2**32))<<32n)|BigInt(rnd(2**32)))%p;}
function exact(L,rows,ts){
  const sets=[...ts.map(t=>t.reduce((m,l)=>m|(1<<l),0)),
    ...rows.flatMap((ls,r)=>ls.map(l=>(1<<l)|(1<<(L+r))))];
  const target=(1<<(L+rows.length))-1, memo=new Set();
  function visit(m){
    if(m===target)return true;
    if(memo.has(m))return false;
    const k=(~m)&(m+1);
    for(const s of sets)if((s&k)&&!(s&m)&&visit(s|m))return true;
    memo.add(m);return false;
  }
  return visit(0);
}
function replay(L,rows,ts,w){
  assert.equal(w.pairs.length,rows.length);
  assert(w.pairs.every((l,r)=>rows[r].includes(l)));
  const all=[...w.pairs,...w.triples.flatMap(i=>ts[i])];
  assert.equal(all.length,L);assert.equal(new Set(all).size,L);
}
const counts=[];
for(let q=0;q<=3;q++){
  let yes=0,no=0;
  for(let it=0;it<160;it++){
    const R=rnd(5),L=R+3*q;
    const rows=Array.from({length:R},()=>Array.from({length:L},(_,i)=>i).filter(()=>rnd(5)<2));
    const ts=[];
    for(let a=0;a<L;a++)for(let b=a+1;b<L;b++)for(let c=b+1;c<L;c++)if(rnd(100)<8)ts.push([a,b,c]);
    if(it%4===0){
      rows.forEach((row,r)=>row.push(r));
      for(let i=R;i<L;i+=3)ts.push([i,i+1,i+2]);
    }
    const e=exact(L,rows,ts),w=solve(L,rows,ts,draw,p);
    assert.equal(w!==null,e);
    if(w){replay(L,rows,ts,w);yes++;}else no++;
  }
  counts.push({q,yes,no});
}
const rows=[[0,1],[0,1]],ts=[[2,3,4]];
assert(exact(5,rows,ts));
assert.equal(solve(5,rows,ts,()=>1n,2n),null);
const fullRankWrong=[[0,1]],third=[0n,1n];
assert(exact(4,fullRankWrong,[[1,2,3]]));
assert.equal(solve(4,fullRankWrong,[[1,2,3]],()=>third.shift(),2n),null);
console.log(JSON.stringify(counts));
