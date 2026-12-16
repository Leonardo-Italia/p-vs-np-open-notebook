"use strict";
// Residual interface: L left vertices; pair rows list left neighbors per right
// vertex; triples are lists of three distinct left vertices. Vertices 0..L-1.
// YES is checked combinatorially. null is UNKNOWN, never a NO certificate.
// draw(p) must sample independently and uniformly in F_p for the error bound.
function solve(L, pairs, triples, draw, p=(1n<<61n)-1n) {
  const R=pairs.length, d=L-R;
  if (d<0 || d%3 || d>18) return null; // prototype resource cap only
  const mod=x=>(x%p+p)%p;
  function inverse(x) {
    let a=x,b=p,u=1n,v=0n;
    while(b) {const q=a/b; [a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}
    if(a!==1n) throw Error("non-field");
    return mod(u);
  }
  const A=pairs.map(row=>{
    const a=Array(L).fill(0n);
    for(const i of new Set(row)) a[i]=draw(p);
    return a;
  });
  const piv=[],free=[];
  for(let j=0;j<L;j++){
    const i=A.findIndex((a,k)=>k>=piv.length && a[j]!==0n);
    if(i<0){free.push(j);continue;}
    const k=piv.length; piv.push(j);
    [A[i],A[k]]=[A[k],A[i]];
    const s=inverse(A[k][j]);
    A[k]=A[k].map(a=>mod(a*s));
    for(let b=0;b<R;b++) if(b!==k&&A[b][j]!==0n){
      const h=A[b][j]; A[b]=A[b].map((x,z)=>mod(x-h*A[k][z]));
    }
  }
  if(piv.length!==R) return null;
  const cols=Array.from({length:L},()=>[]);
  free.forEach((f,i)=>{
    for(let j=0;j<L;j++) cols[j].push(j===f?1n:0n);
    piv.forEach((b,k)=>{cols[b][i]=mod(-A[k][f]);});
  });
  const size=1<<d;
  function wedgeCol(v,c){
    const w=Array(size).fill(0n);
    for(let m=0;m<size;m++) if(v[m]){
      let minus=false;
      for(let j=d-1;j>=0;j--){
        const bit=1<<j;
        if(m&bit) minus=!minus;
        else if(c[j]) w[m|bit]+= (minus?-1n:1n)*v[m]*c[j];
      }
    }
    return w.map(mod);
  }
  const unit=Array(size).fill(0n);unit[0]=1n;
  let basis=[{vec:unit,ids:[]}];
  for(let t=0;t<d/3;t++){
    const next=new Map();
    for(const {vec,ids} of basis) for(let j=0;j<triples.length;j++){
      const orig=triples[j].reduce((v,k)=>wedgeCol(v,cols[k]),vec);
      const w=orig.slice();
      for(let m=0;m<size;m++) if(w[m]){
        const b=next.get(m);
        if(!b){const s=inverse(w[m]);next.set(m,{row:w.map(x=>mod(x*s)),vec:orig,ids:[...ids,j]});break;}
        const a=w[m];
        for(let l=m;l<size;l++) w[l]=mod(w[l]-a*b.row[l]);
      }
    }
    basis=[...next.values()];
    if(!basis.length) return null;
  }
  const ids=basis[0].ids;
  const banned=new Set(ids.flatMap(i=>triples[i]));
  if(banned.size!==d) throw Error("overlap in witness");
  const owner=Array(L).fill(-1);
  function augment(r,seen){
    for(const l of pairs[r]) if(!banned.has(l)&&!seen.has(l)){
      seen.add(l);
      if(owner[l]<0||augment(owner[l],seen)){owner[l]=r;return true;}
    }
    return false;
  }
  for(let r=0;r<R;r++) if(!augment(r,new Set())) throw Error("invalid complement");
  const pairsWitness=Array(R);
  owner.forEach((r,l)=>{if(r>=0)pairsWitness[r]=l;});
  return {triples:ids,pairs:pairsWitness};
}
module.exports={solve};
