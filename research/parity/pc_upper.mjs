// Check the bag-indicator PC construction and finite alternating subset sums.
import assert from 'node:assert/strict';
const range=n=>Array.from({length:n},(_,i)=>i);
const set=a=>[...new Set(a)].sort((x,y)=>x-y);
const intersect=(a,b)=>a.filter(x=>b.includes(x));
const encode=(vals,bag)=>bag.reduce((m,x,i)=>m+(vals.get(x)<<i),0);
const asn=(mask,bag)=>new Map(bag.map((v,i)=>[v,(mask>>i)&1]));
const xor=(a,b)=>{const u=new Set(a);for(const x of b)u.has(x)?u.delete(x):u.add(x);return u;};
const mul=(a,b)=>{const u=new Set();for(const x of a)for(const y of b){const z=x|y;u.has(z)?u.delete(z):u.add(z);}return u;};
const eq=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
const lit=(v,b)=>b?new Set([1n<<BigInt(v)]):new Set([0n,1n<<BigInt(v)]);
function indicator(vals,bag) {
  return bag.reduce((p,v)=>mul(p,lit(v,vals.get(v))),new Set([0n]));
}
function splitIdentity(bag,keep,m) {
  const values=asn(m,keep), spare=bag.filter(v=>!keep.includes(v));
  let sum=new Set();
  for(let n=0;n<2**spare.length;n++)sum=xor(sum,indicator(new Map([...values,...asn(n,spare)]),bag));
  assert(eq(sum,indicator(values,keep)));
}
// Build a small test decomposition by elimination and validate it.
// This heuristic is not used to justify the planar separator bound.
function decomposition(scopes,n) {
  const g=range(n).map(()=>new Set());
  for(const s of scopes)for(const u of s.bag)for(const v of s.bag)if(u!==v)g[u].add(v);
  const live=new Set(range(n)), order=[], b=[];
  while(live.size) {
    const x=[...live].sort((a,b)=>g[a].size-g[b].size||a-b)[0];
    const y=[...g[x]];
    order.push(x); b.push({bag:set([x,...y]),higher:y,children:[],clauses:[]});live.delete(x);
    for(const u of y) {g[u].delete(x);for(const v of y)if(u!==v)g[u].add(v);}
  }
  const pos=new Map(order.map((v,i)=>[v,i])),root={bag:[],children:[],clauses:[]};
  for(let i=0;i<b.length;i++) {
    const ix=b[i].higher.map(v=>pos.get(v));
    const j=ix.length?Math.min(...ix):n;
    const par=j===n?root:b[j];par.children.push(b[i]);
    assert(b[i].higher.every(v=>par.bag.includes(v)));
  }
  for(const s of scopes) {
    const owning=s.bag.length?b[Math.min(...s.bag.map(x=>pos.get(x)))]:root;
    assert(s.bag.every(v=>owning.bag.includes(v)));owning.clauses.push(s);
  }
  return root;
}
function decide(scopes,n,verify) {
  const root=decomposition(scopes,n); let maxbag=0,steps=0;
  function go(t) {
    const children=t.children.map(go);
    const bag=t.bag;
    maxbag=Math.max(maxbag,bag.length);
    assert(bag.length<=16);
    const links=t.children.map((c,z)=>{
      const share=intersect(bag,c.bag);
      return {bag:share,src:c,ok:new Set([...children[z]].map(m=>encode(asn(m,c.bag),share))),checked:new Set()};
    });
    let good=new Set();
    for(let i=0;i<2**bag.length;i++) {
      const vals=asn(i,bag);
      const local=t.clauses.find(c=>!c.valid(vals));
      const link=links.find(c=>!c.ok.has(encode(vals,c.bag)));
      if(!local&&!link) {good.add(i);continue;}
      if(verify) {
        const small=local?local.bag:link.bag;
        if(!local) {
          const key=encode(vals,small);
          if(!link.checked.has(key)) {
            splitIdentity(link.src.bag,small,key);
            link.checked.add(key);
          }
        }
        let p=indicator(vals,small);
        for(const v of bag)if(!small.includes(v))p=mul(p,lit(v,vals.get(v)));
        assert(eq(p,indicator(vals,bag)));steps++;
      }
    }
    return good;
  }
  return {sat:go(root).size!==0,maxbag,steps};
}
function cycle(q){return q.map((a,i)=>[a,q[(i+1)%q.length]]);}
function instances(q) {
  const N=q.length,m=N/2,P=new Map(q.map((v,i)=>[v,i]));
  const sv=(i)=>[P.get(i),(P.get(i)+N-1)%N];
  const cv=(i)=>i>0&&i<N?N+i-1:-1;
  const col=range(N).map(i=>{
    const [s,r]=sv(i),c=cv(i),d=cv(i+1);
    return {bag:set([s,r,c,d].filter(v=>v>=0)),valid:v=>(v.get(c)??0)+v.get(s)+v.get(r)===(i%2)+2*(v.get(d)??0)};
  });
  const neigh=range(m).map(()=>new Set());
  for(let [x,y] of [...cycle(q),...range(N-1).map(i=>[i,i+1])]) {
    if(x%2)[x,y]=[y,x];
    neigh[(y-1)/2].add(x/2);
  }
  assert(neigh.every(s=>s.size===3));
  const guard=range(m).map(i=>{
    const labels=[...neigh[i]], hs=i>0?m+i-1:-1, hn=i+1<m?m+i:-1;
    const a=labels.find(x=>x!==i&&x!==i+1);
    const ends=labels.filter(x=>x!==m-1);
    return {bag:set([...labels,hs,hn].filter(v=>v>=0)),valid:v=>
      ((labels.reduce((z,x)=>z^v.get(x),0)^(v.get(hs)??0)^(v.get(hn)??0))===1)
      &&(i+1<m? !(v.get(i+1)&&v.get(a))&&!(v.get(hn)&&!v.get(a)):
        !(v.get(ends[0])&&v.get(ends[1])))};
  });
  return [col,guard];
}
function weightSat(q){
  const n=q.length,w=cycle(q).map(([a,b])=>(1n<<BigInt(a))+(1n<<BigInt(b)));
  const sums=xs=>xs.reduce((a,x)=>a.concat(a.map(s=>s+x)),[0n]);
  const l=new Set(sums(w.slice(0,n/2)));
  const t=2n*((1n<<BigInt(n))-1n)/3n;
  return sums(w.slice(n/2)).some(x=>l.has(t-x));
}
function layout(A,B) {
  const m=A.length+B.length;
  return [0,...A.flatMap(i=>[2*i+1,2*i+2]),2*m+1,...B.slice().reverse().flatMap(i=>[2*i+2,2*i+1])];
}
function glue(t,u){
  const n=t[0].length+t[1].length;
  return t.map((x,i)=>x.concat(u[i].map(v=>n+v)));
}
function* perms(xs) {
  if(!xs.length){yield [];return;}
  for(let i=0;i<xs.length;i++)for(const p of perms(xs.filter((_,j)=>i!==j)))yield [xs[i],...p];
}
function legal(A,B) {
  const m=A.length+B.length;
  return [A,B].every(C=>C.length&&C[0]!==0&&C.at(-1)!==m-1&&C.every((x,j)=>!j||x!==C[j-1]+1));
}
function main() {
  const hz=layout(...glue([[1,3],[4,7,6,5,0,8,2]],[[2,1,0,3],[4,7,6,5]]));
  const sat=[0,9,10,7,8,5,6,3,4,1,2,11], no=[0,3,4,7,8,11,2,1,6,5,10,9];
  let total=0,satCount=0,proofSteps=0,max=[0,0], explicit=0;
  function check(q,verify) {
    const [col,guard]=instances(q), x=decide(col,2*q.length-1,verify), y=decide(guard,q.length-1,verify);
    const ans=weightSat(q);assert(x.sat===ans&&y.sat===ans);
    if(ans)satCount++;
    proofSteps+=x.steps+y.steps;total++;
    if(verify)explicit++;
    max=[Math.max(max[0],x.maxbag),Math.max(max[1],y.maxbag)];
  }
  assert(!weightSat(hz));assert(weightSat(sat));assert(!weightSat(no));
  for(const q of [sat,no,hz])check(q,true);
  for(const p of perms(range(5)))for(let k=1;k<5;k++) {
    const A=p.slice(0,k),B=p.slice(k);
    if(A[0]<B[0]&&legal(A,B))check(layout(A,B),true);
  }
  // Also exercise a few layouts at 18 columns.
  let extra=0;
  outer:for(const p of perms(range(8)))for(let k=1;k<8;k++) {
    const A=p.slice(0,k),B=p.slice(k);
    if(A[0]<B[0]&&legal(A,B)){check(layout(A,B),false);if(++extra===160)break outer;}
  }
  console.log(JSON.stringify({total,satCount,explicit,proofSteps,max}));
}
main();
