const assert = require("node:assert/strict");
function signature(rows, retain = false) {
  const n = rows.length, full = (1 << n) - 1;
  const states = [[0,0],[1,1],[1,2],[2,1],[2,2],[3,3]];
  return states.reduce((out, [dropL, dropR], idx) => {
    if (retain) { dropL ^= 3; dropR ^= 3; }
    let dp = new Set([dropR]);
    for (let i=0; i<n; ++i) if (!(dropL & (1<<i))) {
      const next = new Set();
      for (const mask of dp) for (let j=0; j<n; ++j)
        if ((rows[i] & (1<<j)) && !(mask & (1<<j))) next.add(mask | (1<<j));
      dp = next;
    }
    return out | (Number(dp.has(full))<<idx);
  },0);
}
function byAugmentation(rows, retain=false) {
  let out=0, idx=-1;
  for (let [dl,dr] of [[0,0],[1,1],[1,2],[2,1],[2,2],[3,3]]) {
    ++idx;
    if (retain) { dl^=3; dr^=3; }
    const mate=Array(rows.length).fill(-1);
    function aug(i,seen) {
      for (let j=0;j<rows.length;++j) if (!(dr>>j&1) && (rows[i]>>j&1) && !seen.has(j)) {
        seen.add(j);
        if (mate[j]<0 || aug(mate[j],seen)) { mate[j]=i; return true; }
      }
      return false;
    }
    if (rows.every((_,i)=>(dl>>i&1)||aug(i,new Set()))) out|=1<<idx;
  }
  return out;
}
function replacement(s) {
  assert(s & 1);
  const a = (s>>1)&3, b = (s>>3)&3;
  const capacity2 = Boolean((a&1 && b&2) || (a&2 && b&1));
  if (capacity2 && !(s&32)) {
    assert.equal(s,31);
    return [4,4,7];
  }
  assert.equal(Boolean(s&32),capacity2);
  return [a,b];
}
const counts = {};
let tested=0;
for (let n=2; n<=4; ++n) for (let bits=0; bits<2**(n*n); ++bits) {
  const rows = Array.from({length:n}, (_,i) => (bits >>> (n*i)) & ((1<<n)-1));
  const s = signature(rows);
  assert.equal(byAugmentation(rows),s);
  if (!(s&1)) continue;
  assert.equal(signature(replacement(s),true),s);
  assert.equal(byAugmentation(replacement(s),true),s);
  counts[s]=(counts[s]??0)+1;
  ++tested;
}
const cubic = [20,20,11,11,28];
for (let i=0;i<5;++i) {
  assert.equal(cubic[i].toString(2).replaceAll("0","").length,i<2?2:3);
  assert.equal(cubic.filter(row => row&(1<<i)).length,i<2?2:3);
}
assert.equal(signature(cubic),31);
assert.equal(signature([3,3]),63);
assert.equal(signature([4,4,7],true),31);
console.log(JSON.stringify({tested,counts}));
