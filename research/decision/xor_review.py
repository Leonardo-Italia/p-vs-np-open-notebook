"""Independent projection-rank and integer-boundary audit for Note 15."""
from itertools import product
from collections import defaultdict, Counter
import random

def words(q):
    for labels in range(1<<(2*q-1)):
        mask=0
        for i,j in product(range(q),repeat=2):
            mask|=(((labels>>i)^(labels>>(q+j)))&1)<<(i*q+j)
        yield mask

def rank(basis):
    rows={}
    for v in basis:
        while v:
            h=v.bit_length()
            if h in rows: v ^= rows[h]
            else: rows[h]=v;break
    return len(rows)

rng=random.Random(20261215)
num=0
for q in range(2,10):
    M=q*q
    full=(1<<M)-1
    seq=list(words(q)) if q<=6 else []
    stars=[sum(1<<(i*q+j) for j in range(q)) for i in range(q)]+[sum(1<<(i*q+j) for i in range(q)) for j in range(q)]
    masks=[]
    for h in range((q+2)//3,(2*q)//3+1):
        masks.append((1<<(h*q))-1)
    for _ in range(80):
        a=rng.randint((M+2)//3,(2*M)//3)
        masks.append(sum(1<<j for j in rng.sample(range(M),a)))
    for A in masks:
        B=full^A
        lam=rank(v&A for v in stars)+rank(v&B for v in stars)-(2*q-1)
        assert lam>=q-1
        if q<=6:
            groups=defaultdict(set)
            for w in seq: groups[w&A].add(w&B)
            s=set(map(frozenset,groups.values()))
            bucket=Counter(map(frozenset,groups.values()))
            assert len(s)==2**lam
            assert sum(map(len,s))==len(set(w&B for w in seq))
            assert all(len(k)*v==2**(2*q-1-lam) for k,v in bucket.items())
        num+=1
print('Independent GF(2) rank and projection checks:',num)

from xor_mesh import CROSS, SMALL, LARGE, TEST, solve
def all_sums(edges):
    out=[(0,0)]
    for i,w in enumerate(edges):
        out.extend([(s+w,m+(1<<i)) for s,m in out])
    return out
def verify(P,phase):
    n=len(P)
    edges=[(1<<u)+(1<<v) for u,v in zip(P,P[1:])]
    h=len(edges)//2
    first=all_sums(edges[:h])
    second=defaultdict(list)
    for s,m in all_sums(edges[h:]):second[s].append(m<<h)
    target=sum(1<<v for v in range(n) if v%2!=phase)
    out={}
    for c,d,a,b in product((0,1),repeat=4):
        x=target+(d<<n)-c-(a<<P[0])-(b<<P[-1])
        sol=[m|k for s,m in first for k in second.get(x-s,())]
        assert len(sol) <= 1
        if sol:out[c,d,a,b]=sol[0]
    assert out==solve(P,phase)
for P in [CROSS,CROSS[::-1],SMALL,LARGE,*TEST]:
    for p in (0,1):verify(P,p)
print('Independent meet-in-the-middle confirmations: 192 boundary settings')
