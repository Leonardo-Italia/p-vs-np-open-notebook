"""Independent audit cases: incidence ranks, signed chains, certificate replay."""
from itertools import combinations, product
from random import Random
from collections import Counter, defaultdict
import json
from check import cubic, positive
from mod3 import discover, verify, refute


def vectors(n, edges, charge):
    """Integer oracle; no quotient, no clause propagation, no modular elimination."""
    fail = 0
    for vals in product(range(3), repeat=len(edges)):
        balance = [0] * n
        for (u, v), x in zip(edges, vals):
            balance[u] += x
            balance[v] -= x
        fail += all((x - y) % 3 == 0 for x, y in zip(balance, charge))
    return fail


def blinded_cubic(n, edges, charge, rng):
    port = [[] for _ in charge]
    eq = []
    m = 6 * len(edges)
    # Shuffle per-port indicator meanings independently in the encoding.
    names = [rng.sample(list(range(3*i+1, 3*i+4)), 3) for i in range(2*len(edges))]
    for j, (u, v) in enumerate(edges):
        port[u].append(2*j)
        port[v].append(2*j+1)
        eq.append(((2*j, 2*j+1), 0))
    eq += [(tuple(p), b) for p,b in zip(port, charge)]
    clauses = []
    for p in names:
        for flags in product(range(2),repeat=3):
            if sum(flags)!=1:
                clauses.append(tuple(-x if b else x for x,b in zip(p,flags)))
    for ports, target in eq:
        for value in product(range(3), repeat=len(ports)):
            if (sum(value)-target)%3 == 0:
                continue
            literals=[-x if j==v else x for p,v in zip(ports,value)
                      for j,x in enumerate(names[p])]
            rng.shuffle(literals)
            while len(literals)>3:
                m += 1
                q=rng.choice((-m,m))
                clauses.append((*literals[:2],q))
                literals=[-q,*literals[2:]]
            clauses.append(tuple(literals))
    rng.shuffle(clauses)
    raw=cubic(positive(m,clauses))
    perm=rng.sample(range(len(raw)),len(raw))
    out=[tuple(perm[i] for i in r) for r in raw]
    rng.shuffle(out)
    return out


def scalar_conflict(rows, scope, bits):
    """Scalar, repeated full scan; no bit-mask propagation or parser."""
    a=dict(zip(scope,bits))
    while True:
        prev=len(a)
        for row in rows:
            vals=Counter(row)
            target=1-sum(m*a[v] for v,m in vals.items() if v in a)
            missing={v:m for v,m in vals.items() if v not in a}
            allowed=[b for b in product((0,1),repeat=len(missing))
                     if sum(x*m for x,m in zip(b,missing.values()))==target]
            if not allowed:
                return True
            for i,v in enumerate(missing):
                if all(t[i]==allowed[0][i] for t in allowed):
                    a[v]=allowed[0][i]
        if len(a)==prev:
            return False


def replay_all_rows(rows, proof):
    # Derive equalities separately as connected components of a graph of
    # row-subtraction consequences; do not use the verifier's quotient.
    buckets=defaultdict(set)
    for row in rows:
        for pivot in range(3):
            rest=tuple(sorted(row[:pivot]+row[pivot+1:]))
            buckets[rest].add(row[pivot])
    near=defaultdict(set)
    for values in buckets.values():
        for u,v in combinations(values,2):
            near[u].add(v)
            near[v].add(u)
    ids={}
    for v in range(len(rows)):
        if v in ids:
            continue
        queue=[v]
        ids[v]=v
        for u in queue:
            for t in near[u]:
                if t not in ids:
                    ids[t]=v
                    queue.append(t)
    quot=[tuple(ids[v] for v in row) for row in rows]
    lhs=Counter()
    rhs=0
    checked=0
    for mul,scope,a,b in proof:
        for v,c in zip(scope,a):
            lhs[v] += mul*c
        rhs += mul*b
        for x in product((0,1),repeat=len(scope)):
            if sum(v*c for v,c in zip(x,a))%3!=b:
                assert scalar_conflict(quot,scope,x)
                checked+=1
    assert rhs%3==1 and all(v%3==0 for v in lhs.values())
    return checked


def main():
    rng=Random(658985)
    groups=[
        (2, [(0,1)]),
        (2, [(1,0),(0,1),(0,1)]),  # independent parallel edge ports
        (3, [(0,1),(1,2),(2,0)]),
        (4, [(0,1),(1,2),(2,3),(3,0),(0,2)]),
        (4, [(0,1),(2,3)]),        # zero global, nonzero component charges
        (5, [(0,1),(1,2),(2,0),(3,4)]),
    ]
    nchecks = rowinds = maxrows = yes = no = tampered = 0
    for n,eg in groups:
        for repeat in range(4):
            q=[rng.randrange(3) for _ in range(n)]
            # Force each component's total to zero on every second case.
            if repeat%2==0:
                visited=set()
                for u in range(n):
                    if u in visited:continue
                    reach={u}
                    while True:
                        z=reach|{b for a,b in eg+[(b,a) for a,b in eg] if a in reach}
                        if z==reach:break
                        reach=z
                    visited|=reach
                    q[u]=(q[u]-sum(q[v] for v in reach))%3
            if n==4 and len(eg)==2 and repeat==1:q=[0,1,0,2]
            expected=vectors(n,eg,q)
            rows=blinded_cubic(n,eg,q,rng)
            maxrows=max(maxrows,len(rows))
            proof=discover(rows)
            assert bool(proof)==(expected==0),(q,eg,expected)
            assert (refute(rows) is not None)==(expected==0)
            if proof:
                no+=1
                assert verify(rows,proof)
                # Independent scalar checks can be expensive; bound this pass.
                if len(rows)<12000:
                    rowinds+=replay_all_rows(rows,proof)
                bad=json.loads(json.dumps(proof))
                bad[0][-1]=(bad[0][-1]+1)%3
                assert not verify(rows,bad)
                tampered+=1
            else:
                yes+=1
                assert not verify(rows,[[1,[],[],1]])
                tampered+=1
            nchecks+=1
    print(json.dumps(dict(cases=nchecks,sat=yes,unsat=no,
                          scalar_falsifying_assignments=rowinds,
                          tampered_rejected=tampered,max_cubic_rows=maxrows)))
if __name__=="__main__":
    main()
