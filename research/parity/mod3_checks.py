"""Direct Tseitin instance generator and blind tests for Note 18."""
from itertools import product
from random import Random
from collections import Counter
import json
import sys
from check import cubic,positive
from mod3 import signed,project,verify,discover,refute


def tseitin(n,edges,charges,full=False):
    # For every undirected edge e use two triples at directed ports 2e,2e+1.
    ports = [[] for _ in range(n)]
    for e,(u,v) in enumerate(edges):
        ports[u].append(2*e)
        ports[v].append(2*e+1)
    assert all(ports)
    variables = 6*len(edges)
    formula = []
    def forbid(ps,bits):
        scope = [3*i+j+1 for i in ps for j in range(3)]
        formula.append(tuple(-v if b else v for v,b in zip(scope,bits)))
    for i in range(2*len(edges)):
        for bits in product((0,1),repeat=3):
            if sum(bits) != 1:
                forbid([i],bits)
    def relation(ps,rhs):
        for bits in product((0,1),repeat=3*len(ps)):
            groups = [bits[j:j+3] for j in range(0,len(bits),3)]
            if all(sum(g)==1 for g in groups):
                if sum(g.index(1) for g in groups)%3 == rhs:
                    continue
            elif not full:
                continue
            forbid(ps,bits)
    for e in range(len(edges)):
        relation([2*e,2*e+1],0)
    for ps,b in zip(ports,charges):
        relation(ps,b)
    return variables,formula


def chain(n,formula,rng):
    out = []
    for row in formula:
        line = list(row)
        rng.shuffle(line)
        while len(line)>3:
            n += 1
            out.append((line[0],line[1],n))
            line = [-n]+line[2:]
        out.append(tuple(line))
    rng.shuffle(out)
    return n,out


def blinded(raw,n,rng):
    rows = cubic(raw)
    perm = rng.sample(range(len(rows)),len(rows))
    # Test oracle only. Use the actual copy allocation of check.cubic to
    # translate recovered names back to source coordinates after the call.
    least = [len(rows)]*(2*n)
    for i,row in enumerate(raw):
        for j,v in enumerate(row):
            if v < 2*n:
                least[v] = min(least[v],perm[3*i+j])
    back = {min(a,b):(i+1 if a<b else -i-1)
            for i,(a,b) in enumerate(zip(least[:n],least[n:]))}
    assert len(back)==n
    return [tuple(perm[u] for u in rng.sample(r,3))
            for r in rng.sample(rows,len(rows))],back


def check_clauses(recovered,back,truth):
    got = Counter(frozenset(back[v] if b else -back[v] for v,b in row)
                  for row in recovered)
    assert got == Counter(map(frozenset,truth))


def brute(n,edges,charges):
    for values in product(range(3),repeat=len(edges)):
        r = [0]*n
        for a,(u,v) in zip(values,edges):
            r[u] += a
            r[v] -= a
        if all((x-y)%3==0 for x,y in zip(r,charges)):
            return True
    return False


def cases():
    rng = Random(42817)
    checked = total = 0
    for nv in range(1,8):
        for _ in range(10):
            f = [(i,-i) for i in range(1,nv+1)]
            for _ in range(7):
                f.append(tuple(rng.choice((1,-1))*rng.randint(1,nv)
                               for _ in range(rng.randint(1,3))))
            r = positive(nv,f)
            # Shuffle every allowed slot before cubicization, then all names.
            shuffled = [r[0]]+[tuple(rng.sample(t,3)) for t in rng.sample(r[1:],len(r)-1)]
            rows,back = blinded(shuffled,nv,rng)
            cnf = signed(rows)
            check_clauses(cnf,back,f)
            names = sorted({x for clause in cnf for x,_ in clause})
            assert len(names)==nv
            target = got = 0
            for bits in product((0,1), repeat=nv):
                target += all(any(bits[abs(t)-1]==(t>0) for t in row) for row in f)
                a = dict(zip(names,bits))
                got += all(any(a[v]==b for v,b in row) for row in cnf)
            assert got == target
            proof = refute(rows)
            assert proof is None or target==0
            checked += 1
            total += got
    print("renamed signed formulas, projected assignments",checked,total,flush=True)


def exercise(n,edges,charges,full,rng):
    expected = brute(n,edges,charges)
    nbits,cnf = tseitin(n,edges,charges,full)
    n3,f3 = chain(nbits,cnf,rng)
    raw = positive(n3,f3)
    rows,back = blinded(raw,n3,rng)
    recovered = signed(rows)
    check_clauses(recovered,back,f3)
    check_clauses(project(recovered),back,cnf)
    del recovered,back
    proof = discover(rows)
    if expected:
        assert proof is None
        assert not verify(rows,[[1,[],[],1]])
    else:
        assert proof and verify(rows,json.loads(json.dumps(proof)))
        if min(Counter(v for edge in edges for v in edge).values()) >= 2:
            # No empty local table suffices on these examples.
            assert all(any(a) for _,_,a,_ in proof)
            assert len({tuple(scope) for _,scope,_,_ in proof}) > 1
        # The total still says 0=1, but this local equation is unsupported.
        assert not verify(rows,[[1,[],[],1]])
        old = proof[0][3]
        proof[0][3] = (old+1)%3
        assert not verify(rows,proof)
        proof[0][3] = old
    return len(rows), 0 if proof is None else len(proof)


def graphs(extended):
    rng = Random(5319)
    graph_cases = [(2,[(0,1)]), (3,[(1,0),(1,2)]), (2,[(0,1),(1,0)]),
                   (3,[(0,1),(1,2),(2,0)]), (4,[(0,1),(2,3)])]
    tested = yes = largest = 0
    for n,edges in graph_cases:
        for i in range(3):
            charges = [i,-i%3]+[0]*(n-2)
            for diff in (0,1):
                charges[0] = (i+diff)%3
                size,terms = exercise(n,edges,charges,False,rng)
                largest = max(largest,size)
                tested += 1
                yes += int(not terms)
    print("small Tseitin tests, feasible, max cubic size",tested,yes,largest,flush=True)
    for full,n,edges in [(True,3,[(0,1),(1,2),(2,0)]),
                         (False,4,[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)])]:
        for diff in (0,1):
            charges = [diff,1,2]+[0]*(n-3)
            print("full" if full else "one-hot restricted",n,charges,
                  "cubic rows, certificate terms",
                  exercise(n,edges,charges,full,rng),flush=True)
    # Globally balanced, but the two components have opposite nonzero charges.
    assert exercise(4,[(0,1),(2,3)],[0,1,0,2],False,rng)[1]
    if extended:
        rng = Random(18)
        edges = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
        for diff in (0,1):
            charges = [diff,1,2,0]
            print("full K4",charges,exercise(4,edges,charges,True,rng),flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    cases()
    graphs("--full" in sys.argv)
