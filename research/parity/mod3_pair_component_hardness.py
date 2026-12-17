"""Cubic exact-cover obstruction with K3,2 pair components and no pins."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx

from mod3_pin_deficit import components, cubic, pair_barrier, solve, replay
from mod3_pin_matching import residual

def make_core(n, triples):
    occurrences = [tuple(j for j,t in enumerate(triples) if v in t) for v in range(n)]
    assert all(len(js)==3 for js in occurrences)
    rows = []
    m = len(triples)
    for v, js in enumerate(occurrences):
        a = m + 6*v
        rows.extend((j,a+2*k,a+2*k+1) for k,j in enumerate(js))
        for d in (0,1):
            row = (a+d,a+d+2,a+d+4)
            rows.extend((row,row))
    assert cubic(rows)
    return rows

def count_core(rows):
    # Enumerate on original numbered clauses. Each variable covers a row mask.
    occ = [sum(1<<i for i,r in enumerate(rows) if v in r)
           for v in range(len(rows))]
    @lru_cache(None)
    def visit(left):
        if not left:
            return 1
        i = (left & -left).bit_length()-1
        return sum(visit(left ^ occ[v]) for v in rows[i] if left & occ[v]==occ[v])
    return visit((1<<len(rows))-1)

def verify_shape(rows, n):
    tag, d = residual(rows, ())
    assert tag=="RESIDUAL" and not d[0]
    for kind, (L,R,tri,pairs) in components(rows,*d):
        assert kind=="component"
        g = nx.Graph(pairs.values())
        blocks = sorted(nx.connected_components(g),key=min)
        lookup = {x:i for i,b in enumerate(blocks) for x in b}
        for b in blocks:
            a = set(L)&b
            z = set(R)&b
            assert len(a)==3 and len(z)==2
            assert all(g.has_edge(x,y) for x in a for y in z)
        flat = [x for t in tri.values() for x in t]
        assert len(flat)==len(set(flat)) and set(flat)==set(L)
        assert all(len({lookup[x] for x in t})==3 for t in tri.values())
        assert len(L)-len(R)==len(blocks)
        assert pair_barrier(L,R,pairs)==("tight",())
    assert len(rows)==7*n

def physical_check(rows, expected):
    from mod3_pin_matching_checks import physical
    from mod3_restricted_weights import decode_restricted
    _,(n,w) = physical(rows, ())
    ws = list(w)
    recovered, pins = decode_restricted(n,reversed(ws))
    assert not pins
    assert Counter(map(frozenset,recovered))==Counter(map(frozenset,rows))
    tag,proof = solve(recovered,pins,cap=2)
    assert tag==expected and replay(recovered,pins,tag,proof,cap=2)
    print("physical",expected,n,flush=True)

def main():
    triples6 = tuple(combinations(range(6),3))
    stats = Counter()
    fixtures = {}
    for ts in combinations(triples6,6):
        if Counter(v for t in ts for v in t)!=dict.fromkeys(range(6),3):
            continue
        direct = sum(1 for a,b in combinations(ts,2) if not set(a)&set(b))
        rows = make_core(6,ts)
        verify_shape(rows,6)
        assert count_core(rows)==64*direct
        stats[bool(direct)]+=1
        fixtures.setdefault(bool(direct),rows)
    print("six-element regular systems",dict(sorted(stats.items())),flush=True)
    physical_check(fixtures[True],"SAT")
    physical_check(fixtures[False],"UNSAT")

if __name__=="__main__":
    main()
