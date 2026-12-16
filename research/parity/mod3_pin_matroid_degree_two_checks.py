"""Compare every four-column small representation and test exact decisions."""
from collections import Counter
from itertools import combinations, product
from random import Random

from mod3_pin_matroid_degree_two import echelon, matrix, solve


def exact(n, neighbors, triples):
    target = (1 << (len(neighbors)+n))-1
    sets = [sum(1 << l for l in t) for t in triples]
    sets += [(1 << l) | (1 << (len(neighbors)+r))
             for l, ns in enumerate(neighbors) for r in ns]
    memo = set()

    def rec(m):
        if m == target:
            return True
        if m in memo:
            return False
        first = (~m) & (m+1)
        if any(s & first and not s & m and rec(s | m) for s in sets):
            return True
        memo.add(m)
        return False

    return rec(0)


def matching(n, ns):
    return any(len(set(xs)) == n for xs in product(*ns))


def prism_chain(k):
    # Connect circular ladder blocks by crossed replacement of two rungs.
    edges = [tuple(6*b+i for i in e) for b in range(k)
             for e in ((0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5))]
    for b in range(k-1):
        a,c = edges[b*9+8], edges[(b+1)*9+6]
        edges[b*9+8], edges[(b+1)*9+6] = (a[0],c[1]), (a[1],c[0])
    triples = [tuple(range(3*i, 3*i+3)) for i in range(3*k)]
    return edges, triples


def main():
    allowed = [()] + [(r,) for r in range(3)] + list(combinations(range(3),2))
    minors = 0
    for ns in product(allowed, repeat=4):
        a = matrix(3, ns)
        for t in combinations(range(4),3):
            block = [[row[j] for j in t] for row in a]
            assert (len(echelon(block,3)[1]) == 3) == matching(3,[ns[i] for i in t])
            minors += 1
    rng = Random(1977)
    by = Counter()
    for q in range(4):
        for j in range(90):
            n = rng.randrange(1,5)
            L = n+3*q
            ns = [tuple(sorted(rng.sample(range(n),rng.randrange(min(2,n)+1))))
                  for _ in range(L)]
            ts = [t for t in combinations(range(L),3) if rng.random() < .08]
            if j % 3 == 0:
                ns[:n] = [(r,) for r in range(n)]
                ts += [tuple(range(i,i+3)) for i in range(n,L,3)]
            s, w = solve(n, ns, ts)
            assert (s == "SAT") == exact(n, ns, ts)
            if w:
                ids, pairs = w
                ls = tuple(l for i in ids for l in ts[i]) + pairs
                assert len(ls) == L and set(ls) == set(range(L))
                assert all(r in ns[l] for r,l in enumerate(pairs))
            by[q,s] += 1
    print(minors, "square minors", sorted(by.items()))
    for k in (1,2,3):
        ns, ts = prism_chain(k)
        assert Counter(r for n in ns for r in n) == {r:3 for r in range(6*k)}
        ans = solve(6*k, ns, ts)
        assert (ans[0] == "SAT") == exact(6*k, ns, ts)
        print(k, "q", k, "triples", len(ts), ans[0])

def compiled_demo():
    from mod3_pin_deficit import components, cubic, filter_triples, pair_barrier, replay
    from mod3_pin_matching import residual
    from mod3_pin_matching_checks import physical
    from mod3_restricted_weights import decode_restricted

    for k in (1,2):
        ns, ts = prism_chain(k)
        left = [tuple([2*l, 2*l+1]+[2*len(ns)+i for i,t in enumerate(ts) if l in t])
                for l in range(len(ns))]
        right = [tuple(2*l+ns[l].index(r) for l in range(len(ns)) if r in ns[l])
                 for r in range(6*k)]
        original = left+right+right
        assert cubic(original)
        _, (n, ws) = physical(original, ())
        rows, pins = decode_restricted(n, reversed(list(ws)))
        assert cubic(rows)
        tag, (facts, clauses) = residual(rows, pins)
        assert tag == "RESIDUAL"
        [(_, (L, R, tri, pair_vars))] = list(components(rows, facts, clauses))
        mode, barrier = pair_barrier(L, R, pair_vars)
        assert mode == "tight" and not barrier
        assert len(filter_triples(R, tri, pair_vars, barrier)) == len(tri) == 3*k
        assert len(L)-len(R) == 3*k
        ri = {r:i for i,r in enumerate(R)}
        adjacency = {l:{} for l in L}
        for v,(l,r) in pair_vars.items():
            if l not in adjacency:
                l,r = r,l
            adjacency[l][ri[r]] = v
        ti = sorted(tri)
        li = {l:i for i,l in enumerate(L)}
        status, w = solve(len(R), [sorted(adjacency[l]) for l in L],
                          [tuple(li[l] for l in tri[t]) for t in ti])
        assert status == "SAT"
        tw, pw = w
        chosen = {ti[i] for i in tw} | {adjacency[L[l]][r] for r,l in enumerate(pw)}
        z = tuple(facts.get(v,int(v in chosen)) for v in range(len(rows)))
        assert replay(rows, pins, status, z)
        print("physical", n, "q", k, "triples kept", len(tri), status)


if __name__ == "__main__":
    main()
    compiled_demo()
