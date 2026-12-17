"""Small independent matching, permutation, and exact-cover audit."""
from collections import Counter
from itertools import combinations, permutations
from random import Random

from mod3_pin_matroid_degree_two_checks import exact
from mod3_pin_matroid_planar import matrix, solve


def check_minors(right, neighbors, a, counts):
    for k in range(1, min(right, len(neighbors))+1):
        for rows in combinations(range(right), k):
            for cols in combinations(range(len(neighbors)), k):
                terms = []
                found = False
                for p in permutations(cols):
                    if not all(r in neighbors[l] for r,l in zip(rows,p)):
                        continue
                    found = True
                    value = 1
                    for r,l in zip(rows,p):
                        value *= a[r][l]
                    parity = sum(p[i]>p[j] for i,j in combinations(range(k),2))%2
                    terms.append((value, -1 if parity else 1))
                assert (sum(v*s for v,s in terms)!=0)==found
                if found:
                    assert sum(v==min(w for w,_ in terms) for v,_ in terms)==1
                counts["minors"] += 1
                counts["multi"] += len(terms)>1


def main():
    counts = Counter()
    rng = Random(17002)
    for mask in range(4096):
        ns = [tuple(r for r in range(3) if mask>>(3*l+r)&1) for l in range(4)]
        _,a = matrix(3,ns)
        if a is None:
            counts["nonplanar"] += 1
            continue
        counts["planar"] += 1
        check_minors(3,ns,a,counts)
        extra = ns+[(),()]
        triples = [t for t in combinations(range(6),3) if rng.randrange(8)==0]
        status,w = solve(3,extra,triples)
        assert status in ("SAT","UNSAT")
        assert (status=="SAT")==exact(3,extra,triples)
        if w is not None:
            ids,pairs = w
            cover=tuple(l for t in ids for l in triples[t])+pairs
            assert len(cover)==6 and set(cover)==set(range(6))
            assert all(r in extra[l] for r,l in enumerate(pairs))
        counts[status] += 1
    # Cubical pair graph: planar, degree three, and not a cactus.
    cube = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
    _,a = matrix(4,cube)
    assert a is not None
    check_minors(4,cube,a,counts)
    assert solve(4,cube,[])[0]=="SAT"
    assert matrix(3,[(0,1,2)]*3)[1] is None
    print(sorted(counts.items()))


def compiled_cube():
    from mod3_pin_deficit import components, cubic, replay
    from mod3_pin_matching import residual
    from mod3_pin_matching_checks import physical
    from mod3_restricted_weights import decode_restricted

    support = [(0,1,2),(0,1,3),(0,2,3),(1,2,3)]
    edge = {(l,r):i for i,(l,r) in enumerate(
        (l,r) for l, row in enumerate(support) for r in row)}
    left = [tuple(edge[l,r] for r in adj) for l,adj in enumerate(support)]
    right = [tuple(v for (l,r),v in edge.items() if r==z) for z in range(4)]
    core=left+right+right
    assert cubic(core)
    _, (n,w) = physical(core,())
    rows,pins = decode_restricted(n,reversed(list(w)))
    tag,(facts,clauses) = residual(rows,pins)
    assert tag=="RESIDUAL"
    [(_, (L,R,tri,pair_vars))] = list(components(rows,facts,clauses))
    assert len(L)==len(R)==4 and not tri
    ri={r:i for i,r in enumerate(R)}
    adjacency={l:{} for l in L}
    for v,(l,r) in pair_vars.items():
        if l not in adjacency:
            l,r=r,l
        adjacency[l][ri[r]]=v
    assert all(len(adj)==3 for adj in adjacency.values())
    status,(tw,pw)=solve(4,[sorted(adjacency[l]) for l in L],[])
    assert status=="SAT" and not tw
    used={adjacency[L[l]][r] for r,l in enumerate(pw)}
    z=tuple(facts.get(v,int(v in used)) for v in range(len(rows)))
    assert replay(rows,pins,status,z)
    print("compiled cube",n,status,"q=0")


if __name__=="__main__":
    main()
    compiled_cube()
