"""Cactus matrix audit and physically compiled branching trees."""
from collections import Counter
from itertools import combinations, permutations
from random import Random

from mod3_pin_matroid_degree_two import echelon
from mod3_pin_matroid_degree_two_checks import exact,matching
from mod3_pin_matroid_cactus import matrix,solve


def exhaustive():
    graphs=minors=multi=0
    random=Random(17024)
    coverage=Counter()
    for mask in range(1<<12):
        ns=[tuple(r for r in range(3) if mask>>(3*l+r)&1) for l in range(4)]
        _,a=matrix(3,ns)
        if a is None:continue
        graphs+=1
        for t in combinations(range(4),3):
            block=[[row[l] for l in t] for row in a]
            assert (len(echelon(block,3)[1])==3)==matching(3,[ns[l] for l in t])
            terms=[]
            for p in permutations(range(3)):
                x=block[0][p[0]]*block[1][p[1]]*block[2][p[2]]
                if x:
                    inversions=sum(p[i]>p[j] for i,j in combinations(range(3),2))
                    terms.append(x*(-1)**inversions)
            assert abs(sum(terms))==len(terms)
            multi+=len(terms)>1
            minors+=1
        extended=ns+[tuple(r for r in range(3) if not mask and r==0),()]
        triples=[t for t in combinations(range(6),3) if random.randrange(8)==0]
        status,w=solve(3,extended,triples)
        assert (status=="SAT")==exact(3,extended,triples)
        if w:
            ids,pairs=w
            cover=tuple(l for t in ids for l in triples[t])+pairs
            assert len(cover)==6 and set(cover)==set(range(6))
            assert all(r in extended[l] for r,l in enumerate(pairs))
        coverage[status]+=1
    # Figure-eight: two squares that share only one right vertex.
    ns=[(0,1),(0,1),(0,2),(0,2)]
    compatible,a=matrix(3,ns)
    assert a is not None and sum(x==-1 for row in a for x in row)==2
    assert matrix(2,[(0,1)]*3)[1] is None
    print("graphs",graphs,"minors",minors,"with multiple matchings",multi,"decisions",sorted(coverage.items()))


def tree(k):
    b=3*k-1
    R=2*b+1
    ns=[(i,i+1,b+1+i) for i in range(b)]
    selected=set(range(b)) # match each such left to its own third right neighbor
    for r in range(R):
        degree=sum(r in adj for adj in ns)
        if r<=b:selected.add(len(ns))
        ns.extend([(r,)]*(3-degree))
    free=sorted(set(range(len(ns)))-selected)
    assert len(free)==6*k
    triples=[tuple(free[i:i+3]) for i in range(0,len(free),3)]
    fill=[l for l,adj in enumerate(ns)
          for _ in range(3-len(adj)-int(l in free))]
    m=len(fill)//3
    assert m>=2 and len(fill)==3*m
    triples.extend(tuple(fill[i::m]) for i in range(m))
    assert all(len(t)==len(set(t))==3 for t in triples)
    assert solve(R,ns,triples,q_cap=2*k)[0]=="SAT"
    ev={(l,r):i for i,(l,r) in enumerate((l,r) for l,row in enumerate(ns) for r in row)}
    left=[tuple([ev[l,r] for r in adj]+[len(ev)+i for i,t in enumerate(triples) if l in t])
          for l,adj in enumerate(ns)]
    right=[tuple(v for (l,r),v in ev.items() if r==z) for z in range(R)]
    return left+right+right


def physical_demo():
    from mod3_pin_deficit import components,cubic,replay
    from mod3_pin_matching import residual
    from mod3_pin_matching_checks import physical
    from mod3_restricted_weights import decode_restricted
    for k in (1,2):
        rows=tree(k)
        assert cubic(rows)
        if k==2:continue # parameter growth control, not a physical benchmark
        _, (n,w)=physical(rows,())
        rows,pins=decode_restricted(n,reversed(list(w)))
        tag,(facts,clauses)=residual(rows,pins)
        assert tag=="RESIDUAL"
        [(_, (L,R,tri,pair_vars))]=list(components(rows,facts,clauses))
        ri={r:i for i,r in enumerate(R)}
        adjacency={l:{} for l in L}
        for v,(l,r) in pair_vars.items():
            if l not in adjacency:l,r=r,l
            adjacency[l][ri[r]]=v
        assert sum(len(a)==3 for a in adjacency.values())==3*k-1
        ti=sorted(tri)
        li={l:i for i,l in enumerate(L)}
        status,(tw,pw)=solve(len(R),[sorted(adjacency[l]) for l in L],
                             [tuple(li[l] for l in tri[t]) for t in ti])
        assert status=="SAT"
        used={ti[i] for i in tw}|{adjacency[L[l]][r] for r,l in enumerate(pw)}
        z=tuple(facts.get(v,int(v in used)) for v in range(len(rows)))
        assert replay(rows,pins,status,z)
        print("physical",n,status,"degree-three columns",3*k-1)


if __name__=="__main__":
    exhaustive()
    physical_demo()
