"""Signed cycle controls and optional sparse physical weight round trips."""
from check import cubic, positive
from mod3 import discover, verify, propagator
from mod3_probe import refute_one_bit
from random import Random
from itertools import product

def fixture(n, seed):
    vars=list(range(1,n+1))
    rng=Random(seed)
    rng.shuffle(vars)
    sign=[rng.choice([-1,1])*v for v in vars]
    clauses=[edge for a,b in zip(sign,sign[1:]+sign[:1]) for edge in ((a,b),(-a,-b))]
    rng.shuffle(clauses)
    return clauses

def cubic_controls():
    for n in range(3,8):
        for seed in range(12):
            clauses=fixture(n,seed)
            sat=sum(all(any(x[abs(v)-1]==(v>0) for v in c) for c in clauses)
                    for x in product((0,1), repeat=n))
            assert sat==(0 if n%2 else 2)
            rows=cubic(positive(n,clauses))
            assert discover(rows) is None
            p=refute_one_bit(rows)
            assert bool(p)==(not sat),(n,seed)
            if sat:
                assert not verify(rows,[[1,[min(propagator(rows)[1])],[0],1]])
        print(n,len(rows),sat,bool(p),flush=True)


def physical_control(n):
    from mod3_physical import compiled, layout_rows, bipartite, layout
    from mod3_weights import decode,replay
    from mod3 import discover, propagator
    from check import cubic, positive
    from collections import Counter
    from mod3_probe import extract_one_bit
    from array import array
    rows,m=layout_rows(cubic(positive(n,fixture(n,5))))
    p=bipartite(rows,m,None)[0]
    print('inner',n,len(rows),len(p),flush=True)
    size,edges=compiled(p)
    print('final',size,flush=True)
    # Physical input remains a stream of unordered sparse weight bit pairs.
    q=array('I',(u for u,v in edges))
    assert len(q)==size
    layout(q)
    def stream():
        for k in range(size-1,-1,-1):
            a,b=q[(k+37)%size],q[(k+38)%size]
            yield b,a
    got=decode(size,stream())
    assert Counter(map(frozenset,got))==Counter(map(frozenset,rows))
    assert discover(got) is None
    cert=extract_one_bit(size,stream())
    assert bool(cert)==(n%2==1)
    assert replay(size,stream(),cert or [[1,[min(propagator(got)[1])],[0],1]])==bool(cert)
    print('verified',n,len(got),size,cert,flush=True)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--physical", type=int, nargs="*", choices=(3, 4), default=[])
    args = parser.parse_args()
    cubic_controls()
    for n in args.physical:
        physical_control(n)
