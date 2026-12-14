"""Local certificates for the tight numerical cut in Note 14. Standard library."""
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")

PLUS = ((6,5,2,7,4,1), (0,3))
ZERO = ((8,3), (0,5,6,9,10,7,4,11,2,1))
MINUS = ((6,1,8,7), (4,3,0,5,2,9))
FILTER = {0: ((4,1,2,3,0,5),), 1: ((2,3,4,5,0,1),),
          None: ((0,5,2,1,4,3),)}
LEFT = ((0,5,2,3,4,1),)
RIGHT = ((2,3,0,1,4,5),)
PIN = ((2,1,4,3,6,7,10,9,8,11,0,5),)
SWAP = ((2,1,4,3,10,9), (6,7,8,11,0,5))
PROGRAM = ((0,1,PLUS), (0,2,PLUS), (0,1,ZERO), (0,2,MINUS), (0,1,MINUS))
BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
TRIPLES = tuple(product(BITS, repeat=3))


@lru_cache(None)
def arithmetic(paths):
    """Enumerate every internal subset in actual place values."""
    n = sum(map(len, paths))
    assert sorted(x for p in paths for x in p) == list(range(n))
    assert all(len(p)%2 == 0 and all(x%2 == i%2 for i,x in enumerate(p)) for p in paths)
    target = 2*((1 << n)-1)//3
    sums = [0]
    for p in paths:
        for a, b in zip(p, p[1:]):
            sums += [s+(1<<a)+(1<<b) for s in sums]
    index = {s: i for i,s in enumerate(sums)}
    table = {}
    for c,d in PAIRS:
        for l in product(BITS, repeat=len(paths)):
            for r in product(BITS, repeat=len(paths)):
                need = target+(d<<n)-c-sum((a<<p[0])+(b<<p[-1]) for a,b,p in zip(l,r,paths))
                if need in index:
                    table[c,d,l,r] = index[need]
    return table


def rows(paths):
    return {(l,r) for c,d,l,r in arithmetic(paths) if c == d == 0}


@lru_cache(None)
def triples():
    """Store one actual routing per supported pair of triples."""
    states = {(x,x): () for x in TRIPLES}
    for i,j,g in PROGRAM:
        new = {}
        for (x,s), hist in states.items():
            for u,v in sorted(rows(g)):
                if (s[i],s[j]) == u:
                    t = list(s)
                    t[i], t[j] = v
                    new[x,tuple(t)] = hist+((u,v),)
        states = new
    return states


def route(left, inputs, outputs, z):
    """The left register starts at 00 and ends at z0, right vice versa."""
    start, end = ((0,0),(z,0)) if left else ((z,0),(0,0))
    states = {start: ()}
    for a,b in zip(inputs,outputs):
        new = {}
        for s,hist in states.items():
            for t in PAIRS:
                key = ((a,)+s,(b,)+t)
                if key in triples():
                    new[t] = hist+(triples()[key],)
        states = new
    return states.get(end)


def words(k):
    for x in product(BITS, repeat=k):
        for y in product(BITS, repeat=k):
            for z in BITS:
                if (sum(x)-sum(y)-z)%3 == 0:
                    yield x,y,z


def audit():
    for g,t in [(PLUS,1),(MINUS,-1),(ZERO,0)]:
        assert rows(g) == {(x,y) for x in PAIRS for y in PAIRS if (sum(y)-sum(x)-t)%3 == 0}
    assert set(triples()) == {(x,y) for x in TRIPLES for y in TRIPLES if (sum(y)-sum(x))%3 == 0}
    for f,g in FILTER.items():
        assert rows(g) == {((x,),(x,)) for x in BITS if f is None or f == x}
    assert {(d,l,r) for c,d,l,r in arithmetic(LEFT) if not c} == {(z,(z,),(0,)) for z in BITS}
    assert {(c,l,r) for c,d,l,r in arithmetic(RIGHT) if not d} == {(z,(0,),(z,)) for z in BITS}
    assert set(arithmetic(PIN)) == {(0,0,(x,),(x,)) for x in BITS}
    assert set(arithmetic(SWAP)) == {(0,0,x,x[::-1]) for x in PAIRS}
    print("local signatures, register and five-gate composition verified")
    for k in range(1,8):
        available = set()
        for x in product(BITS, repeat=k):
            for y in product(BITS, repeat=k):
                for z in BITS:
                    l = route(True,x,y,z) is not None
                    r = route(False,y,x[1:]+x[:1],z) is not None
                    assert l == r == ((sum(x)-sum(y)-z)%3 == 0)
                    if l:
                        available.add((x,y,z))
        assert len(available) == (2*4**k+1)//3
        print(f"k={k}: {len(available)}/{2*4**k} interface words")


if __name__ == "__main__":
    audit()
