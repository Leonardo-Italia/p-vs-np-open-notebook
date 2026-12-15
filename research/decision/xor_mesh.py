"""Note 15. Local arithmetic, disk certificates and balanced projections.
Run with assertions on. No third-party dependencies. The local solver here
uses a Gray walk over integer subsets and does not call the bank solver.
"""
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
from sharp import PROGRAM

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "parity"))
from check import CROSS, SMALL, LARGE

if not __debug__:
    raise RuntimeError("enable assertions")
BITS = (0, 1)
TEST = tuple(tuple(t for i in p for t in (2*i,2*i+1))
             for p in ((0,3,6,5,4,2,1), (0,6,2,5,4,3,1)))


@lru_cache(None)
def solve(path, phase):
    n = len(path)
    assert sorted(path) == list(range(n))
    target = sum((phase ^ (j % 2)) << j for j in range(n))
    weights = [(1<<u)+(1<<v) for u,v in zip(path,path[1:])]
    by_sum = {}
    for c,d,a,b in product(BITS, repeat=4):
        need = target+(d<<n)-c-(a<<path[0])-(b<<path[-1])
        by_sum.setdefault(need, []).append((c,d,a,b))
    value = 0
    ans = {}
    for j in range(1<<len(weights)):
        mask = j ^ (j>>1)
        if j:
            h = (j & -j).bit_length()-1
            value += weights[h] if mask >> h & 1 else -weights[h]
        for key in by_sum.get(value, ()):
            assert key not in ans
            ans[key] = mask
    return ans


def trace(path, phase, key):
    c,d,a,b = key
    mask = solve(path,phase)[key]
    u,v = {path[0]:a}, {path[-1]:b}
    for j,(x,y) in enumerate(zip(path,path[1:])):
        v[x] = u[y] = mask >> j & 1
    values = []
    for i in range(len(path)):
        r,t = divmod(c+u[i]+v[i],2)
        assert t == (phase ^ (i%2))
        values.append((c,r,u[i],v[i]))
        c = r
    assert c == d
    return values


def stage_rows():
    # All masks list path edges of the first path, then of the second.
    for bit, masks, steps in [
            (0,(6,1,833,13,248),((1,0),(1,1),(1,0),(1,0),(0,0))),
            (1,(1,1,647,13,13),((1,1),(1,1),(1,1),(1,0),(1,0)))]:
        s = [bit,0,0]
        for h,((i,j,g),word,outputs) in enumerate(zip(PROGRAM,masks,steps)):
            deg = [0]*sum(map(len,g))
            for p,channel,end in zip(g,(i,j),outputs):
                deg[p[0]] += s[channel]
                deg[p[-1]] += end
                for a,b in zip(p,p[1:]):
                    deg[a] += word & 1
                    deg[b] += word & 1
                    word >>= 1
                s[channel] = end
            assert not word
            carries = [0]
            for t,n in enumerate(deg):
                c,r = divmod(carries[-1]+n,2)
                assert r == t%2
                carries.append(c)
            assert not carries[-1]
            if h == 0:
                assert 2 in g[0] and 3 in g[1]
                assert carries[3] == 1-bit
        assert s == [bit,0,0]


def face_check(path, ports, rot):
    n = len(path)
    rim = tuple(range(n,n+4))
    E = (list(zip(range(n-1),range(1,n))) + list(zip(path,path[1:]))
         + list(zip(rim,rim[1:]+rim[:1])) + list(zip(rim,ports))
         + [(t,n+4) for t in rim])
    arcs = {(x,y) for u,v in E for x,y in ((u,v),(v,u))}
    assert len(rot) == n+5 and all(len(r) == len(set(r)) for r in rot)
    assert arcs == {(i,j) for i,r in enumerate(rot) for j in r}
    edges = len(arcs)//2
    faces = 0
    while arcs:
        start = x,y = next(iter(arcs))
        while True:
            arcs.remove((x,y))
            x,y = y,rot[y][rot[y].index(x)-1]
            if (x,y) == start:
                break
        faces += 1
    assert len(rot)-edges+faces == 2


def tests():
    # Both four-port orders, up to reflection, for a contracted pair.
    for b,p in enumerate(TEST):
        expected = ({(0,0,1,0):3264, (1,0,0,0):3264},
                    {(1,1,1,0):781})[b]
        assert solve(p,1) == expected
        assert p[0] == 0 and p[-1] == 3
        assert {min(i,j) for i,j in zip(p,p[1:]) if abs(i-j)==1} == set(range(0,14,2))
        for rev in BITS:
            x,y = (17,16) if rev else (16,17)
            rot = ((((1,15,14) if rev else (1,14,15)),) +
                   (((0,2,12),(1,3,7),(2,x,4),(3,13,5),(4,10,6),
                     (5,9,7),(6,8,2),(7,9,11),(8,6,10),(9,5,11),
                     (10,12,8),(11,13,1),(12,4,y)) if b else
                    ((0,2,6),(1,3,5),(2,x,4),(3,9,5),(4,6,2),
                     (5,7,1),(6,8,12),(7,9,11),(8,4,10),(9,13,11),
                     (10,12,8),(11,13,7),(12,10,y))) +
                   (((15,18,17,0),(16,18,14,0),(13,17,18,15),(14,18,16,3),
                     (17,14,15,16)) if rev else
                    ((17,18,15,0),(14,18,16,0),(15,18,17,3),(13,16,18,14),
                     (16,15,14,17))))
            face_check(p,(0,0,13,3) if rev else (0,0,3,13),rot)


ROT = ((1,11,13,18),(0,21,2),(1,3),(2,4),(3,5,11),(4,16,6,10),
       (5,7,9),(6,8),(7,15,9),(8,10,6),(9,11,5),(10,12,0,4),
       (11,15,13),(12,14,0),(13,15,17,19),(14,12,8,16),(15,5,17),
       (16,20,14),(19,22,21,0),(20,22,18,14),(17,21,22,19),
       (18,22,20,1),(21,18,19,20))


def types(q):
    # Parallel arcs in opposite orders at opposite ends of a strip.
    path = (19 if q == CROSS else 21,)+q+(21 if q == CROSS else 19,)
    for i in range(18):
        j = path.index(i)
        ports = (i-1 if i else 18, i+1 if i < 17 else 20, path[j-1], path[j+1])
        ring = ''
        for w in ROT[i]:
            labels = ''.join(t for t,v in zip('CDAB',ports) if v == w)
            ring += labels if i < w else labels[::-1]
        assert sorted(ring) == sorted('CDAB')
        h = ring.index('C')
        yield int(ring[h:]+ring[:h] in ('CDAB','CBAD'))


def readings():
    face_check(CROSS, (0,14,17,1), ROT)
    for g in (SMALL,LARGE):
        for t in BITS:
            assert set(solve(g,1)) == {(c^(1-t),d^t,a^(1-t),b^t)
                    for c,d,a,b in product(BITS,repeat=4) if c+a+b == 2*d+t}
    for direction,phase in product((1,-1),BITS):
        p = CROSS[::direction]
        assert set(solve(p,phase)) == {(c,c,s,s) for c,s in product(BITS,repeat=2)}
        fixed = total = 0
        for i,kind in enumerate(types(p)):
            t = phase ^ (i%2)
            values = []
            for c,s in product(BITS,repeat=2):
                u,v,a,b = trace(p,phase,(c,c,s,s))[i]
                for big,g in enumerate((SMALL,LARGE)):
                    inner = trace(g,1,(u^(1-t),v^t,a^(1-t),b^t))
                    out = [(b,d) for _,d,_,b in inner[1::2]]
                    if big == kind:
                        values.append(out)
                    if i in (1,6):
                        read = (s^phase) if i == 1 else c^s
                        assert out[10 if big else 6] == (0,read^big)
            fixed += sum(len(set(xs)) == 1 for xs in zip(*values))
            total += len(values[0])
        assert (fixed,total) == ((63,168) if direction == 1 else (64,159))
        print(f"direction {direction}, phase {phase}: {fixed}/{total} fixed outputs")


def components(q,mask):
    roots = list(range(2*q))
    def root(i):
        while i != roots[i]:
            i = roots[i]
        return i
    while mask:
        low = mask & -mask
        i,j = divmod(low.bit_length()-1,q)
        roots[root(i)] = root(q+j)
        mask -= low
    return len({root(i) for i in range(2*q)})


def rectangles():
    for q in range(2,5):
        all_edges = (1 << (q*q))-1
        words = {sum(((x[i]^x[q+j]) << (i*q+j)) for i,j in product(range(q),repeat=2))
                 for x in product(BITS, repeat=2*q)}
        assert len(words) == 1<<(2*q-1)
        smallest = q*q
        tested = 0
        for red in range(all_edges+1):
            if not q*q <= 3*red.bit_count() <= 2*q*q:
                continue
            blue = all_edges^red
            dim = 2*q+1-components(q,red)-components(q,blue)
            assert dim >= q-1
            if q <= 3:
                # Build actual communication rows, not a rank computation.
                rows = {}
                for x in words:
                    rows.setdefault(x & red,set()).add(x & blue)
                blocks = set(map(frozenset, rows.values()))
                assert len(blocks) == 1<<dim
                assert sum(map(len,blocks)) == len(set().union(*blocks))
                for r,ys in rows.items():
                    for y in ys:
                        assert r | y in words
            else:
                assert len({x&red for x in words})*len({x&blue for x in words}) == len(words)<<dim
            tested += 1
            smallest = min(smallest,dim)
        assert smallest == q-1
        print(f"q={q}: {tested} balanced masks, minimum {1<<smallest} labels")


if __name__ == '__main__':
    stage_rows()
    tests()
    readings()
    rectangles()
