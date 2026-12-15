"""Optional large physical checks of Note 18. Requires NetworkX.
Build the ordinary Note 13 drawing with a sweep, then recover a plane
rotation by coloring numerical chords on two pages. Emit only the two
set-bit positions of each final integer. Do not store the dense integers.
"""
from array import array
from bisect import bisect_left,insort
from collections import Counter
from random import Random
import sys
import networkx as nx

from check import positive,cubic,CROSS,SMALL,LARGE,layout
from integration import bipartite,CAP,planar
from mod3_checks import tseitin,chain
from mod3_weights import decode,extract,replay
from mod3 import discover,verify


def layout_rows(rows):
    """A placement chosen for size alone. The search does not see this order."""
    n = len(rows)
    g = nx.Graph()
    g.add_nodes_from(range(2*n))
    g.add_edges_from((i+n,j) for i,r in enumerate(rows) for j in r)
    factors = []
    for _ in range(3):
        pairs = nx.bipartite.hopcroft_karp_matching(g,top_nodes=range(n))
        g.remove_edges_from((i,pairs[i]) for i in range(n))
        factors.append({i:pairs[i]-n for i in range(n)})
    _,a,d = factors
    inv = {j:i for i,j in d.items()}
    order = []
    visited = set()
    for u in range(n):
        while u not in visited:
            visited.add(u)
            order.append(u)
            u = inv[a[u]]
    idx = {v:i for i,v in enumerate(order)}
    return ([tuple(idx[v] for v in r) for r in rows],
            [{i:s[v] for i,v in enumerate(order)} for s in factors])


def sweep(p):
    """Old selector x-positions are integers. Consecutive x-slabs are disjoint."""
    n = len(p)
    pos = {v:i for i,v in enumerate(p)}
    assert p[-1] == n-1
    at = [[] for _ in p]
    coords = [0]
    active = []
    for h in range(1,n):
        x = pos[h-1]
        for j in (x-1,x):
            if 0<=j<n-1:
                if max(p[j],p[j+1]) >= h:
                    insort(active,j)
                else:
                    active.remove(j)
        y = pos[h]
        a,b = sorted((x,y))
        # Edges incident to either numerical endpoint are excluded.
        cursor = coords[-1]+1
        for j in active[bisect_left(active,a+1):bisect_left(active,b-1)][::1 if x<y else -1]:
            at[j].append(cursor)
            cursor += 18
        coords.append(cursor)
    q = array('I')
    for j,v in enumerate(p):
        q.append(coords[v])
        for offset in at[j][::1 if j==n-1 or p[j+1]>v else -1]:
            path = CROSS if (offset+CROSS[0]-v)%2 else CROSS[::-1]
            q.extend(offset+t for t in path)
    off = coords[-1]+1
    q.extend(off+t for t in CAP)
    assert len(q)==off+12
    return q


def tiles(q):
    """Color chords, splitting shared endpoints in reverse cyclic order."""
    n = len(q)
    pos = array('I',[0])*n
    for j,v in enumerate(q):
        pos[v] = j

    def chord_ends(v):
        if v==0:
            return (0,)
        if v==n-1:
            return (v-1,)
        return ((v-1,v) if (pos[v-1]-pos[v])%n > (pos[v+1]-pos[v])%n
                else (v,v-1))

    parent = array('i',[-1])*(n-1)
    parity = bytearray(n-1)

    def root(j):
        d = 0
        while parent[j]>=0:
            d ^= parity[j]
            j = parent[j]
        return j,d

    def impose(i,j,b):
        u,x = root(i)
        v,y = root(j)
        if u == v:
            assert x^y == b
            return
        if parent[u] > parent[v]:
            u,v = v,u
        parent[u] += parent[v]
        parent[v] = u
        parity[v] = x^y^b

    pred = array('i',[-2])*(n-1)
    stack = []
    for v in q:
        for j in chord_ends(v):
            if pred[j] == -2:
                pred[j] = -1
                stack.append((j,j))
                continue
            above = None
            while stack[-1][1] != j:
                a,b = stack.pop()
                if above is not None:
                    impose(b,above[0],0)
                    pred[above[0]] = b
                    b = above[1]
                above = a,b
            a,_ = stack.pop()
            if a != j:
                stack.append((a,pred[j]))
            if above is not None:
                impose(j,above[1],1)
                stack.append(above)
    assert not stack
    side = bytearray(root(j)[1] for j in range(n-1))
    # Verify the coloring separately by checking a stack on each page.
    seen = bytearray(n-1)
    page = [[],[]]
    kind = bytearray(n)
    for v in q:
        for j in chord_ends(v):
            if seen[j]:
                assert page[side[j]].pop()==j
            else:
                seen[j] = 1
                page[side[j]].append(j)
        if v in (0,n-1):
            continue
        incoming = 0 < (pos[v]-pos[0])%n < (pos[n-1]-pos[0])%n
        prev,nxt = ('A','B') if incoming else ('B','A')
        a,b = chord_ends(v)
        def label(j):
            return 'C' if j==v-1 else 'D'
        ring = prev+''.join(label(j) for j in (a,b) if not side[j])
        ring += nxt+''.join(label(j) for j in (b,a) if side[j])
        h = ring.index('C')
        big = ring[h:]+ring[:h] in ('CDAB','CBAD')
        kind[v] = 1+int(big)+2*int(not incoming)
    assert not any(page)
    return kind


def compiled(p):
    q = sweep(p)
    kind = tiles(q)
    paths = [(0,),SMALL,LARGE,SMALL[::-1],LARGE[::-1]]
    loc = array('I',[0])
    for b in kind:
        loc.append(loc[-1]+len(paths[b]))
    def weights():
        first = prev = None
        for v in q:
            lo = loc[v]
            for j in paths[kind[v]]:
                u = lo+j
                if prev is None:
                    first = u
                else:
                    yield (u,prev)
                prev = u
        yield (first,prev)
    return loc[-1],weights()


def main(charge):
    rng = Random(123)
    f = tseitin(2,[(0,1)],[0,charge],full=False)
    rows,m = layout_rows(cubic(positive(*chain(*f,rng))))
    p = bipartite(rows,m,None)[0]
    print("degree-one test, charge",charge,"old columns",len(p),flush=True)
    n,weights = compiled(p)
    print("final columns",n,flush=True)
    # Blind boundary. No old order or source data are passed to decode.
    got = decode(n,weights)
    assert Counter(map(frozenset,got)) == Counter(map(frozenset,rows))
    proof = discover(got)
    assert verify(got,proof) == bool(charge)
    print("decoded cubic rows",len(got),"certificate",proof,flush=True)


def small():
    for n,clauses in [(0,[]),(1,[(1,),(-1,)])]:
        rows,m = layout_rows(cubic(positive(n,clauses)))
        p = bipartite(rows,m,None)[0]
        assert list(sweep(p)) == planar(p,None,None)[0]
        size,edges = compiled(p)
        # Check the physical promises independently of our choice of rotations.
        q = array("I",(v for u,v in edges))
        layout(q)
        def stream():
            # Reverse traversal and start at an unrelated vertex.
            for j in range(size-1,-1,-1):
                a,b = q[(j+41)%size],q[(j+42)%size]
                yield ((1<<a)+(1<<b)) if n == 0 else (a,b)
        proof = extract(size,stream())
        assert bool(proof) == bool(clauses)
        assert replay(size,stream(),proof or [[1,[],[],1]]) == bool(proof)
        assert extract(size,[(0,1),(1,0)]) is None
        print("small",size,"integer" if not n else "two positions",proof,flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    for arg in sys.argv[1:] or ["0","1"]:
        if arg == "--small":
            small()
        else:
            main(int(arg))
