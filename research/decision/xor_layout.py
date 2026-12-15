"""Note 15. Old contacts and a second, narrow drawing. Python 3 + NetworkX."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx
from lift import half, CROSS, cycle, table
from sharp import PROGRAM, PIN


def pack(left, k):
    """New numeric order expressed as lists of old zero-based positions.
    Trailing spacers move with their blocks. Keep the selector untouched.
    """
    cells = [[] for _ in range(k)]
    pos = 0

    def put(i,n):
        nonlocal pos
        cells[i].extend(range(pos,pos+n))
        pos += n
    if not left:
        put(0,6)
    put(0,12)
    for j in range(k):
        put(j if left else k-1-j,2*(6+12))
    put(0,(6+12)+2*(12+12))
    for j in range(k):
        put(j, sum(sum(map(len,g))+12 for _,_,g in PROGRAM))
    if left:
        put(k-1,6)
    assert pos == 144*k+84
    assert max(map(len,cells)) <= 228
    return cells


def permute(left,x,y,z,fixed=False,pad=0):
    paths,bits,old = half(left,x,y,z,fixed)
    cells = pack(left,len(x))
    seq = [i for piece in cells for i in piece]
    where = {i:j for j,i in enumerate(seq)}
    assert sorted(seq) == list(range(len(seq)))
    assert all((i-v)%2 == 0 for i,v in enumerate(seq))
    assert all(old[v+1] == old[w] for v,w in zip(seq,seq[1:]))
    new = [[where[u] for u in path] for path in paths]
    carry = [old[v] for v in seq]+[old[seq[-1]+1]]
    assert (carry[0],carry[-1]) == ((0,z) if left else (z,0))
    result = {where[v]:b for v,b in bits.items()}
    sizes = list(map(len,cells))
    if pad:
        first = 0 if left else 6
        assert carry[first] == 0
        def moved(v):
            return v+12*pad if v>=first else v
        new = [[moved(v) for v in p] for p in new]
        result = {moved(v):b for v,b in result.items()}
        word, = table((PIN[0],),0)[0,0,x[0],x[0]]
        extra = []
        for j in range(pad):
            for t,u in enumerate(PIN[0]):
                v = first+12*j+u
                extra.append(v)
                result[v] = word>>t & 1 if t<11 else x[0]
        new[0] = extra+new[0]
        sizes[0] -= first
        sizes = [12+first]+[12]*(pad-1)+sizes
        # Recover the internal pin carries directly by column addition.
        deg = [0]*len(result)
        for i,path in enumerate(new):
            prev = x[i]
            for u in path:
                deg[u] = prev+result[u]
                prev = result[u]
            assert prev == y[i]
        c = [carry[0]]
        for i,a in enumerate(deg):
            d,r = divmod(c[-1]+a,2)
            c.append(d)
            assert r == i%2
        assert c[-1] == carry[-1]
        carry = c
    return new,result,carry,sizes


def drawing(left,paths,compact=None):
    """Triples (path number,edge index,segment) and numerical polylines.
    In the original layout we interchange drawing axes for this calculation.
    """
    pos = {u:j for j,u in enumerate((v for p in paths for v in p),1)}
    n = len(pos)
    scale = 4*n**3+1
    H = scale*(n+2)
    if compact:
        pts = [(j+1,scale*pos[j]+(j+1)**2) for j in range(n)]
    else:
        pts = [(scale*(j if left else n-1-j)+pos[j]**2,pos[j]) for j in range(n)]
    pieces = []
    for i,p in enumerate(paths):
        a,b = pts[p[0]],pts[p[-1]]
        if compact:
            x = Fraction(sum(compact[:len(compact)-len(paths)+i])+1)-Fraction(1,3) if i else 0
            assert x < min(u+1 for u in p)
            prefix = [(x,H),(x,a[1]),a]
            suffix = [b,(b[0],H)]
        else:
            prefix = [(H,a[1]),a]
            suffix = [b,(H,b[1])]
        pieces.extend((i,-1,u,v) for u,v in zip(prefix,prefix[1:]))
        pieces.extend((i,j,pts[u],pts[v]) for j,(u,v) in enumerate(zip(p,p[1:])))
        pieces.extend((i,len(p)-1,u,v) for u,v in zip(suffix,suffix[1:]))
    numeric = {i:[pts[i-1],pts[i]] for i in range(1,n)}
    if compact:
        if left:
            numeric[n] = [pts[-1],(n+1,pts[-1][1]),(n+1,-1),
                          (Fraction(1,2),-1),(Fraction(1,2),H)]
        else:
            numeric[0] = [(-1,H),(-1,-1),(1,-1),pts[0]]
    elif left:
        numeric[n] = [pts[-1],(H,Fraction(3,2))]
    else:
        numeric[0] = [(H,Fraction(1,2)),pts[0]]
    return pieces,numeric


def intersections(paths,pieces,numeric):
    """Strict contacts, computed by two orientation tests and integer ratios."""
    def delta(p,q):
        return q[0]-p[0],q[1]-p[1]
    def cross(p,q):
        return p[0]*q[1]-p[1]*q[0]
    # Index selector edges by all numerical unit slabs for the compact drawing.
    small = max(max(a[0],b[0]) for _,_,a,b in pieces) <= sum(map(len,paths))+2
    index = defaultdict(list)
    n = sum(map(len,paths))
    scale = 1 if small else 4*n**3+1
    for row in pieces:
        i,j,a,b = row
        for u in range(int(min(a[0],b[0])//scale),int(max(a[0],b[0])//scale)+1):
            index[u].append(row)
    for h,pts in numeric.items():
        for t,(a,b) in enumerate(zip(pts,pts[1:])):
            seen = set()
            ab = delta(a,b)
            u0 = min(a[0],b[0])//scale
            if not small and 0<h<n:
                # An old contact can lie just into the next slab.
                pool = dict.fromkeys(index[u0]+index[u0+1])
            else:
                pool = index[h] if 0<h<n else pieces
            for i,j,c,d in pool:
                if not (max(a[0],b[0]) >= min(c[0],d[0]) and max(c[0],d[0]) >= min(a[0],b[0])
                        and max(a[1],b[1]) >= min(c[1],d[1]) and max(c[1],d[1]) >= min(a[1],b[1])):
                    continue
                cd = delta(c,d)
                ac = delta(a,c)
                det = cross(ab,cd)
                if not det:
                    # Coincident straight edges are separated in a narrow strip.
                    if not cross(ac,ab):
                        assert set((a,b)) == set((c,d)) or set((a,b)) & set((c,d))
                    continue
                u = Fraction(cross(ac,cd),det)
                v = Fraction(cross(ac,ab),det)
                if 0 <= u <= 1 and 0 <= v <= 1 and (u in (0,1) or v in (0,1)):
                    assert u in (0,1) and v in (0,1)
                if 0 < u < 1 and 0 < v < 1:
                    assert u not in seen
                    seen.add(u)
                    # Use the actual segment position along a multi-piece tail.
                    r = 0
                    if small and j == -1 and c[1] == d[1]:
                        r = 1
                    yield h,t+u,i,j,r+v,a[0]+u*ab[0]


def old_contacts(left, k, order, fixed=False):
    data = (0,)*k
    paths,_,_ = half(left,data,data,0,fixed,order)
    n = sum(map(len,paths))
    gap = {}
    for j in range(1,k):
        # The first PLUS follows its entrance filter on the data path.
        v = paths[j][6]-6
        assert paths[j][8] == v+2 and v+3 in paths[0]
        gap[v+3] = j
    found = set()
    labels = Counter()
    rare = K = 0
    for h,_,i,t,_,_ in intersections(paths,*drawing(left,paths)):
        K += 1
        if left and h in gap and 1 <= i < gap[h] and t in (-1,len(paths[i])-1):
            tag = (gap[h],i,t)
            assert tag not in found
            found.add(tag)
        if i and t in (-1,5,len(paths[i])-7,len(paths[i])-1):
            labels[i,t in (-1,5)] += 1
        else:
            rare += 1
    assert not left or len(found) == (k-1)*(k-2)
    assert rare <= 40*n
    assert all(v <= 2*(n+1) for v in labels.values())
    return len(found),K,rare


def thin(left,x,y,z,fixed=False, *, build=True,pad=0):
    paths,bits,carry,sizes = permute(left,x,y,z,fixed,pad)
    n = len(bits)
    pieces,numeric = drawing(left,paths,sizes)
    by_h = defaultdict(list)
    # Record the cell of each vertex after inserting crossings.
    cells = [i for i,size in enumerate(sizes) for _ in range(size)]
    def cell(x):
        return cells[max(0,min(n-1,int(x)-1))]
    for h,f,i,j,g,xcoord in intersections(paths,pieces,numeric):
        by_h[h].append((f,i,j,g,cell(xcoord)))
    old = []
    expanded = []
    insert = defaultdict(list)
    out = {}
    for h in range(n+1):
        for _,i,j,g,where in sorted(by_h[h]):
            u = paths[i][j] if j>=0 else -1
            b = bits[u] if j>=0 else x[i]
            lo = len(expanded)
            p = CROSS if (lo+CROSS[0]-u)%2 else CROSS[::-1]
            w, = table((p,),h%2)[carry[h],carry[h],b,b]
            row = [lo+v for v in p]
            for t,v in enumerate(row):
                out[v] = (w>>t & 1) if t+1<len(p) else b
            insert[i,j].append((g,row))
            expanded.extend([where]*18)
        if h<n:
            old.append(len(expanded))
            out[len(expanded)] = bits[h]
            expanded.append(cells[h])
    pnew = []
    for i,p in enumerate(paths):
        seq = []
        for j in range(-1,len(p)):
            if j>=0:
                seq.append(old[p[j]])
            for _,row in sorted(insert[i,j]):
                seq.extend(row)
        pnew.append(seq)
    N = len(expanded)
    assert sorted(v for p in pnew for v in p) == list(range(N))
    diff = [0]*len(sizes)
    def link(a,b):
        lo,hi = sorted([a,b])
        diff[lo] += 1
        diff[hi] -= 1
    for a,b in zip(expanded,expanded[1:]):
        link(a,b)
    for i,p in enumerate(pnew):
        assert p[0]%2 == 0 and p[-1]%2 == 1
        assert all((u-v)%2 for u,v in zip(p,p[1:]))
        assert out[p[-1]] == y[i]
        link(i+pad if i else 0,expanded[p[0]])
        link(i+pad,expanded[p[-1]])
        for a,b in zip(p,p[1:]):
            link(expanded[a],expanded[b])
    width = s = 0
    for val in diff:
        s += val
        width = max(width,s)
    peak = max(Counter(expanded).values())
    assert width <= 500 and peak < 3_000_000
    stats = (N,(N-n)//18,width,peak)
    if not build:
        return stats
    rim = list(range(N,N+2*len(x)+1))
    ports = [u for p in pnew for u in (p[0],p[-1])]
    ports.insert(1 if left else 0,N-1 if left else 0)
    G = nx.Graph()
    G.add_edges_from(zip(range(N-1),range(1,N)))
    for p in pnew:
        G.add_edges_from(zip(p,p[1:]))
    G.add_edges_from(zip(ports,rim))
    G.add_edges_from(cycle(rim))
    G.add_edges_from((v,-1) for v in rim)
    ok,emb = nx.check_planarity(G)
    assert ok
    emb.check_structure()
    return pnew,out,emb,dict(zip(rim,ports)),stats


def main():
    rng = Random(1515)
    contacts = total = exceptions = 0
    for k in (2,3,4,5,6,8,10,12,16,20):
        for left in (True,False):
            for o in (list(range(k)),rng.sample(range(k),k)):
                a,b,c = old_contacts(left,k,o)
                contacts += a
                total += b
                exceptions += c
    print("old geometry: selected contacts, total crossings, exceptions",contacts,total,exceptions)
    peak_w = peak_n = 0
    for k in (1,2,3,4,5,8,16,32,64):
        zero = (0,)*k
        for left,fixed in product((True,False),repeat=2):
            x = (1,)+zero[1:]
            a,b = (x,zero) if left else (zero,x[1:]+x[:1])
            n,h,w,m = thin(left,a,b,1,fixed,build=False)
            peak_w,peak_n = max(peak_w,w),max(peak_n,m)
    print("thin k through 64: peak intercell wires per side, peak old cell size",peak_w,peak_n)
    for k in (2,5,12,24):
        zero = (0,)*k
        for left in (True,False):
            n,h,w,m = thin(left,zero,zero,0,build=False,pad=k*k)
            peak_w,peak_n = max(peak_w,w),max(peak_n,m)
    print("including quadratic padding through k=24",peak_w,peak_n)


if __name__ == '__main__':
    main()
