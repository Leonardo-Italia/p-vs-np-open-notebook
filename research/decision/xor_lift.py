"""End-to-end checks of Note 15, using the published final disk compiler."""
import sys
from lift import (half, planar, SMALL, LARGE, cycle, check_sum, physical)
from check import layout
from xor_mesh import TEST
from xor_layout import drawing, intersections, thin


def markers(x,order,actual):
    k = len(x)
    q = (k-1)//2
    paths,_,_ = half(True,x,x,0,False,order)
    gap = {paths[j][6]-3:j for j in range(q+1,2*q+1)}
    data = {}
    hits = sorted(intersections(paths,*drawing(True,paths)))
    assert len(hits) == actual[-1]
    for t,(h,_,i,j,_,_) in enumerate(hits):
        if h in gap and 1 <= i <= q and j == -1:
            data[gap[h],i] = (h+18*t,h%2)
    assert len(data) == q*q
    return data


def compile_banks(l,r):
    a,lb,le,lr,_ = l
    b,rb,re,rr,_ = r
    cut = len(lb)
    n = cut+len(rb)
    p = [v for i in range(len(a)) for v in a[i]+[cut+t for t in b[i]]]
    bits = bytearray([lb[i] for i in range(cut)]+[rb[i] for i in range(n-cut)])
    carry = check_sum(p,bits)
    u,v = list(lr),list(rr)
    lm = dict(zip(u,[cut+rr[t] for t in v[-1:]+v[:-1]]))
    rm = dict(zip(v,[lr[t] for t in u[1:]+u[:1]]))
    m = p.index(0)
    seq = p[m:]+p[:m]
    h = seq.index(n-1)
    paths = {0:(0,),n-1:(0,)}
    for arc,sign in [(seq[:h+1],1),([0]+seq[h:][::-1],-1)]:
        for prv,i,nxt in zip(arc,arc[1:],arc[2:]):
            emb,external,off = (le,lm,0) if i<cut else (re,rm,cut)
            ring = ''
            for w in emb.neighbors_cw_order(i-off):
                w = external.get(w,w+off)
                labels = ''.join(t for t,z in zip("CDAB",(i-1,i+1,prv,nxt)) if z == w)
                ring += labels if i<w else labels[::-1]
            j = ring.index('C')
            assert sorted(ring) == sorted("CDAB")
            g = LARGE if ring[j:]+ring[:j] in ("CDAB","CBAD") else SMALL
            paths[i] = g[::sign]
    out = physical(p,bits,carry,paths,[],{})
    loc = [0]
    for i in range(n):
        loc.append(loc[-1]+len(paths[i]))
    P = [loc[i]+j for i in p for j in paths[i]]
    layout(P)
    return P,out,loc,paths,cut,carry[cut]


def replace(P,bits,pins,valid):
    """Simultaneous test substitutions on physical common pairs."""
    n = len(P)
    start = [0,1]
    for lo in range(1,n-1,2):
        start.extend([start[-1]+1,start[-1]+(14 if lo in pins else 2)])
    assert len(start) == n
    expanded = []
    word = bytearray(n+12*len(pins))
    t = 0
    used = 0
    while t < n:
        u = P[t]
        lo = u if u%2 else u-1
        if lo not in pins:
            expanded.append(start[u])
            word[start[u]] = bits[u]
            t += 1
            continue
        assert {u,P[t+1]} == {lo,lo+1}
        d = pins[lo]
        path = TEST[d]
        mask = (3264,781)[d]
        s = 1 if u == lo else -1
        part = [start[lo]+j for j in path[::s]]
        expanded.extend(part)
        for i,v in enumerate(part[:-1]):
            word[v] = mask >> (i if s == 1 else 12-i) & 1
        word[part[-1]] = bits[P[t+1]]
        t += 2
        used += 1
    assert used == len(pins)
    layout(expanded)
    if valid:
        check_sum(expanded,word)
    return len(expanded)


def one(k,old,variant,pad=0):
    x = tuple((i+variant)%2 if i else 0 for i in range(k))
    y,z = (x,0) if old else ((0,)*k,1)
    if not old:
        x = (1,)+(0,)*(k-1)
    args = ((True,x,y,z),(False,y,x[1:]+x[:1],z))
    if old:
        order = list(range(k))[::(-1 if variant else 1)]
        l = planar(*args[0],order=order)
        r = planar(*args[1])
        points = markers(x,order,l)
    else:
        l,r = (thin(*a,fixed=bool(variant),pad=pad) for a in args)
    P,bits,loc,paths,cut,old_z = compile_banks(l,r)
    assert old_z == z and loc[cut]%2 == 1
    assert check_sum(P,bits)[loc[cut]] == 1-z
    across = tuple(bits[u] for u,v in cycle(P) if (u<loc[cut]) != (v<loc[cut]))
    assert across == tuple(t for i in range(k) for t in (y[i]^(i==0),x[(i+1)%k]))
    if not old:
        print("compact lift",k,variant,pad,len(P),l[-1],r[-1],flush=True)
        return
    pins = {}
    for (j,i),(lo,phase) in points.items():
        for v,expect in [(lo+1,x[i]^phase),(lo+6,(1-x[j])^x[i])]:
            large = len(paths[v]) == 22
            t = loc[v]+(20 if large else 12)
            assert t%2
            d = bits[t if paths[v] in (SMALL,LARGE) else t+1]
            assert d == expect^large
            if v == lo+6:
                pins[t] = d
    size = replace(P,bits,pins,True)
    if len(pins)>1:
        # Flip one entry of a code matrix. Check structural legality only.
        t = min(pins)
        pins[t] ^= 1
        assert replace(P,bits,pins,False) == size
    print("original, k, variant, columns, readouts, after tests",k,variant,len(P),
          2*len(pins),size,flush=True)


if __name__ == '__main__':
    one(2,False,0)
    one(3,False,1)
    one(5,True,0)
    if '--more' in sys.argv:
        one(5,True,1)
        one(3,False,0,pad=9)
