"""Build full planar numerical cuts. Optional NetworkX checks reuse Note 13.
Run inside this directory with python3 lift.py [k]."""
from fractions import Fraction
from pathlib import Path
import sys
from sharp import (LEFT, RIGHT, PIN, SWAP, PROGRAM, FILTER, arithmetic, route, words)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "parity"))
from check import CROSS, SMALL, LARGE, cycle, table
from integration import check_sum, physical
import networkx as nx


def half(left, x, y, z, fixed, order=None):
    """Each path is a sequence of (column, outgoing edge choice)."""
    k = len(x)
    order = tuple(range(k)) if order is None else tuple(order)
    if sorted(order) != list(range(k)):
        raise ValueError('stage order must permute all channels')
    stages = route(left, tuple(x[i] for i in order), tuple(y[i] for i in order), z)
    assert stages is not None
    n = 0
    def put(g, ins, outs, c=0, d=0):
        nonlocal n
        mask = arithmetic(g)[c,d,tuple(ins),tuple(outs)]
        result = []
        for p, r in zip(g,outs):
            result.append([(n+t, (mask >> j & 1) if j+1 < len(p) else r)
                           for j,t in enumerate(p)])
            mask >>= len(p)-1
        n += sum(map(len,g))
        return result

    def spacer():
        data[0].extend(put(PIN,[x[0]],[x[0]])[0])
    data = [[] for _ in x]
    if not left:
        cap = put(RIGHT,[0],[z],z,0)[0]
    spacer()
    filters_in, filters_out = [None]*k, [None]*k
    for i in (range(k) if left else reversed(range(k))):
        for val, target in [(x[i], filters_in), (y[i], filters_out)]:
            target[i] = put(FILTER[val if fixed else None],[val],[val])[0]
            spacer()
    closure = put(FILTER[0],[0],[0])[0]
    spacer()
    bridges = []
    for _ in range(2):
        bridges.append(put(SWAP,[x[0],0],[0,x[0]]))
        spacer()
    regs = [[],[]]
    channels = [[] for i in x]
    # Each register starts or ends at zero. Cut there to splice the data path.
    for v, step in zip(order, stages):
        wires = [channels[v]]+regs
        for (a,b,g),(ins,outs) in zip(PROGRAM,step):
            p,q = put(g,ins,outs)
            wires[a].extend(p)
            wires[b].extend(q)
            spacer()
    if left:
        cap = put(LEFT,[z],[0],0,z)[0]
        regs[0].extend(cap)
    else:
        regs[0] = cap+regs[0]
    regs[1].extend(closure)
    for v in range(k):
        data[v] += filters_in[v]
        if v == 0:
            for (p,q), reg in zip(bridges,regs):
                data[v] += p+reg+q
        data[v] += channels[v]+filters_out[v]
    assert n == 144*k + 84
    paths = [[a for a,_ in row] for row in data]
    bits = {a:b for row in data for a,b in row}
    assert sorted(bits) == list(range(n))
    assert all(all(a%2 == j%2 for j,a in enumerate(p)) for p in paths)
    deg = [0]*n
    for p,a,b in zip(paths,x,y):
        assert bits[p[-1]] == b
        for u in p:
            deg[u] = a+bits[u]
            a = bits[u]
    carry = [0 if left else z]
    for j,w in enumerate(deg):
        d,t = divmod(w+carry[-1],2)
        assert t == j%2
        carry.append(d)
    assert carry[-1] == (z if left else 0)
    return paths, bits, carry


def planar(left,x,y,z,fixed=False,order=None):
    """Draw disjoint paths in strips and replace exact inter-layer crossings."""
    paths, bits, carry = half(left,x,y,z,fixed,order)
    n = len(bits)
    pos = {v:i+1 for i,v in enumerate(j for p in paths for j in p)}
    scale = 4*n**3+1
    # Right bank runs from its top downwards.
    pt = [(pos[i],scale*(i if left else n-1-i)+pos[i]**2) for i in range(n)]
    height = scale*(n+2)
    end = (Fraction(3 if left else 1, 2),height)
    segments = []
    for i,p in enumerate(paths):
        segments.append((i,-1,(pos[p[0]],height),pt[p[0]]))
        segments.extend((i,j,pt[u],pt[v]) for j,(u,v) in enumerate(zip(p,p[1:])))
        segments.append((i,len(p)-1,pt[p[-1]],(pos[p[-1]],height)))
    def det(a,b):
        return a[0]*b[1]-b[0]*a[1]
    def sub(a,b):
        return a[0]-b[0],a[1]-b[1]
    old, insert = [], {}
    offset = 0
    newbits = {}
    for h in range(n+1):
        if h == 0 and left:
            old.append(0)
            newbits[0] = bits[0]
            offset = 1
            continue
        if h == n and not left:
            break
        a = pt[h-1] if h else end
        b = pt[h] if h < n else end
        v = sub(b,a)
        hits = []
        for i,j,c,d in segments:
            if max(a[0],b[0]) <= c[0] or min(a[0],b[0]) >= d[0]:
                continue
            w, t = sub(d,c), sub(c,a)
            den = det(v,w)
            if den == 0:
                continue
            f, g = Fraction(det(t,w),den), Fraction(det(t,v),den)
            if 0 < f < 1 and 0 < g < 1:
                hits.append((f,g,i,j))
        assert len({f for f,_,_,_ in hits}) == len(hits)
        for _,g,i,j in sorted(hits):
            u = paths[i][j] if j >= 0 else -1
            s = bits[u] if u >= 0 else x[i]
            p = CROSS if (offset+CROSS[0]-u)%2 else CROSS[::-1]
            c = carry[h]
            word, = table((p,),h%2)[c,c,s,s]
            part = [offset+t for t in p]
            for k,r in enumerate(part):
                newbits[r] = (word >> k & 1) if k+1 < len(part) else s
            insert.setdefault((i,j),[]).append((g,part))
            offset += len(p)
        if h < n:
            old.append(offset)
            newbits[offset] = bits[h]
            offset += 1
    result = []
    for i,p in enumerate(paths):
        path = []
        for j in range(-1,len(p)):
            if j >= 0:
                path.append(old[p[j]])
            for _,part in sorted(insert.get((i,j), [])):
                path.extend(part)
        result.append(path)
    assert len(newbits) == offset
    assert (offset-n)//18 >= (len(x)-1)*(len(x)-2)
    # Independently certify the disk order with an exterior wheel.
    rim = list(range(offset,offset+2*len(paths)+1))
    ports = [u for p in result for u in [p[0],p[-1]]]
    ports.insert(1 if left else 0,offset-1 if left else 0)
    G = nx.Graph()
    G.add_edges_from(zip(range(offset-1),range(1,offset)))
    for p in result:
        G.add_edges_from(zip(p,p[1:]))
    G.add_edges_from(zip(ports,rim))
    G.add_edges_from(cycle(rim))
    G.add_edges_from((v,-1) for v in rim)
    ok, emb = nx.check_planarity(G)
    assert ok
    emb.check_structure()
    return result, newbits, emb, dict(zip(rim,ports)), (offset-n)//18


def construct(x,y,z,fixed_left=False,fixed_right=False,verify=True,
              left_order=None,right_order=None):
    l,lb,le,lr,k1 = planar(True,x,y,z,fixed_left,left_order)
    r,rb,re,rr,k2 = planar(False,y,x[1:]+x[:1],z,fixed_right,right_order)
    cut = len(lb)
    n = cut+len(rb)
    p = [u for i in range(len(x)) for u in l[i]+[cut+t for t in r[i]]]
    bits = bytearray([lb[i] for i in range(cut)]+[rb[i] for i in range(n-cut)])
    carry = check_sum(p,bits)
    assert carry[cut] == z
    # Keep each bank embedding independent of how the other bank is filled.
    # Rim ordering starts at L0in on the left, numerical on the right.
    keys_l, keys_r = list(lr),list(rr)
    remote_l = dict(zip(keys_l,[cut+rr[t] for t in keys_r[-1:]+keys_r[:-1]]))
    remote_r = dict(zip(keys_r,[lr[t] for t in keys_l[1:]+keys_l[:1]]))
    m = p.index(0)
    q = p[m:]+p[:m]
    h = q.index(n-1)
    paths = {0:(0,), n-1:(0,)}
    for seq, sign in [(q[:h+1],1),([0]+q[h:][::-1],-1)]:
        for i,v,j in zip(seq, seq[1:],seq[2:]):
            emb, remote, off = (le, remote_l,0) if v < cut else (re,remote_r,cut)
            ring = []
            for u in emb.neighbors_cw_order(v-off):
                u = remote.get(u, u+off)
                ports = [s for s,w in zip("CDAB",(v-1,v+1,i,j)) if w == u]
                ring.extend(ports if v < u else ports[::-1])
            a = ring.index("C")
            order = "".join(ring[a:]+ring[:a])
            assert sorted(order) == sorted("CDAB")
            g = LARGE if order in ("CDAB","CBAD") else SMALL
            paths[v] = g[::sign]
    N = sum(map(len,paths.values()))
    middle = sum(len(paths[i]) for i in range(cut))
    assert N%6 == 0 and middle%2 == 1
    if verify:
        physical(p,None,None,paths,[],None)
        expanded = physical(p,bits,carry,paths,[],{})
        out = []
        loc = [0]
        for i in range(n):
            loc.append(loc[-1]+len(paths[i]))
        for i in p:
            out.extend(loc[i]+j for j in paths[i])
        crossing = [i for i,j in cycle(out) if (i<middle) != (j<middle)]
        assert len(crossing) == 2*len(x)
        assert check_sum(out,expanded)[middle] == 1-z
        word = tuple(expanded[i] for i in crossing)+(1-z,)
        rotated = x[1:] + x[:1]
        expected = tuple(b for i,v in enumerate(y) for b in (v ^ (i == 0),rotated[i]))
        assert word == expected+(1-z,)
        return (len(x),n,k1,k2,middle,N,word)
    return len(x),n,k1,k2,middle,N


if __name__ == "__main__":
    k = int(sys.argv[1]) if len(sys.argv)>1 else 1
    accepted = {}
    for x,y,z in words(k):
        result = construct(x,y,z)
        print((x,y,z),result,flush=True)
        assert result[-1] not in accepted.values()
        accepted[x,y,z] = result[-1]
    assert len(accepted) == (2*4**k+1)//3
    for x,y,z in list(accepted)[:2]:
        for left,right in [(True,False),(False,True),(True,True)]:
            result = construct(x,y,z,left,right)
            assert accepted[x,y,z] == result[-1]
            print("filters",left,right,result,flush=True)
