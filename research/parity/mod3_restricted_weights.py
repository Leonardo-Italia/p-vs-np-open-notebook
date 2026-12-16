"""Decode carry pins inside the core, Note 10 pins and Note 10 swaps."""
from bisect import bisect_right
from functools import lru_cache
from itertools import product
from check import PIN, SWAP, table
from mod3 import need
from mod3_pinned_weights import strip
from mod3_weights import untile, erase, read_weights, unwire

@lru_cache(None)
def profiles(paths):
    n=sum(map(len,paths))
    inner=[(u,v) for p in paths for u,v in zip(p,p[1:])]
    terminals=[v for p in paths for v in (p[0],p[-1])]
    out={}
    for (c,d,*ports),words in table(paths).items():
        need(c==d==0 and len(words)==1)
        local=[0]*n
        for u,b in zip(terminals,ports):
            local[u]+=b
        for h,(u,v) in enumerate(inner):
            if words[0]>>h&1:
                local[u]+=1;local[v]+=1
        trace=[0]
        for j,s in enumerate(local):
            x=s+trace[-1]
            need((x&1)==(j&1))
            trace.append(x>>1)
        need(trace[-1]==0)
        out[tuple(ports[::2])]=tuple(trace)
    need(len(out)==1<<len(paths))
    return out

def decode_restricted(n,weights):
    """Return (exact-one rows, sorted (scope, allowed mask) restrictions).
    Scopes have size zero or one; allowed mask bit x permits assignment x.
    """
    g,at=strip(erase(untile(read_weights(n,weights))))
    rows=unwire(g)  # independently enforce the original block grammar
    blocks=[];sites={};mate={};cores=[]
    i=0
    while i<g.n:
        p=(PIN,) if g.has(i,(PIN,)) else SWAP if g.has(i,SWAP) else ()
        blocks.append((i,p))
        if not p:
            cores.append(i);i+=2;continue
        pairs=[(p[j][0],p[-1-j][-1]) for j in range(len(p))]
        for a,b in pairs:
            a+=i;b+=i
            mate[a]=b;mate[b]=a;sites[a]=sites[b]=i
        i+=12
    var={q:v for v,q in enumerate(cores)}
    ports={}
    for v,row in zip(cores,rows):
        for start,w in zip((g.a[v+1],g.b[v+1]),row[1:]):
            x=start
            while x in mate:
                y=mate[x]
                need(x not in ports and y not in ports)
                ports[x]=ports[y]=w
                p=sites[y]
                x=g.outside(y,p,p+12)
            need(var.get(x)==w)
    need(len(ports)==len(mate))
    starts=[i for i,_ in blocks]
    startset=set(starts)
    restrictions={}
    for j,b in at:
        if j==g.n or j in startset:
            scope,mask=(),int(b==0)
        else:
            i,paths=blocks[bisect_right(starts,j)-1]
            if not paths:
                need(j==i+1)
                scope,mask=(var[i],),1<<b
            else:
                role=[ports[i+p[0]] for p in paths]
                candidates=profiles(paths)
                step=j-i
                toggles=[]
                for u in range(len(paths)):
                    for key in product((0,1),repeat=len(paths)):
                        flip=key[:u]+(1-key[u],)+key[u+1:]
                        if candidates[key][step]!=candidates[flip][step]:
                            toggles.append(u)
                            break
                need(len(toggles)<=1)
                if not toggles:
                    scope,mask=(),int(candidates[(0,)*len(paths)][step]==b)
                else:
                    u=toggles[0]
                    vals=[candidates[tuple(x if w==u else 0 for w in range(len(paths)))][step]
                          for x in (0,1)]
                    scope=(role[u],)
                    mask=next(1<<x for x in (0,1) if vals[x]==b)
        full=(1<<(1<<len(scope)))-1
        restrictions[scope]=restrictions.get(scope,full)&mask
    return rows,tuple(sorted((s,b) for s,b in restrictions.items()
                             if b!=(1<<(1<<len(s)))-1))
