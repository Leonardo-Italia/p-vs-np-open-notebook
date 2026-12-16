"""Decode the shared-matching compiler with pins at matched core carries."""
from array import array
from check import PIN, SWAP
from mod3 import need
from mod3_weights import CAP, Graph, read_weights, untile, erase, unwire

PIN_ONE=(2,7,8,1,0,11,4,5,10,9,6,3)

def strip(g):
    where = array('q',[-1])*g.n
    constraints = []
    i = n = 0
    while i<g.n:
        if g.has(i,(CAP,)) or g.has(i,(PIN_ONE,)):
            c=int(g.has(i,(PIN_ONE,)))
            constraints.append((n,c^(n&1)))
            i+=12
        else:
            where[i]=n
            i+=1
            n+=1
    h=Graph(n)
    first=prev=None
    for v in g.walk():
        j=where[v]
        if j<0:continue
        if prev is None:first=j
        else:h.edge(prev,j)
        prev=j
    need(first is not None)
    h.edge(prev,first)
    for _ in h.walk(): pass
    return h,constraints

def decode_pinned(n,weights):
    """Return (cubic exact-one clauses, sorted (variable, bit) pins).
    Opposite pins are retained as contradictory units. Unhandled gaps are UNKNOWN.
    """
    g,at=strip(erase(untile(read_weights(n,weights))))
    rows=unwire(g)
    i=0
    core=[]
    while i<g.n:
        if g.has(i,(PIN,)) or g.has(i,SWAP):
            i+=12
        else:
            core.append(i+1)
            i+=2
    need(len(core)==len(rows))
    by={p:v for v,p in enumerate(core)}
    need(all(p in by for p,_ in at),"pin not on a matched core carry")
    return rows,tuple(sorted({(by[p],b) for p,b in at}))
