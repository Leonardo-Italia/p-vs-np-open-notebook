"""Weights-only front end for Note 18. Uses no compilation trace."""
import argparse
from array import array
import json
from check import SMALL, LARGE, CROSS, PIN, SWAP
from mod3 import need, Unknown, refute, verify

CAP = (2,3,4,1,8,7,10,9,0,11,6,5)


class Graph:
    def __init__(self,n):
        need(n>=4 and not n%2)
        self.n = n
        self.a = array('q',[-1])*n
        self.b = array('q',[-1])*n

    def edge(self,u,v):
        need(0<=u<self.n and 0<=v<self.n and (u-v)%2)
        for i,j in ((u,v),(v,u)):
            if self.a[i]<0:
                self.a[i] = j
            else:
                need(self.a[i]!=j and self.b[i]<0)
                self.b[i] = j

    def walk(self):
        need(-1 not in self.b)
        prev,v = self.b[0],0
        for i in range(self.n):
            need(i == 0 or v != 0)
            yield v
            prev,v = v,self.a[v] if prev==self.b[v] else self.b[v]
        need(v == 0)

    def outside(self,i,lo,hi):
        a,b = self.a[i],self.b[i]
        return a if lo<=b<hi else b

    def has(self,lo,paths):
        hi = lo+sum(map(len,paths))
        if hi>self.n:
            return False
        a,b = self.a,self.b
        for path in paths:
            u = lo+path[0]
            for i in range(1,len(path)):
                v = lo+path[i]
                if a[u]!=v and b[u]!=v:
                    return False
                u = v
            for end in (lo+path[0],u):
                if lo <= a[end] < hi and lo <= b[end] < hi:
                    return False
        return True


def read_weights(n,weights):
    g = Graph(n)
    for w in weights:
        if type(w) is int:
            need(w>0 and w.bit_count()==2)
            u,v = (w&-w).bit_length()-1,w.bit_length()-1
        else:
            need(isinstance(w,(tuple,list)) and len(w)==2)
            u,v = w
            need(type(u) is int and type(v) is int)
        need({u,v}!={n-2,n-1})
        g.edge(u,v)
    for _ in g.walk():
        pass
    return g


def untile(g):
    """Check each numerical interval and the compatibility of all phase flips."""
    starts = array('q',[0])
    ends = array('q',[0])
    i = 1
    while i < g.n-1:
        if g.has(i,(SMALL,)):
            p = SMALL
        elif g.has(i,(LARGE,)):
            p = LARGE
        else:
            raise Unknown("bad matching tile")
        starts.append(i+p[0])
        ends.append(i+p[-1])
        i += len(p)
    need(i == g.n-1)
    starts.append(i)
    ends.append(i)
    m = len(starts)
    h = Graph(m)
    ports = {x:j for j,x in enumerate(starts) if j}
    # The input port of each block is its first listed selector vertex.
    # Each output must go to an input, also on the second bottom-to-top arc.
    for v in (g.a[0],g.b[0]):
        need(v in ports)
        h.edge(0,ports[v])
    lo = 1
    for j in range(1,m-1):
        # The two templates have different endpoint differences.
        hi = lo+(16 if ends[j]-starts[j]==3 else 22)
        v = g.outside(ends[j],lo,hi)
        need(v in ports)
        h.edge(j,ports[v])
        lo = hi
    for _ in h.walk():
        pass
    return h


def erase(g):
    end = g.n-12
    need(end>18 and g.has(end,(CAP,)))
    where = array('q',[-1])*g.n
    i = n = 0
    while i<end:
        if i+18<=end and g.has(i,(CROSS,)):
            i += 18
        else:
            where[i] = n
            n += 1
            i += 1
    h = Graph(n)
    first = prev = None
    for v in g.walk():
        w = where[v]
        if w>=0:
            if prev is None:
                first = w
            else:
                h.edge(prev,w)
            prev = w
    h.edge(prev,first)
    for _ in h.walk():
        pass
    return h


def unwire(g):
    """Require core pairs separated by zero pins, then swaps and a final pin."""
    terminals = {}
    site = {}
    core = []
    i = 0
    while i<g.n:
        if g.has(i,(PIN,)):
            pairs = [(PIN[0],PIN[-1])]
        elif g.has(i,SWAP):
            p,q = SWAP
            pairs = [(p[0],q[-1]),(q[0],p[-1])]
        else:
            need(i+1<g.n and i%2 == 0 and (not core or i==core[-1]+14))
            core.append(i)
            i += 2
            continue
        for u,v in pairs:
            terminals[i+u] = i+v
            terminals[i+v] = i+u
            site[i+u] = site[i+v] = i
        i += 12
    need(core and core[0]==0 and g.has(g.n-12,(PIN,)))
    need(all(g.has(v+2,(PIN,)) for v in core[:-1]))
    need(all(g.has(u,SWAP) for u in range(core[-1]+2,g.n-12,12)))
    var = {v:t for t,v in enumerate(core)}
    used = set()
    def wire(v):
        while v in terminals:
            need(v not in used)
            w = terminals[v]
            used.update((v,w))
            lo = site[w]
            v = g.outside(w,lo,lo+12)
        need(v in var)
        return var[v]
    rows = [(i,wire(g.a[v+1]),wire(g.b[v+1])) for i,v in enumerate(core)]
    need(len(used)==len(terminals) and all(len(set(r))==3 for r in rows))
    return rows


def decode(n,weights):
    """weights may stream the integers or their two exact set-bit positions."""
    return unwire(erase(untile(read_weights(n,weights))))


def extract(n,weights):
    try:
        return refute(decode(n,weights))
    except Unknown:
        return None


def replay(n,weights,proof):
    try:
        return verify(decode(n,weights),proof)
    except Unknown:
        return False


def parse(lines):
    for line in lines:
        data = line.split()
        if len(data)==1:
            yield int(data[0],0)
        elif len(data)==2:
            yield tuple(map(int,data))
        else:
            raise Unknown("expected one weight per line")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("input", help="N, then one hex weight or two bit positions per line")
    ap.add_argument("--verify",help="JSON certificate to check instead of searching")
    args = ap.parse_args()
    try:
        with open(args.input,encoding="ascii") as f:
            n = int(next(f))
            if args.verify:
                with open(args.verify,encoding="ascii") as p:
                    good = replay(n,parse(f),json.load(p))
                print("VALID" if good else "REJECTED")
                return 0 if good else 1
            proof = extract(n,parse(f))
            if proof:
                print(json.dumps(proof,separators=(',',':')))
                return 0
    except (ValueError,StopIteration):
        pass
    print("REJECTED" if args.verify else "UNKNOWN")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
