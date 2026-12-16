"""Read two-bit weights. Extract Boolean tables and check modular certificates."""
import argparse
import json
from array import array
from collections import defaultdict
from itertools import product

from check import PIN, SWAP, CROSS, SMALL, LARGE
from residue import Outside, need, packets, solve, verify

CAP = (2,3,4,1,8,7,10,9,0,11,6,5)


def cycle(n,weights):
    need(n>=4 and n%2==0)
    a,b = array('q',[-1])*n,array('q',[-1])*n
    for w in weights:
        if type(w) is int:
            need(w>0 and w.bit_count()==2)
            u,v = (w&-w).bit_length()-1,w.bit_length()-1
        else:
            u,v = w
            need(type(u) is int and type(v) is int)
        need(0<=u<n and 0<=v<n and (u-v)%2 and {u,v}!={n-2,n-1})
        for x,y in [(u,v),(v,u)]:
            if a[x]<0:
                a[x]=y
            else:
                need(b[x]<0 and y!=a[x])
                b[x]=y
    need(-1 not in b)
    # Canonical orientation makes certificate names independent of input order.
    last,v = max(a[0],b[0]),0
    order = array('q')
    for i in range(n):
        need(not i or v)
        order.append(v)
        last,v = v,a[v] if b[v]==last else b[v]
    need(not v)
    return order


def untile(p,trace=None):
    """Read both bottom-to-top paths, including the tile directions."""
    n = len(p)
    h = p.index(n-1)
    def read(seq):
        low = []
        i = 0
        while i<len(seq):
            for path in (SMALL,LARGE):
                s = seq[i]-path[0]
                if s>=1 and s%2 and s+len(path)<n and i+len(path)<=len(seq) and all(
                        seq[i+j]==s+u for j,u in enumerate(path)):
                    low.append((s,len(path)))
                    i += len(path)
                    break
            else:
                raise Outside("no directed tiling")
        return low
    A,B = read(p[1:h]),read(p[:h:-1])
    starts = {0:0}
    cursor = 1
    for i,(s,l) in enumerate(sorted(A+B),1):
        need(cursor==s)
        starts[s]=i
        cursor += l
    need(cursor==n-1)
    m = len(A)+len(B)+2
    q = [0]+[starts[s] for s,_ in A]+[m-1]+[starts[s] for s,_ in reversed(B)]
    check_cycle(q)
    if trace is not None:
        trace["tiles"]=sorted(A+B),len(A)
    return q


def check_cycle(q):
    n = len(q)
    need(n>=4 and n%2==0 and sorted(q)==list(range(n)))
    need(all((v-q[i-1])%2 for i,v in enumerate(q)))


def matcher(p):
    n = len(p)
    pos = [0]*n
    for i,v in enumerate(p):
        pos[v] = i
    def has(s,paths):
        end = s+sum(map(len,paths))
        if s<0 or end>n:
            return False
        for path in paths:
            k = pos[s+path[0]]
            step = 1 if p[(k+1)%n]==s+path[1] else -1
            if (s<=p[(k-step)%n]<end or s<=p[(k+len(path)*step)%n]<end or
                    any(p[(k+i*step)%n]!=s+u for i,u in enumerate(path))):
                return False
        return True
    return has


def unwrap(p,trace=None):
    """Optional layers, each checked locally. No hypothesis on underlying cells."""
    try:
        p = untile(p,trace)
    except Outside:
        pass
    has = matcher(p)
    end = len(p)
    if has(end-12,(CAP,)):
        end -= 12
    ren = {}
    skipped = []
    i=0
    while i<end:
        if i+18<=end and has(i,(CROSS,)):
            skipped.append((i,CROSS))
            i+=18
        else:
            ren[i]=len(ren)
            i+=1
    q = [ren[v] for v in p if v in ren]
    check_cycle(q)
    if trace is not None:
        if end<len(p):
            skipped.append((end,CAP))
        trace["unwrap"]=p,skipped,ren,q
    return q


def cells(p):
    has = matcher(p)
    cursor = i = 0
    while i<len(p):
        if has(i,(PIN,)) or has(i,SWAP):
            if i>cursor:
                yield cursor,i
            yield i,i+12
            cursor = i = i+12
        else:
            i += 2
    if cursor<len(p):
        yield cursor,len(p)


def inside_budget(count,n):
    need(count <= (n**4).bit_length()-1,"table budget exceeded")


def table(edges,lo,hi,n,trace=None):
    """Exact zero-carry support via local place values, no preset row types."""
    inside_budget(hi-lo,n)
    weights = defaultdict(int)
    for v in range(lo,hi):
        for e in edges[v]:
            weights[e] += 1<<(v-lo)
    internal = sorted(e for e,w in weights.items() if w.bit_count()==2)
    scope = sorted(set(weights)-set(internal))
    inside_budget(len(internal)+len(scope),n)
    def sums(ids):
        vals = [0]
        for e in ids:
            vals += [w+weights[e] for w in vals]
        return vals
    target = 2*((1<<(hi-lo))-1)//3
    possible = {v:i for i,v in enumerate(sums(internal))}
    if trace is not None:
        trace.setdefault("cells",[]).append((weights,internal,target,possible,scope))
    return scope,[tuple(mask>>i&1 for i in range(len(scope)))
                  for mask,w in enumerate(sums(scope)) if target-w in possible]


def aliases(tables,trace=None):
    # Equal columns of local truth tables are equal bits in every solution.
    parent = {}
    def rep(x):
        parent.setdefault(x,x)
        while parent[x]!=x:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    for ids,rows in tables:
        if not rows:
            return [([],[])]
        index = {}
        for v,c in zip(ids,zip(*rows)):
            u=index.setdefault(c,v)
            a,b=sorted((rep(u),rep(v)))
            parent[b]=a
    kept = []
    for ids,rows in tables:
        r = [rep(x) for x in ids]
        scope=sorted(set(r))
        out=set()
        for row in rows:
            z = dict(zip(r,row))
            if all(z[x]==b for x,b in zip(r,row)):
                out.add(tuple(z[x] for x in scope))
        if len(out)<1<<len(scope):
            kept.append((scope,sorted(out)))
    if trace is not None:
        trace["alias"]={x:rep(x) for x in parent}
    return kept


def clusters(tables,n,trace=None):
    """Join on private wires, project them, retain all high-use signals."""
    use = defaultdict(list)
    for j,(ids,_) in enumerate(tables):
        for v in ids:
            use[v].append(j)
    done=set()
    for j in range(len(tables)):
        if j in done:
            continue
        todo=[j]
        local=set()
        rel=[]
        while todo:
            k=todo.pop()
            if k in done:
                continue
            done.add(k)
            ids,rows=tables[k]
            local.update(ids)
            for v in ids:
                if len(use[v])==2:
                    todo.extend(use[v])
            rel.append((ids,rows))
        inside_budget(len(local),n)
        outer=sorted(v for v in local if len(use[v])>2)
        if trace is None:
            # Forget each private signal at its last use. All remaining
            # constraints see exactly the displayed boundary assignment.
            ids0=[]
            remaining={v:len(use[v]) for v in local}
            live={()}
            for ids,rows in rel:
                for v in ids:
                    remaining[v]-=1
                keep=sorted(v for v in set(ids0)|set(ids)
                            if remaining[v] or len(use[v])>2)
                update=set()
                for previous in live:
                    d=dict(zip(ids0,previous))
                    for r in rows:
                        if all(v not in d or d[v]==t for v,t in zip(ids,r)):
                            a=d|dict(zip(ids,r))
                            update.add(tuple(a[v] for v in keep))
                ids0,live=keep,update
            need(ids0==outer)
            yield outer,sorted(live)
            continue
        joint=[{}]
        for ids,rows in rel:
            joint=[a|dict(zip(ids,r)) for a in joint for r in rows
                   if all(v not in a or a[v]==b for v,b in zip(ids,r))]
        choices={tuple(a[v] for v in outer):a for a in joint}
        if trace is not None:
            trace.setdefault("clusters",[]).append((outer,choices))
        yield outer,sorted(choices)


def read(n,weights,trace=None):
    p = unwrap(cycle(n,weights),trace)
    edges = [[] for _ in p]
    for i,v in enumerate(p):
        w=p[i-1]
        e=min(v,w)*len(p)+max(v,w)
        edges[v].append(e)
        edges[w].append(e)
    raw=[table(edges,l,h,n,trace) for l,h in cells(p)]
    kept=aliases(raw,trace)
    from residue_stars import E,entrance
    if kept and all(len(s)==3 and r==E for s,r in kept):
        return entrance([s for s,r in kept],n)
    return packets(list(clusters(kept,n,trace)))


def run(n,weights,proof=None,*,defect=False):
    try:
        _,dom,factors = read(n,weights)
        if proof is not None:
            return verify(dom,factors,proof)
        ans=solve(dom,factors,defect)
        need(verify(dom,factors,ans),"internal verification failure")
        return ans
    except (Outside,ValueError,TypeError,OverflowError):
        return False if proof is not None else ["UNKNOWN"]


def parse(lines):
    for line in lines:
        fields=line.split()
        if len(fields)==1:
            yield int(fields[0],0)
        else:
            yield tuple(map(int,fields))


if __name__ == "__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("input")
    ap.add_argument("--verify")
    ap.add_argument("--defect",action="store_true",help="also enumerate a small residual fiber")
    args=ap.parse_args()
    with open(args.input,encoding="ascii") as f:
        n=int(next(f))
        if args.verify:
            with open(args.verify,encoding="ascii") as inp:
                proof=json.load(inp)
            ok=proof is not None and run(n,parse(f),proof)
            print("VALID" if ok else "REJECTED")
            raise SystemExit(0 if ok else 1)
        result=run(n,parse(f),defect=args.defect)
        print(json.dumps(result,separators=(',',':')))
        raise SystemExit(int(result[0]=="UNKNOWN"))
