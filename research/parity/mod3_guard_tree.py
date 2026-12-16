"""Find constant-scope F3 certificates on a modified guarded-cycle family."""
from collections import defaultdict, Counter
from mod3 import Unknown, propagator, signed, verify

def neg(x):
    return x[0],1-x[1]

def gate_index(clauses):
    gates=defaultdict(set)
    for c in clauses:
        if len(c)!=3:
            continue
        for z in c:
            a,b=sorted(neg(x) for x in c-{z})
            if len({a[0],b[0],z[0]})==3 and all(frozenset((neg(z),x)) in clauses for x in (a,b)):
                gates[a,b].add(z)
                gates[b,a].add(z)
    return gates

def row(terms,extra=None,scale=1):
    a=Counter()
    b=0
    for (v,pol),c in terms:
        a[v]+=c*(2*pol-1)
        b-=c*(1-pol)
    if extra is not None:
        a.setdefault(extra,0)
    return [scale,list(a),[x%3 for x in a.values()],b%3]

def discover_tree(rows):
    try:
        clauses=set(signed(rows))
        gates=gate_index(clauses)
        next_name=defaultdict(set)
        for p,b in gates:
            if len(gates[p,b])==len(gates.get((p,neg(b)),()))==1:
                next_name[p].add(b[0])
        candidates=defaultdict(set)
        for c in clauses:
            if len(c)==3:
                for p in c:
                    candidates[neg(p)].update(x[0] for x in c if x!=p)
        conflict,_=propagator(rows)
        for root in sorted({p[0] for p in next_name if neg(p) in next_name}):
            frontier=[(root,0),(root,1)]
            touched={root}
            proof=[]
            while True:
                names=set.intersection(*(next_name[p] for p in frontier))-touched
                if len(names)!=1:
                    break
                g=next(iter(names))
                child=[]
                for p in frontier:
                    l,r=(next(iter(gates[p,(g,b)])) for b in (0,1))
                    proof.append(row(((l,1),(r,1),(p,-1)),g))
                    child.extend((l,r))
                fresh={p[0] for p in child}
                if len(fresh)!=len(child) or fresh & (touched|{g}):
                    proof=[]
                    break
                touched|=fresh|{g}
                frontier=child
            if not proof:
                continue
            for p in frontier:
                mask=10 if p[1] else 5
                pivot=next((x for x in sorted(candidates[p]-touched) if conflict((p[0],x),mask)),None)
                if pivot is None:
                    break
                proof.append(row(((p,1),),pivot,2))
            else:
                if verify(rows,proof):
                    return proof
        return None
    except (Unknown,ValueError,TypeError,KeyError):
        return None
