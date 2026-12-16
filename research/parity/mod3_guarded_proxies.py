"""Find a five-row affine refutation of the two-selector family."""
from collections import defaultdict
from mod3 import Unknown, project, propagator, signed, verify

def discover_proxies(rows):
    try:
        clauses=project(signed(rows))
        if not clauses or any(len(c)!=4 for c in clauses):
            return None
        guards=sorted(set.intersection(*[{v for v,_ in c} for c in clauses]))
        if len(guards)!=2:
            return None
        private=defaultdict(set)
        for c in clauses:
            d=dict(c)
            active_word=sum((1-d[g])<<i for i,g in enumerate(guards))
            private[active_word].update(d.keys()-set(guards))
        if set(private)!=set(range(4)) or sum(map(len,private.values()))!=len(set.union(*private.values())):
            return None
        conflicts,names=propagator(rows)
        if conflicts(guards,15):
            return None
        aux=sorted(names-set(guards)-set.union(*private.values()))
        markers=[];local=[]
        for j in range(4):
            pair=next(((u,v) for u in aux
                        if u not in markers and conflicts([*guards,u],(15^(1<<j))<<4 | (1<<j))
                        for v in sorted(private[j]) if conflicts([u,v],10)),None)
            if pair is None:
                return None
            u,v=pair
            markers.append(u)
            local.append([2,[u,v],[1,0],0])
        proof=[[1,guards+markers,[0,0,1,1,1,1],1]]+local
        return proof if verify(rows,proof) else None
    except (Unknown,ValueError,TypeError,KeyError):
        return None

def replay(n,weights,proof):
    from mod3_weights import decode
    try:
        return verify(decode(n,weights),proof)
    except (Unknown,ValueError,TypeError,KeyError):
        return False
