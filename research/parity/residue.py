"""Exact ternary inference on finite relations. No compiler or geometry imports."""
from collections import defaultdict
from itertools import combinations, product


class Outside(ValueError):
    pass


def need(ok, msg="unrecognized structure"):
    if not ok:
        raise Outside(msg)


def packets(tables):
    """Bundle variables by equal factor incidence. Arc consistency to a fixed point."""
    where = defaultdict(list)
    for j,(scope,_) in enumerate(tables):
        for v in scope:
            where[v].append(j)
    same = defaultdict(list)
    for v in sorted(where):
        same[tuple(where[v])].append(v)
    groups = list(map(tuple,same.values()))
    names = {v:j for j,g in enumerate(groups) for v in g}
    factors = []
    dom = [None]*len(groups)
    for scope,rows in tables:
        ids = sorted({names[v] for v in scope})
        at = [[scope.index(v) for v in groups[j]] for j in ids]
        support = {tuple(sum(row[i]<<k for k,i in enumerate(block)) for block in at)
                   for row in rows}
        factors.append((ids,support))
        for i,j in enumerate(ids):
            proj = {row[i] for row in support}
            dom[j] = proj if dom[j] is None else dom[j]&proj
    while True:
        changed = False
        for ids,rows in factors:
            bad = {r for r in rows if any(x not in dom[j] for j,x in zip(ids,r))}
            if bad:
                rows.difference_update(bad)
                changed = True
                for i,j in enumerate(ids):
                    dom[j] &= {r[i] for r in rows}
        if not changed:
            break
    return groups,[sorted(d) for d in dom],[(s,sorted(r)) for s,r in factors]


def sub(x,y,c=1):
    return tuple((a-c*b)%3 for a,b in zip(x,y))


def scale(x,c):
    return tuple(c*a%3 for a in x)


def reduce_vec(x,basis):
    for j in sorted(basis):
        if x[j]:
            x = sub(x,basis[j],x[j])
    return x


def span(rows):
    basis = {}
    for r in rows:
        x = reduce_vec(r,basis)
        if any(x):
            j = next(i for i,a in enumerate(x) if a)
            basis[j] = scale(x,x[j])
    return basis


def kernel(rows,n):
    pivot = span(rows)
    for f in range(n):
        if f in pivot:
            continue
        x = [0]*n
        x[f] = 1
        for j in sorted(pivot,reverse=True):
            x[j] = -sum(c*b for c,b in zip(x,pivot[j]))%3
        yield tuple(x)


def charges(dom,factors,scalar=False):
    """Ground at the first state. Use one trit per nonconstant packet if
    scalar is set, otherwise learn arbitrary functions on the packet states.
    """
    eqns = []
    for i,(ids,rows) in enumerate(factors):
        slots = [(j,t) for j in ids for t in (dom[j][1:2] if scalar else dom[j][1:])]
        def point(row):
            vals = dict(zip(ids,row))
            if scalar:
                return tuple(dom[j].index(vals[j]) for j,t in slots)+(1,)
            return tuple(int(vals[j]==t) for j,t in slots)+(1,)
        laws = list(kernel(map(point,rows),len(slots)+1))
        for law in laws:
            d=dict(zip(slots,law))
            if scalar:
                for j,t in slots:
                    d[j,dom[j][2]]=2*d[j,t]%3
            eqns.append((i,d,(-law[-1])%3))
        # Exact equality of Boolean support and additive tests.
        # Cardinalities are bounded by the original local cube.
        allowed = set(rows)
        for row in product(*(dom[j] for j in ids)):
            if all(sum(a*b for a,b in zip(point(row),law))%3==0 for law in laws):
                need(row in allowed,"hole in a local additive description")
    return eqns


def residual_fiber(cols,J,parts,H,rhs,k):
    """Enumerate decompositions of the target in the residual spans."""
    bases=[x for P in parts for x in P.values()]
    aug=bases+[scale(reduce_vec(rhs,H),2)]
    null=list(kernel(zip(*aug),len(aug)))
    need(len(null)==k+1)
    at=next(i for i,z in enumerate(null) if z[-1])
    v=null.pop(at)
    origin=scale(v,v[-1])
    directions=[sub(u,origin,u[-1]) for u in null]
    choices=[{reduce_vec(v,H):t for t,v in cols[j].items()} for j in J]
    for params in product(range(3),repeat=k):
        z=origin
        for u,c in zip(directions,params):
            z=sub(z,u,-c)
        values={}
        start=0
        for j,P,lookup in zip(J,parts,choices):
            b=(0,)*len(rhs)
            for w in P.values():
                b=sub(b,w,-z[start])
                start+=1
            if b not in lookup:
                break
            values[j]=lookup[b]
        else:
            return values
    return None


def contributions(dom,eqns):
    rhs = tuple(h for _,_,h in eqns)
    cols = [{t:tuple(d.get((j,t),0) for _,d,_ in eqns) for t in values}
            for j,values in enumerate(dom)]
    return rhs,cols


def project(dom,cols,rhs):
    """Remove full sumsets. Only the dimension of rhs is used here."""
    zero = (0,)*len(rhs)
    log = []
    active = set(range(len(dom)))
    H = {}
    while active:
        found = False
        for size in (1,2):
            for J in combinations(sorted(active),size):
                choices = {}
                for ts in product(*(dom[j] for j in J)):
                    v = zero
                    for j,t in zip(J,ts):
                        v = sub(v,cols[j][t],-1)
                    choices[reduce_vec(v,H)] = ts
                if 3**len(span(choices)) != len(choices):
                    continue
                log.append((J,H,choices))
                H = span([*H.values(),*choices])
                active.difference_update(J)
                found = True
                break
            if found:
                break
        if not found:
            break
    J = sorted(active)
    parts = [span(reduce_vec(v,H) for v in cols[j].values()) for j in J]
    return J,parts,H,log


def lift(rhs,cols,J,out,log):
    for j in J:
        rhs = sub(rhs,cols[j][out[j]])
    for Js,old,choices in reversed(log):
        ts = choices[reduce_vec(rhs,old)]
        for j,t in zip(Js,ts):
            out[j] = t
            rhs = sub(rhs,cols[j][t])
    need(not any(rhs))
    return "YES",out


def eliminate(dom,eqns,budget=1):
    """Each state contributes a vector of fees. Remove a group whose sumset
    is onto its linear span after quotienting out the already free directions.
    """
    rhs,cols=contributions(dom,eqns)
    # A linear separator gives a certificate, independent of Boolean rounding.
    for y in kernel((v for d in cols for v in d.values()),len(rhs)):
        c = sum(a*b for a,b in zip(y,rhs))%3
        if c:
            return "NO",scale(y,c)
    J,parts,H,log=project(dom,cols,rhs)
    bases = [v for P in parts for v in P.values()]
    k=len(bases)-len(span(bases))
    need(3**k<=budget,"dependent non-full residual packets")
    # Project rhs on the individual summands by killing the other summands.
    out = [None]*len(cols)
    if k:
        vals=residual_fiber(cols,J,parts,H,rhs,k)
        if vals is None:
            return "EXHAUSTED",k
        for j in J:
            out[j]=vals[j]
    else:
        for k,j in enumerate(J):
            other = span([*H.values(),*(v for l,P in enumerate(parts) if l!=k
                                        for v in P.values())])
            t = next((t for t,v in cols[j].items()
                      if not any(reduce_vec(sub(rhs,v),other))),None)
            if t is None:
                return "BLOCKED",j
            out[j] = t
    return lift(rhs,cols,J,out,log)


def laws(dom,factors):
    if all(len(d) in (1,3) for d in dom):
        try:
            eqns=charges(dom,factors,True)
        except Outside:
            eqns=charges(dom,factors)
    else:
        eqns=charges(dom,factors)
    return eqns


def member(dom,factors,defect=False):
    """The structural condition is independent of whether the global sum fails."""
    if any(not r for _,r in factors):
        return True
    try:
        eqns=laws(dom,factors)
        tag,_=eliminate(dom,[(i,d,0) for i,d,h in eqns],
                        1+sum(map(len,dom)) if defect else 1)
        return tag=="YES"
    except Outside:
        return False


def solve(dom,factors,defect=False):
    if any(not r for _,r in factors):
        return ["EMPTY"]
    eqns=laws(dom,factors)
    tag,data = eliminate(dom,eqns,1+sum(map(len,dom)) if defect else 1)
    if tag != "NO":
        return [tag,data]
    # Give fees for every incidence, in domain order. No basis indices needed.
    fees = [[[0]*len(dom[j]) for j in ids] for ids,_ in factors]
    for c,(i,d,_) in zip(data,eqns):
        if c:
            for group,j in zip(fees[i],factors[i][0]):
                for u,t in enumerate(dom[j]):
                    group[u] = (group[u]+c*d.get((j,t),0))%3
    return ["NO",fees]


def verify(dom,factors,proof):
    """The NO test checks only local constant sums and cancellation at every
    state, without trusting the additive recognition or a linear solver.
    """
    try:
        if proof == ["EMPTY"]:
            return any(not r for _,r in factors)
        tag,data = proof
        if tag == "YES":
            return (len(data)==len(dom) and
                    all(type(x) is int and x in d for x,d in zip(data,dom)) and
                    all(tuple(data[j] for j in ids) in r for ids,r in factors))
        if tag == "BLOCKED":
            return solve(dom,factors)==proof
        if tag == "EXHAUSTED":
            return type(data) is int and solve(dom,factors,True)==proof
        if tag!="NO" or len(data)!=len(factors):
            return False
        balances = [{x:0 for x in d} for d in dom]
        total = 0
        for F,(ids,rows) in zip(data,factors):
            if len(F)!=len(ids):
                return False
            fees = []
            for values,j in zip(F,ids):
                if len(values)!=len(dom[j]):
                    return False
                g = dict(zip(dom[j],values))
                for t,c in g.items():
                    if type(c) is not int or c not in (0,1,2):
                        return False
                    balances[j][t] += c
                fees.append(g)
            constants = {sum(g[x] for g,x in zip(fees,r))%3 for r in rows}
            if len(constants)!=1:
                return False
            total += constants.pop()
        return total%3==1 and all(c%3==0 for d in balances for c in d.values())
    except (ValueError,TypeError,KeyError,IndexError):
        return False
