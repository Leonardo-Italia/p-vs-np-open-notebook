"""Weight-only decision with cut ranks of the projected packet spans."""
from collections import defaultdict
from itertools import combinations

from residue import (Outside, contributions, laws, lift, need, project,
                     reduce_vec, scale, span, sub, verify)
from residue_weights import parse, read


def short_basis(blocks):
    """A maximal independent list of kernel words with <=4 nonzero entries.
    Return their packet supports. The atoms are basis columns within blocks.
    """
    atoms = [(j,x) for j in blocks for x in blocks[j]]
    bins = defaultdict(list)
    pivots = {}
    supports = []

    def take(terms):
        row = [0]*len(atoms)
        for i,c in terms:
            row[i] = c%3
        x = reduce_vec(tuple(row),pivots)
        if any(x):
            p = next(i for i,c in enumerate(x) if c)
            pivots[p] = scale(x,x[p])
            supports.append(frozenset(atoms[i][0] for i,c in terms))

    def insert(v,terms):
        c = next((x for x in v if x),0)
        if not c:
            take(terms)
            return
        key = scale(v,c)
        terms = tuple((i,(a*c)%3) for i,a in terms)
        for other in bins[key]:
            if all(i!=j for i,_ in terms for j,_ in other):
                take(terms+tuple((j,-b) for j,b in other))
        bins[key].append(terms)

    for i,(_,v) in enumerate(atoms):
        insert(v,((i,1),))
    for i,j in combinations(range(len(atoms)),2):
        a,b = atoms[i][1],atoms[j][1]
        for c in (1,2):
            insert(sub(a,b,-c),((i,1),(j,c)))
    return supports


def schedule(blocks,supports):
    """Order the support intersection graph, then introduce a packet
    on its first use. No layout or graph from a generator is used.
    """
    adj = [set() for _ in supports]
    for i,j in combinations(range(len(adj)),2):
        if supports[i] & supports[j]:
            adj[i].add(j)
            adj[j].add(i)

    def components(vertices):
        left = set(vertices)
        out = []
        while left:
            root = min(left)
            left.remove(root)
            part = {root}
            stack = [root]
            while stack:
                add = adj[stack.pop()] & left
                stack.extend(add)
                left.difference_update(add)
                part.update(add)
            out.append(part)
        return out

    def order(vs):
        pieces = components(vs)
        if len(pieces)!=1:
            return [i for piece in pieces for i in order(piece)]
        if all(len(adj[i]&vs)<=2 for i in vs):
            v = min(vs,key=lambda i:(len(adj[i]&vs),i))
            left = vs-{v}
            seq = [v]
            while left:
                v = min(adj[v]&left)
                seq.append(v)
                left.remove(v)
            return seq
        for size in (1,2):
            for sep in combinations(sorted(vs),size):
                parts = components(vs-set(sep))
                if all(2*len(p)<=len(vs) for p in parts):
                    return [i for p in parts for i in order(p)]+list(sep)
        return sorted(vs)

    seq = order(set(range(len(adj))))
    uses = defaultdict(list)
    for t,i in enumerate(seq):
        for j in supports[i]:
            uses[j].append(t)

    def key(j):
        times = uses.get(j,[len(seq)])
        return times[0],times[-1],j
    return sorted(blocks,key=key)


def scan(order,blocks):
    """Exact cut dimensions and echelon bases of all complementary spans."""
    suffix = [None]*(len(order)+1)
    suffix[-1] = {}
    for i in reversed(range(len(order))):
        suffix[i] = span([*suffix[i+1].values(),*blocks[order[i]]])
    left = {}
    cuts = [0]
    for i,j in enumerate(order):
        left = span([*left.values(),*blocks[j]])
        cuts.append(len(left)+len(suffix[i+1])-len(suffix[0]))
    return cuts,suffix


def plan(blocks):
    supports = short_basis(blocks)
    order = schedule(blocks,supports)
    cuts,suffix = scan(order,blocks)
    plain = list(blocks)
    raw,back = scan(plain,blocks)
    if max(raw)<max(cuts):
        order,cuts,suffix = plain,raw,back
    k = sum(map(len,blocks.values()))-len(suffix[0])
    return dict(k=k,g=k-len(supports),width=max(cuts),cuts=cuts,
                plain=max(raw),order=order),suffix


def search(dom,eqns,budget=None):
    """Decide an additive instance. A finite budget bounds 3**width."""
    rhs,cols = contributions(dom,eqns)
    J,parts,H,log = project(dom,cols,rhs)
    blocks = {j:list(P.values()) for j,P in zip(J,parts)}
    info,suffix = plan(blocks)
    target = reduce_vec(rhs,H)
    info["field"] = not any(reduce_vec(target,suffix[0]))
    if not info["field"]:
        return ["INFEASIBLE"],info
    if budget is not None and 3**info["width"]>budget:
        return ["UNKNOWN"],info

    layers = [{(0,)*len(target):None}]
    for i,j in enumerate(info["order"]):
        choices = {reduce_vec(v,H):t for t,v in cols[j].items()}
        layer = {}
        for x in layers[-1]:
            for y,t in choices.items():
                z = sub(x,y,-1)
                if not any(reduce_vec(sub(target,z),suffix[i+1])):
                    layer[z] = x,t
        assert len(layer)<=3**info["cuts"][i+1]
        layers.append(layer)
        if not layer:
            break
    info["states"] = list(map(len,layers))
    if target not in layers[-1]:
        return ["INFEASIBLE"],info
    out = [None]*len(dom)
    z = target
    for layer,j in zip(layers[:0:-1],reversed(info["order"])):
        z,out[j] = layer[z]
    return list(lift(rhs,cols,J,out,log)),info


def decide(dom,factors,unlimited=False):
    if any(not r for _,r in factors):
        return ["EMPTY"],{}
    budget = None if unlimited else 1+sum(map(len,dom))
    answer,info = search(dom,laws(dom,factors),budget)
    if answer[0]=="YES":
        need(verify(dom,factors,answer),"assignment did not verify")
    return answer,info


def run(n,weights,unlimited=False):
    try:
        _,dom,factors = read(n,weights)
        return decide(dom,factors,unlimited)
    except (Outside,ValueError,TypeError,OverflowError):
        return ["UNKNOWN"],{}


if __name__=="__main__":
    import argparse
    import json
    ap = argparse.ArgumentParser()
    ap.add_argument("input")
    ap.add_argument("--unlimited",action="store_true",help="lift the state budget")
    args = ap.parse_args()
    with open(args.input,encoding="ascii") as f:
        n = int(next(f))
        answer,stats = run(n,parse(f),args.unlimited)
        print(json.dumps(dict(answer=answer,stats=stats)))
        raise SystemExit(int(answer[0]=="UNKNOWN"))
