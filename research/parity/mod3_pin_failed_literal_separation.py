"""Compiler controls: matching versus any single one-hot propagation split."""
from collections import Counter
from itertools import product

import networkx as nx
from mod3_pin_matching import replay, solve, solve_weights
from mod3_pin_matching_checks import physical
from mod3_restricted_weights import decode_restricted

# Six left vertices, seven right vertices. Three right vertices have degree two.
BASE=(4,2,6,0,6,5,2,5,3,6,3,1,1,5,4,3,0,4)


def case(k):
    right=[v+7*i for i in range(k) for v in BASE]
    for i in range(k):
        right[18*i]=4+7*((i-1)%k)
    rows=[tuple(range(3*v,3*v+3)) for v in range(6*k)]
    for j in range(7*k):
        r=tuple(v for v,u in enumerate(right) if u==j)
        for copy in (0,1):
            rows.append(r if len(r)==3 else r+(18*k+2*(j//7)+copy,))
    at=tuple(range(18*k,20*k))
    assert Counter(v for r in rows for v in r)=={v:3 for v in range(len(rows))}
    return right, rows, at


def stable(rows, pins, v, b):
    """Independent simultaneous closure by enumerating each row's one-hot words."""
    known={q:0 for q in pins}
    known[v]=b
    while True:
        new=known.copy()
        for row in rows:
            words=[tuple(int(i==j) for i in range(3)) for j in range(3)]
            keep=[w for w in words if all(w[i]==known.get(q,w[i]) for i,q in enumerate(row))]
            if not keep:
                return None
            for i,q in enumerate(row):
                values={w[i] for w in keep}
                if len(values)==1:
                    a,=values
                    if new.setdefault(q,a)!=a:
                        return None
        if new==known:
            return known
        known=new


def closed(rows, facts):
    for row in rows:
        possible = [w for w in product((0,1), repeat=3) if sum(w)==1
                    and all(facts.get(v,w[i])==w[i] for i,v in enumerate(row))]
        if not possible or any(len({w[i] for w in possible})!=2
                               for i,v in enumerate(row) if v not in facts):
            return False
    return True


def lift(k, local, b, first):
    _, unit, unit_pins = case(1)
    _, whole, pins = case(k)
    boundary = first.get(0)
    template = (stable(unit, unit_pins, 0, boundary)
                if boundary is not None else {v:0 for v in unit_pins})
    assert closed(unit, first) and closed(unit, template)
    assert template.get(0) == boundary
    f = {v:0 for v in pins}
    for i, t in enumerate([first]+[template]*(k-1)):
        f.update({v+18*i:z for v,z in t.items() if v<18})
    assert f[local]==b and len(f)<len(whole) and closed(whole, f)


def field_witness(right,k):
    """Construct an F3 witness to the original row equations, not a Boolean one."""
    G=nx.Graph((i//3,6*k+j,dict(var=i)) for i,j in enumerate(right))
    assert nx.is_connected(G)
    tree=nx.dfs_tree(G,source=0)
    order=list(tree)
    demand={v:(1 if v<6*k else -1) for v in tree}
    values=[0]*(18*k)+[0]*(2*k)
    for v in reversed(order[1:]):
        p,=tree.predecessors(v)
        z=demand[v]*(1 if v<6*k else -1)%3
        values[G[v][p]["var"]]=z
        demand[p]+=demand[v]
    assert demand[0]%3==0
    return values


def main():
    cut=nx.Graph((i//3,6+j) for i,j in enumerate(BASE) if i!=0)
    assert len(cut)==13 and nx.is_connected(cut)
    _, unit, unit_pins=case(1)
    assert closed(unit, {v:0 for v in unit_pins})
    for v,b in product(range(18),(0,1)):
        first=stable(unit, unit_pins, v,b)
        assert first is not None
        for k in (1,2,3,6,30):
            lift(k,v,b,first)
    for k in (1,3,6):
        right, rows, at=case(k)
        pins=tuple(((v,),1) for v in at)
        expected=solve(rows,pins)
        assert expected[0]=="UNSAT" and expected[1][0]=="barrier" and replay(rows,pins,*expected)
        if k%3==0:
            f=field_witness(right,k)
            assert all(sum(f[v] for v in r)%3==1 for r in rows)
        if k==1:
            assert not any(all(sum(z[v] for v in r)==1 for r in rows)
                           for z in (b+(0,0) for b in product((0,1),repeat=18)))
        if k==6:
            break
        _,(n,w)=physical(rows,at)
        ws=list(w)
        rr,pp=decode_restricted(n,reversed(ws))
        ans=solve_weights(n,reversed(ws))
        assert ans[0]=="UNSAT" and ans[1][0]=="barrier" and replay(rr,pp,*ans)
        fixed=tuple(q[0] for q,m in pp if m==1)
        assert len(fixed)==2*k and closed(rr,{v:0 for v in fixed})
        count=0
        for v in set(range(20*k))-set(fixed):
            for b in (0,1):
                f=stable(rr,fixed,v,b)
                assert f is not None and f[v]==b and closed(rr,f)
                count+=1
        if k==1:
            assert solve_weights(n, ((1<<i)|(1<<j) for i,j in ws))[0]=="UNSAT"
        print(k,n,count,"UNSAT, no initial failed literal",flush=True)
    print("36 template orbits, both polarities, lifted through 30 blocks")

if __name__=="__main__":
    main()
