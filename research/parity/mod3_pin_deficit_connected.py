"""Connected cubic controls retaining deficit one with unbounded candidate triples."""
from mod3_pin_deficit import components, cubic, replay, solve, solve_weights
from mod3_pin_matching import residual, solve as old
from mod3_pin_matching_checks import physical

# (edge endpoints in each right row, taken from corresponding left rows).
BASES = {
    "SAT": ((0,8,9),(3,4,6),(1,7,9),(2,7,8),(6,8,9),(5,6,7)),
    "UNSAT": ((3,6,7),(4,6,7),(2,5,8),(1,8,9),(0,8,9),(6,7,9)),
}
# Inner R rows 0,1,2 form a cycle on L rows 0,1,2. Left row 0 has
# outgoing port variable 6; right row 3 is the incoming port.
NEUTRAL_L = ((0,5,6),(1,2,7),(3,4,8),(9,14,15),(10,11,15),(12,13,15))
NEUTRAL_R = ((0,1),(2,3),(4,5),(6,9,13),(7,10,14),(8,11,12))

def build(status, count):
    # A port redirects the right incidence only, including its duplicate if present.
    L = list(BASES[status])
    R = [(0,1),(2,3),(4,5)]
    ports = [0]
    for i in range(count):
        d = 10 + 16*i
        L.extend(tuple(d+v for v in row) for row in NEUTRAL_L)
        R.extend(tuple(d+v for v in row) for row in NEUTRAL_R)
        ports.append(d+6)
    replace = dict(zip(ports,ports[-1:]+ports[:-1]))
    R = [tuple(replace.get(v,v) for v in row) for row in R]
    n = 10+16*count
    pins = []
    rows = L[:]
    for i, j in enumerate(k for k,row in enumerate(R) if len(row)==2):
        p = n+2*(i//3)
        rows.extend((R[j]+(p,),R[j]+(p+1,)))
        pins.extend((p,p+1))
    for row in R:
        if len(row)==3:
            rows.extend((row,row))
    pins = tuple(sorted(set(pins)))
    assert cubic(rows)
    return rows, pins

def exact_count(rows, pins):
    """Independent exact-cover recurrence, no matching or row coalescence."""
    live = [frozenset(r) - set(pins) for r in rows]
    def search(remaining):
        if not remaining:
            return 1
        total = 0
        for v in min(remaining,key=len):
            touched = [r for r in remaining if v in r]
            ban = frozenset().union(*touched)
            total += search([r-ban for r in remaining if v not in r])
        return total
    return search(live)

def main(with_physical=True):
    for status in BASES:
        for k in (0,1,2,8,32,64):
            rows,ps=build(status,k)
            pins=tuple(((p,),1) for p in ps)
            tag,d=residual(rows,pins)
            assert tag=="RESIDUAL" and set(d[0])==set(ps)
            [(kind,x)]=list(components(rows,*d))
            L,R,tri,pairs=x
            assert kind=="component" and len(L)-len(R)==3 and len(tri)==4+k
            # Verify each seam points from the same tight inner set and the
            # original seam is absent from the returned satisfying assignment.
            if k<=2:
                assert exact_count(rows,ps)==(1 if status=="SAT" else 0)*4**k
            s,c=solve(rows,pins)
            assert s==status and replay(rows,pins,s,c)
            assert old(rows,pins)[0]=="UNKNOWN"
            if s=="SAT":
                assert not any(c[p] for p in [0]+[16+16*i for i in range(k)])
            print(status,k,len(rows),len(tri),flush=True)
        if with_physical:
            rows,ps=build(status,1)
            _,(n,w)=physical(rows,ps)
            w=list(w)
            assert solve_weights(n,reversed(w))[0]==status
            assert solve_weights(n,((1<<i)|(1<<j) for i,j in w))[0]==status
            print("physical",status,n,flush=True)

if __name__=="__main__":
    main()
