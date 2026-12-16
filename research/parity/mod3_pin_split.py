"""A bounded one-variable split on the decoded carry-pinned core."""
from mod3_pin_matching import replay, residual, solve
from mod3_pin_decide import verify


def assumptions(pins, v, b):
    return (*pins, ((v,), 1 << b))


def decide(rows, pins):
    status, proof = solve(rows, pins)
    if status != "UNKNOWN":
        return status, proof
    _, (facts, clauses) = residual(rows, pins)
    # Try variables whose fixing may reduce two rows to the same set first.
    rr = set(clauses)
    on_merge = {v for r in rr for v in r if tuple(x for x in r if x!=v) in rr}
    for v in sorted(set(range(len(rows)))-facts.keys(),
                    key=lambda x:(x not in on_merge, x)):
        a, pa = solve(rows, assumptions(pins, v, 0))
        if a == "SAT":
            return a, pa
        b, pb = solve(rows, assumptions(pins, v, 1))
        if b == "SAT":
            return b, pb
        if a == b == "UNSAT":
            return ("UNSAT", ("split", (v, pa, pb)))
    return ("UNKNOWN", None)


def check(rows, pins, status, cert):
    if status == "SAT":
        return verify(rows, pins, status, cert)
    if status != "UNSAT" or not isinstance(cert, (tuple,list)) or len(cert)!=2:
        return False
    if cert[0] != "split":
        return replay(rows, pins, status, cert)
    data = cert[1]
    if not isinstance(data,(tuple,list)) or len(data)!=3:
        return False
    v, a, b = data
    return (type(v) is int and 0<=v<len(rows)
            and all(v not in scope for scope, _ in pins)
            and replay(rows, assumptions(pins,v,0), "UNSAT", a)
            and replay(rows, assumptions(pins,v,1), "UNSAT", b))


def decide_weights(n, weights):
    from mod3 import Unknown
    from mod3_restricted_weights import decode_restricted
    try:
        rows, pins = decode_restricted(n, weights)
    except Unknown:
        return ("UNKNOWN", None)
    status, proof = decide(rows, pins)
    if status != "UNKNOWN" and not check(rows, pins, status, proof):
        raise AssertionError("certificate did not replay")
    return status, proof
