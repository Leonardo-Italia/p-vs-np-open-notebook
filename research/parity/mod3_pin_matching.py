"""One-hot propagation followed by a two-incidence matching certificate."""
from collections import defaultdict, deque

from mod3_pin_decide import verify


def residual(rows, pins):
    """Normalized pins and distinct variable indices per input triple."""
    p = {}
    for i, (scope, mask) in enumerate(pins):
        if not mask:
            return ("UNSAT", ((), ("pin", i)))
        if scope:
            p[scope[0]] = mask >> 1
    incident = defaultdict(list)
    for i, r in enumerate(rows):
        for v in r:
            incident[v].append(i)
    trace = []
    queue = deque(range(len(rows)))
    while queue:
        i = queue.popleft()
        r = rows[i]
        one = sum(p.get(v) == 1 for v in r)
        free = [v for v in r if v not in p]
        if one > 1 or not (one or free):
            return ("UNSAT", (tuple(trace), ("row", i)))
        for v in (free if one else free if len(free) == 1 else []):
            value = int(not one)
            p[v] = value
            trace.append((i, v, value))
            queue.extend(incident[v])
    clauses = sorted({tuple(sorted(v for v in r if v not in p))
                      for r in rows if not any(p.get(v) == 1 for v in r)})
    return ("RESIDUAL", (p, clauses))


def doubled(clauses):
    import networkx as nx
    incident = defaultdict(list)
    for i, r in enumerate(clauses):
        for v in r:
            incident[v].append(i)
    if any(len(ids) > 2 for ids in incident.values()):
        return None, None
    n = len(clauses)
    graph = nx.empty_graph(2 * n)
    edge_var = {}
    for v, ids in sorted(incident.items()):
        a, *other = ids
        if other:
            b = other[0]
            graph.add_edges_from(((a, b), (a+n, b+n)))
            edge_var[a, b] = v
        else:
            graph.add_edge(a, a+n)
            edge_var[a, a+n] = v
    return graph, edge_var


def solve(rows, pins):
    import networkx as nx
    tag, data = residual(rows, pins)
    if tag == "UNSAT":
        return ("UNSAT", ("propagation", data))
    facts, clauses = data
    g, edge_var = doubled(clauses)
    if g is None:
        return ("UNKNOWN", None)
    if not g:
        return ("SAT", tuple(facts.get(v, 0) for v in range(len(rows))))
    def maximum(graph):
        return nx.max_weight_matching(graph, maxcardinality=True)
    m = maximum(g)
    n = len(clauses)
    if len(m) == n:
        yes = {edge_var[min(a,b), max(a,b)] for a,b in m if min(a,b)<n}
        return ("SAT", tuple(facts.get(v, int(v in yes)) for v in range(len(rows))))
    # Gallai–Edmonds: D consists of vertices exposable by a maximum matching.
    exposed = {v for v in g if len(maximum(g.subgraph(set(g)-{v}))) == len(m)}
    barrier = tuple(sorted({u for v in exposed for u in g[v]}-exposed))
    return ("UNSAT", ("barrier", barrier))


def replay(rows, pins, status, cert):
    """Check without finding a matching; odd components prove nonexistence."""
    if status == "SAT":
        return verify(rows, pins, status, cert)
    if status != "UNSAT" or not isinstance(cert, (tuple,list)) or len(cert) != 2:
        return False
    kind, proof = cert
    if kind == "propagation":
        return verify(rows, pins, status, proof)
    if kind != "barrier" or not isinstance(proof, (tuple,list)):
        return False
    tag, data = residual(rows, pins)
    if tag != "RESIDUAL":
        return False
    g, _ = doubled(data[1])
    if g is None or any(type(v) is not int or v not in g for v in proof):
        return False
    s = set(proof)
    if len(s) != len(proof):
        return False
    import networkx as nx
    return sum(len(c)%2 for c in nx.connected_components(g.subgraph(set(g)-s))) > len(s)


def solve_weights(n, weights):
    from mod3 import Unknown
    from mod3_restricted_weights import decode_restricted
    try:
        rows, pins = decode_restricted(n, weights)
    except Unknown:
        return ("UNKNOWN", None)
    status, proof = solve(rows, pins)
    if status != "UNKNOWN" and not replay(rows, pins, status, proof):
        raise AssertionError("certificate did not replay")
    return status, proof
