"""Partial, certificate-producing decision on the carry-pinned cubic core."""
from collections import deque


def decide(rows, pins):
    """Return (SAT, bits), (UNSAT, trace), or (UNKNOWN, None).

    Inputs follow decode_restricted: n cubic rows on variables 0..n-1,
    distinct variables per row, normalized constant or singleton masks.
    """
    bits = [-1] * len(rows)
    incident = [[] for _ in bits]
    trace = []
    for i, (scope, mask) in enumerate(pins):
        if not mask:
            return "UNSAT", ((), ("pin", i))
        if scope:
            bits[scope[0]] = mask >> 1
    for j, row in enumerate(rows):
        for v in row:
            incident[v].append(j)
    todo = deque(range(len(rows)))
    while todo:
        j = todo.popleft()
        row = rows[j]
        ones = sum(bits[v] == 1 for v in row)
        free = [v for v in row if bits[v] == -1]
        if ones > 1 or (not ones and not free):
            return "UNSAT", (tuple(trace), ("row", j))
        forces = ([(v, 0) for v in free] if ones
                  else [(free[0], 1)] if len(free) == 1 else [])
        for v, b in forces:
            bits[v] = b
            todo.extend(incident[v])
            trace.append((j, v, b))
    if -1 not in bits:
        return "SAT", tuple(bits)
    return "UNKNOWN", None


def verify(rows, pins, result, witness):
    """Check a certificate; independent rules via the three one-hot words."""
    if result == "SAT":
        return (isinstance(witness, (tuple, list)) and len(witness) == len(rows)
                and all(b in (0, 1) for b in witness)
                and all(sum(witness[v] for v in row) == 1 for row in rows)
                and all(mask & (1 << (witness[scope[0]] if scope else 0))
                        for scope, mask in pins))
    if result != "UNSAT":
        return False

    def index(i, n):
        return type(i) is int and 0 <= i < n

    try:
        steps, (kind, end) = witness
        if kind == "pin":
            return not steps and index(end, len(pins)) and pins[end][1] == 0
        if kind != "row" or not index(end, len(rows)) or any(not b for _, b in pins):
            return False
        facts = {s[0]: m >> 1 for s, m in pins if s}

        def opts(row):
            return [q for q in range(3)
                    if all(facts.get(v, int(q == k)) == (q == k)
                           for k, v in enumerate(row))]

        for j, v, b in steps:
            if not index(j, len(rows)) or v in facts or b not in (0, 1):
                return False
            row = rows[j]
            if v not in row:
                return False
            k = row.index(v)
            words = opts(row)
            if not words or any((q == k) != b for q in words):
                return False
            facts[v] = b
        return not opts(rows[end])
    except (TypeError, ValueError, IndexError, KeyError):
        return False


def decide_weights(n, weights):
    """Decide only if the pinned decoder and a certificate both succeed."""
    from mod3 import Unknown
    from mod3_restricted_weights import decode_restricted
    try:
        rows, pins = decode_restricted(n, weights)
    except Unknown:
        return "UNKNOWN", None
    status, proof = decide(rows, pins)
    if status != "UNKNOWN" and not verify(rows, pins, status, proof):
        raise AssertionError("certificate did not replay")
    return status, proof
