"""Minimum physical cutwidth over binary common-interval scans of a simple cycle."""


def mixed_scan(cycle, *, one_split=False):
    """Return (width, order). one_split restricts the root's children to direct scans."""
    n = len(cycle)
    if n < 3 or sorted(cycle) != list(range(n)):
        raise ValueError("expected a cyclic permutation of at least three columns")
    edges = list(zip(cycle, cycle[1:] + cycle[:1])) + [(i, i+1) for i in range(n-1)]
    incident = [[] for _ in cycle]
    for e, (u, v) in enumerate(edges):
        incident[u].append(e)
        incident[v].append(e)

    # A table key is a tuple of processed statuses of the outside endpoints.
    boundary, entry, tables = {}, {}, {}
    for length in range(1, n+1):
        for lo in range(n-length+1):
            hi = lo+length
            node = lo, hi
            starts = [i for i, v in enumerate(cycle)
                      if lo <= v < hi and not lo <= cycle[i-1] < hi]
            if length < n and len(starts) != 1:
                continue
            ports = tuple(e for e, (u, v) in enumerate(edges)
                          if (lo <= u < hi) != (lo <= v < hi))
            boundary[node] = ports
            entry[node] = starts[0] if starts else 0
            table = tables[node] = {}
            for mask in range(1 << len(ports)):
                context = tuple((mask >> i) & 1 for i in range(len(ports)))
                outside = dict(zip(ports, context))
                best = (len(edges)+1, None)
                for cyclic in (False, True):
                    for start in (range(n) if cyclic and length == n else [entry[node]]):
                        for direction in (1, -1):
                            opened = {e for e in ports if outside[e]}
                            peak = len(opened)
                            for step in range(length):
                                j = step if direction == 1 else length-1-step
                                v = cycle[(start+j) % n] if cyclic else lo+j
                                opened.symmetric_difference_update(incident[v])
                                peak = max(peak, len(opened))
                            if peak < best[0]:
                                best = peak, (cyclic, start, direction)
                if not one_split or length == n:
                    for mid in range(lo+1, hi):
                        children = ((lo, mid), (mid, hi))
                        if any(c not in tables for c in children):
                            continue
                        for first, second in (children, children[::-1]):
                            visits = []
                            peak = 0
                            for child, done in ((first, 0), (second, 1)):
                                child_ports = boundary[child]
                                key = tuple(outside.get(e, done) for e in child_ports)
                                bypass = sum(outside[e] != done for e in ports
                                             if e not in child_ports)
                                peak = max(peak, bypass + tables[child][key][0])
                                visits.append((child, key))
                            if peak < best[0]:
                                best = peak, visits
                table[context] = best

    # Iterative reconstruction also handles a completely unbalanced interval tree.
    order = []
    pending = [((0, n), ())]
    while pending:
        node, key = pending.pop()
        _, recipe = tables[node][key]
        if isinstance(recipe, list):
            pending.extend(reversed(recipe))
        else:
            cyclic, start, direction = recipe
            lo, hi = node
            seq = [cycle[(start+j) % n] if cyclic else lo+j for j in range(hi-lo)]
            order.extend(seq[::direction])
    return tables[(0, n)][()][0], order
