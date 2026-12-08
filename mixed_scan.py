"""Minimum physical cutwidth over binary common-interval scans of a simple cycle."""


def _simple_nodes(cycle):
    """Strong common intervals for the linear traversal cut before cycle[0]."""
    n = len(cycle)
    pos = {v: i for i, v in enumerate(cycle)}
    intervals = []
    for lo in range(n):
        left = right = pos[lo]
        for v in range(lo, n):
            left, right = min(left, pos[v]), max(right, pos[v])
            if right-left == v-lo:
                intervals.append((lo, v+1))
    strong = [(a, b) for a, b in intervals
              if not any(a < c < b < d or c < a < d < b for c, d in intervals)]
    children = {}
    stack = []
    for node in sorted(strong, key=lambda p: (p[0], -p[1])):
        while stack and stack[-1][1] <= node[0]:
            stack.pop()
        if stack:
            children.setdefault(stack[-1], []).append(node)
        stack.append(node)
    result = {}
    for node, parts in children.items():
        order = sorted(range(len(parts)), key=lambda i: min(pos[v] for v in range(*parts[i])))
        if order != sorted(order) and order != sorted(order, reverse=True):
            result[node] = parts
    return result


def _schedule_children(parts, edges, boundary, tables, outside):
    owner = {v: i for i, part in enumerate(parts) for v in range(*part)}
    wires = set().union(*(boundary[p] for p in parts))
    def status(v, e, mask):
        return (mask >> owner[v]) & 1 if v in owner else outside[e]
    k = len(parts)
    full = (1 << k)-1
    best = {0: 0}
    prev = {}
    for mask in range(full):
        for i, part in enumerate(parts):
            bit = 1 << i
            if mask & bit:
                continue
            key = []
            for e in boundary[part]:
                u, v = edges[e]
                key.append(status(v if owner.get(u) == i else u, e, mask))
            key = tuple(key)
            bypass = sum(status(u, e, mask) != status(v, e, mask)
                         for e in wires if e not in boundary[part] for u, v in [edges[e]])
            cost = max(best[mask], bypass + tables[part][key][0])
            nxt = mask | bit
            if nxt not in best or cost < best[nxt]:
                best[nxt] = cost
                prev[nxt] = mask, (part, key)
    recipe = []
    mask = full
    while mask:
        mask, visit = prev[mask]
        recipe.append(visit)
    return best[full], recipe[::-1]


def mixed_scan(cycle, *, one_split=False, simple_nodes=False):
    """Return (width, order). Enable simple_nodes for prime quotient permutations.

    one_split restricts every child of the root to direct scans.
    """
    n = len(cycle)
    if n < 3 or sorted(cycle) != list(range(n)):
        raise ValueError("expected a cyclic permutation of at least three columns")
    edges = list(zip(cycle, cycle[1:] + cycle[:1])) + [(i, i+1) for i in range(n-1)]
    incident = [[] for _ in cycle]
    for e, (u, v) in enumerate(edges):
        incident[u].append(e)
        incident[v].append(e)

    primes = _simple_nodes(cycle) if simple_nodes else {}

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
                if node in primes and (not one_split or length == n):
                    candidate = _schedule_children(primes[node], edges, boundary, tables, outside)
                    if candidate[0] < best[0]:
                        best = candidate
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
