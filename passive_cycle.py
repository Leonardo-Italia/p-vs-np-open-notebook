"""Seven-column pinned passive layout from Note 06. Columns are zero-based."""

from collections import defaultdict


def passive_cycle(clauses, *, guard_order=None):
    """Return bits and cycle; guard_order permutes whole guard segments by variable name."""
    clauses = list(clauses)
    if not clauses or any(len(row) != 3 for row in clauses):
        raise ValueError("a nonempty sequence of triples is required")
    occurrences = defaultdict(list)
    for j, row in enumerate(clauses):
        for k, name in enumerate(row):
            occurrences[name].append((j, k))

    bits, pins, guards, anchors = [], [], [], []
    ports = {}

    def columns(values):
        start = len(bits)
        bits.extend(values)
        return list(range(start, len(bits)))

    def pin(carry):
        target = 44 if carry else 83
        block = columns([(target >> i) & 1 for i in range(7)])
        pins.extend(block[i] for i in (1, 2, 0, 4, 5, 3, 6))

    for slots in occurrences.values():
        first, private, *rest = columns([0] * (len(slots) + 3))
        guards.append((private, first, rest[-1]))
        ports.update(zip(slots, rest[:-1]))
        pin(1)
        anchors.extend(columns([1]))
        pin(0)
    anchors.extend(columns([0] * len(clauses)))
    pin(0)
    segments = guards + [tuple(ports[j, k] for k in range(3))
                         for j in range(len(clauses))]
    fillers = iter(columns([1] * (2 * len(segments))))
    blocks = []
    for j, (anchor, (a, b, c)) in enumerate(zip(anchors, segments)):
        u, v = next(fillers), next(fillers)
        blocks.append((anchor, a, b, u, c, v) if j < len(guards)
                     else (anchor, a, u, b, v, c))
    if guard_order is not None:
        guard_order = list(guard_order)
        if len(guard_order) != len(guards) or set(guard_order) != set(occurrences):
            raise ValueError("guard_order must list each occurring variable once")
        by_name = dict(zip(occurrences, blocks))
        blocks = [by_name[name] for name in guard_order] + blocks[len(guards):]
    return bits, [v for block in blocks for v in block] + pins


def conflict_quotient(order, gadget):
    """Return (component, local parity) per carry edge and the remaining XORs.

    gadget[v] identifies the selection segment containing column v. A carry
    joining different segments gets its own component. An inconsistent internal
    component contributes an impossible equation (component XOR itself = 1).
    """
    pos = {v: i for i, v in enumerate(order)}
    chords = [sorted((pos[v], pos[v + 1])) for v in range(len(order) - 1)]
    owners = [gadget[v] if gadget[v] == gadget[v + 1] else None
              for v in range(len(chords))]
    internal = [[] for _ in chords]
    conflicts = []
    for i, (a, b) in enumerate(chords):
        for j in range(i):
            c, d = chords[j]
            if a < c < b < d or c < a < d < b:
                conflicts.append((i, j))
                if owners[i] is not None and owners[i] == owners[j]:
                    internal[i].append(j)
                    internal[j].append(i)
    labels = {}
    for root in range(len(chords)):
        if root in labels:
            continue
        labels[root] = (root, 0)
        stack = [root]
        while stack:
            v = stack.pop()
            for u in internal[v]:
                if u not in labels:
                    labels[u] = (root, 1 ^ labels[v][1])
                    stack.append(u)
    equations = set()
    for i, j in conflicts:
        a, x = labels[i]
        b, y = labels[j]
        rhs = 1 ^ x ^ y
        if a != b or rhs:
            equations.add((min(a, b), max(a, b), rhs))
    return labels, equations
