"""Note 33. Build star networks and check local truth tables in parallel.

A bit mask on the legal star inputs describes a wire. Digits here
are signed outward contributions, so reversing an incident coarse
edge just exchanges the two digit names.
"""

from collections import defaultdict
from itertools import product
from random import Random


class Network:
    def __init__(self):
        self.size = 0
        self.wires = []
        self.supply = None

    def vertex(self):
        self.size += 1
        return self.size

    def connect(self, a, b, mask, sign=1):
        assert a != b and sign in (1, -1)
        if sign == -1:
            a, b = b, a
        self.wires.append((a, b, mask))

    def verify(self, rows):
        full = (1 << len(rows))-1
        ports = defaultdict(list)
        for a, b, mask in self.wires:
            assert 0 <= mask <= full
            ports[a].append((1, mask))
            ports[b].append((-1, mask))
        for v in range(1, self.size+1):
            values = ports[v]
            assert 1 <= len(values) <= 3
            # Partition all input rows by the joint tuple at this vertex.
            parts = {(): full}
            for _, mask in values:
                parts = {bits+(d,): group & split
                         for bits, group in parts.items()
                         for d, split in enumerate((full ^ mask, mask)) if group & split}
            assert len(parts) <= 3
            for bits in parts:
                assert sum(d*s for d, (s, _) in zip(bits, values)) % 3 == int(v == self.supply)
        for i in range(len(rows[0])):
            for digit in (1, 2):
                out = 1 if digit == 1 else -1
                expected = sum(1 << j for j, r in enumerate(rows) if r[i] == digit)
                assert ports[i, digit] == [(-out, expected)]


def star(d, charge):
    rows = [r for r in product(range(3), repeat=d) if sum(r) % 3 == charge]
    net = Network()
    leaves = defaultdict(list)
    for j, row in enumerate(rows):
        mask = 1 << j
        ports = [(i, u) for i, u in enumerate(row) if u]
        if charge:
            ports.append((-1, 2))
        h, prev = 0, None
        for key in ports:
            v = net.vertex()
            if h:
                net.connect(prev, v, mask, 1 if h == 1 else -1)
            leaves[key].append((v, mask))
            h = (h-key[1]) % 3
            prev = v
        assert h == 0
    for key, group in leaves.items():
        sign = 1 if key[1] == 1 else -1
        while len(group) > 1:
            a, x = group.pop()
            b, y = group.pop()
            assert not x & y
            v = net.vertex()
            net.connect(a, v, x, sign)
            net.connect(b, v, y, sign)
            group.append((v, x | y))
        target = key
        if key[0] == -1:
            net.supply = target = net.vertex()
        net.connect(group[0][0], target, group[0][1], sign)
    net.verify(rows)
    return net, rows


def switched(net, copies, rng):
    """External ports use a pair of copy indices in direction of flow."""
    new = Network()
    chosen, vertices = {}, {}
    for v in range(1, net.size+1):
        chosen[v] = rng.randrange(copies)
        for i in range(copies):
            vertices[v, i] = new.vertex()
    if net.supply is not None:
        new.supply = vertices[net.supply, chosen[net.supply]]

    for a, b, mask in net.wires:
        for v in (a, b):
            if v not in chosen:
                chosen[v] = rng.randrange(copies)

        def ends(v, other, sign):
            slots = {}
            if isinstance(v, tuple):
                for i, j in product(range(copies), repeat=2):
                    slots[i, j] = (v, i, j) if sign == 1 else (v, j, i)
                return slots
            for i in range(copies):
                tail = vertices[v, i]
                for j in range(copies-1):
                    head = new.vertex()
                    live = i == chosen[v] and j <= chosen[other]
                    new.connect(tail, head, mask if live else 0, sign)
                    slots[i, j] = head
                    tail = head
                slots[i, copies-1] = tail
            return slots

        left, right = ends(a, b, 1), ends(b, a, -1)
        for i, j in product(range(copies), repeat=2):
            new.connect(left[i, j], right[j, i], mask if (i, j) == (chosen[a], chosen[b]) else 0)

    # Rename each external copy port back to its digit, checking all
    # nonselected copies really carry zero.
    compressed = Network()
    compressed.size, compressed.supply = new.size, new.supply
    for a, b, mask in new.wires:
        if isinstance(a, tuple) or isinstance(b, tuple):
            port, i, j = a if isinstance(a, tuple) else b
            target = i if isinstance(a, tuple) else j
            if target != chosen[port] or not mask:
                assert not mask
                # Retain this zero wire at its internal endpoint only.
                compressed.connect(a, b, 0)
                continue
            if isinstance(a, tuple):
                a = port
            else:
                b = port
        compressed.connect(a, b, mask)
    return new, compressed


def local_lists():
    # A crossing with two binary through signals at a fine star.
    # Enumerate ALL offsets on four incident edges. Use signed residues.
    tests = 0
    for offset in product(range(3), repeat=4):
        states = [tuple((a+b) % 3 for a, b in zip(offset, (u, -u, v, -v)))
                  for u, v in product(range(2), repeat=2)]
        q = sum(offset) % 3
        assert len(set(states)) == 4 and all(sum(s) % 3 == q for s in states)
        for ban in product(range(3), repeat=4):
            if sum(ban) % 3 == q:
                continue
            words = [tuple(x == y for x, y in zip(state, ban)) for state in states]
            assert all(not all(w) for w in words)
            # Even the tight case where all four cells must be distinct.
            tests += len(set(words)) == 4
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = Random(33)
    count = 0
    for d in range(4, 9):
        for q in (0, 1):
            net, rows = star(d, q)
            count += len(rows)
            print("degree, charge, legal rows, vertices, wires", d, q, len(rows), net.size, len(net.wires))
            if d == 4:
                for p in (4, 8):
                    for _ in range(3):
                        expanded, compressed = switched(net, p, rng)
                        compressed.verify(rows)
    print("verified legal rows", count, "and 12 switched networks")
    print("crossing tests requiring four distinct cells", local_lists())
