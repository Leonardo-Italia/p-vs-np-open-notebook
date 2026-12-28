"""Note 27. Run with Python 3.10+ and assertions enabled.

Use only the graph and small arithmetic helpers from Note 26. The prefix
search, wire format, recovery and Boolean sum circuits are implemented here.
"""

from collections import Counter
from itertools import product
from random import Random

from clone_checks import Bundle, closed, div, matches, stars


def follow(B, p, charge, labels, x, patterns, answers, h0):
    """Run the tree on one branch. Exhaust all star values for eligibility."""
    q = B.residual(charge, x, labels, p)
    E, tau, stages, h = set(), {}, [], 0
    while h < h0:
        for j, pat in enumerate(patterns):
            pos = {
                v: k
                for k, (r, _) in enumerate(pat)
                for v, a in [B.owner[r]]
                if v not in E and labels[v] == a
            }
            edges = stars(B.base, pos)
            for vals in product(range(p), repeat=len(edges)):
                z = dict(zip(edges, vals, strict=True))
                if any(tau.get(e, u) != u for e, u in z.items()):
                    continue
                sums = div(B.base, [z.get(i, 0) for i in range(len(B.edges))], p)
                if any(sums[v] != q[v] for v in pos):
                    continue
                if matches(B.push(x, labels, tau | z, p), pat):
                    break
            else:
                continue
            break
        else:
            raise AssertionError("one before cutoff")
        assert pos, "zero before cutoff"
        h += len(pos)
        E.update(closed(B.base, set(pos)))
        new = {e: answers[e] for e in stars(B.base, E) if e not in tau}
        stages.append((j, pos, z, new))
        tau.update(new)
        assert h >= h0 or not matches(B.push(x, labels, tau, p), pat)
    return stages


def encode(B, p, charge, a, x, patterns, stages, choices):
    """The packet has no erased indices. choices selects replacement labels."""
    t = max(map(len, patterns))
    assert B.L >= 4 * t
    W = {v for _, pos, _, _ in stages for v in pos}
    h = sum(len(pos) for _, pos, _, _ in stages)
    assert h == len(W)
    counts, forbidden, zall = Counter(), {v: set() for v in W}, {}
    announce, tape = [], []
    future = set(W)
    for j, pos, z, new in stages:
        before = counts.copy()
        for r, _ in patterns[j]:
            v, label = B.owner[r]
            if v in W and 4 * before[v] < B.L:
                forbidden[v].add(label)
            counts[v] += 1
        for v in sorted(counts):
            if 4 * before[v] < B.L <= 4 * counts[v]:
                announce.append(int(v in W))
        future.difference_update(pos)
        flags = tuple(int(bool(set(B.edges[e]) & future)) for e in new)
        assert zall.keys().isdisjoint(z)
        zall.update(z)
        tape.append(
            (
                tuple(pos[v] for v in sorted(pos)),
                tuple(z.values()),
                tuple(new.values()),
                flags,
            )
        )
    assert len(announce) <= h
    w = B.push(x, a, zall, p)
    options = {v: sorted(set(range(B.L)) - bad) for v, bad in forbidden.items()}
    assert all(2 * len(labels) >= B.L for labels in options.values())
    for selected in choices(options):
        assert selected.keys() == W
        assert all(selected[v] in options[v] for v in W)
        display = tuple(selected.get(v, i) for v, i in enumerate(a))
        B.residual(charge, w, display, p)
        yield display, w, tuple(tape), tuple(announce)


def scans(B, p, patterns, packet, use_masks=True):
    """Yield each decoded index, then the recovered draw and trace."""
    display, w, tape, announcements = packet
    labels = list(display)
    E, recovered, masks, tau = set(), set(), set(), {}
    tallies, trace, cursor = [0] * B.n, [], 0
    for positions, values, answers, flags in tape:
        for j, pat in enumerate(patterns):
            if matches(w, pat) and all(
                v in E or v in masks or labels[v] != i
                for v, i in (B.owner[r] for r, _ in pat)
            ):
                break
        else:
            return
        yield j
        trace.append(j)
        U = set()
        for k in positions:
            v, i = B.owner[pat[k][0]]
            labels[v] = i
            U.add(v)
        recovered.update(U)
        masks.difference_update(U)
        events = []
        for r, _ in pat:
            v = B.owner[r][0]
            tallies[v] += 1
            if tallies[v] == (B.L + 3) // 4:
                events.append(v)
        for v in sorted(events):
            if use_masks and announcements[cursor] and v not in recovered:
                masks.add(v)
            cursor += 1
        z = dict(zip(stars(B.base, U), values, strict=True))
        E.update(closed(B.base, U))
        fresh = [e for e in stars(B.base, E) if e not in tau]
        delta = {}
        for e, ans, later in zip(fresh, answers, flags, strict=True):
            tau[e] = ans
            if later:
                assert e not in z
            else:
                delta[e] = ans - z.get(e, 0)
        w = B.push(w, labels, delta, p)
    assert cursor == len(announcements) and not masks
    x = B.push(w, labels, {e: -u for e, u in tau.items()}, p)
    yield tuple(labels), x, tuple(trace)


def read(B, p, patterns, packet):
    return list(scans(B, p, patterns, packet))[-1]


def every(options):
    keys = sorted(options)
    for vals in product(*(options[v] for v in keys)):
        yield dict(zip(keys, vals, strict=True))


def line(n, L):
    return Bundle((n, [(i, i + 1) for i in range(n - 1)]), L)


def packets(p):
    B = line(4, 4)
    x = (0,) * len(B.fine[1])
    charge = tuple(int(i == 0) for i in range(B.fine[0]))
    patterns = [((B.paths[e, i, 0][0], 1),) for e in (0, 2) for i in range(4)]
    seen = set()
    for tail in product(range(4), repeat=3):
        a = (0,) + tail
        for last in range(p):
            history = follow(B, p, charge, a, x, patterns, (0, 1, last), 2)
            for packet in encode(B, p, charge, a, x, patterns, history, every):
                assert packet not in seen
                seen.add(packet)
                assert read(B, p, patterns, packet) == (a, x, (0, 4 + a[2]))
    assert len(seen) == 64 * p * 9

    # Both owners are selected in a single stage. The first coordinate
    # is a joining edge and the second one is on a different direction.
    B = line(4, 8)
    x, a = (0,) * len(B.fine[1]), (0,) * 4
    charge = tuple(int(i == 0) for i in range(B.fine[0]))
    route = B.paths[0, 0, 0]
    patterns = [((route[len(route) // 2], 1), (B.paths[1, 0, 0][0], 1))]
    history = follow(B, p, charge, a, x, patterns, (1, 1, 1), 1)
    assert len(history) == 1 and len(history[0][1]) == 2
    joint = set(encode(B, p, charge, a, x, patterns, history, every))
    assert len(joint) == 49
    assert all(read(B, p, patterns, pkt) == (a, x, (0,)) for pkt in joint)
    print("prime", p, "line packets", len(seen), "joint", len(joint))


def saturation(p):
    # All eight labels at 18 occur. No static replacement avoids them all.
    B = line(20, 8)
    a = (7,) * 20
    rng = Random(p + 270)
    x = tuple(rng.randrange(p) for _ in B.fine[1])
    charge = list(div(B.fine, x, p))
    charge[19 * 8 + 7] = (charge[19 * 8 + 7] + 1) % p
    patterns, answers = [], [1] * 19
    for j in range(10):
        r = B.paths[2 * j, 7, 7][0]
        forced = int(j > 0)
        pat = [(r, (x[r] + forced) % p)]
        answers[2 * j] = (forced + 1) % p
        if j < 9:
            extra = B.paths[18, j, 7][0] if j < 7 else B.paths[18, 7, j - 7][-1]
            pat.append((extra, x[extra]))
        patterns.append(tuple(pat))
    history = follow(B, p, charge, a, x, patterns, answers, 10)
    expected = a, x, tuple(range(10))
    assert [j for j, *_ in history] == list(range(10))

    def vary_last(options):
        assert options[18] == list(range(2, 8))
        for i in options[18]:
            yield {v: i if v == 18 else vals[0] for v, vals in options.items()}

    tested = missed = 0
    for packet in encode(B, p, charge, a, x, patterns, history, vary_last):
        assert packet[3] == (1, 0)
        assert sum(sum(row[3]) for row in packet[2]) == 9
        assert read(B, p, patterns, packet) == expected
        # The intended pattern stops passing if announcements are ignored.
        wrong = scans(B, p, patterns, packet, False)
        label = packet[0][18]
        blocked = label if label < 7 else 9
        assert all(next(wrong) == j for j in range(blocked))
        if next(wrong, None) != blocked:
            missed += 1
        tested += 1
    assert tested == missed == 6
    print("prime", p, "saturated", tested, "failed without masks", missed)


class Circuit:
    """Explicit gate lists, with nonnegative integers for node IDs."""

    def __init__(self, inputs):
        self.inputs = inputs
        self.nodes = [(None, (), 0)] * inputs

    def gate(self, op, args):
        args = tuple(dict.fromkeys(args))
        depth = 1 + max((self.nodes[i][2] for i in args), default=0)
        self.nodes.append((op, args, depth))
        return len(self.nodes) - 1

    def add(self, children, p, top):
        # Flatten the inner level by reading the lists in the circuit.
        results = []
        inner = all if top is any else any
        for target in range(p):
            flat = []
            for key in product(range(p), repeat=len(children)):
                if (sum(key) % p == target) != (top is any):
                    continue
                args = []
                for group, a in zip(children, key, strict=True):
                    for j, node in enumerate(group):
                        if (j == a) == (inner is all):
                            op, part, _ = self.nodes[node]
                            assert op is inner
                            args.extend(part)
                flat.append(self.gate(inner, args))
            results.append(self.gate(top, flat))
        return results

    def evaluate(self, bits):
        values = list(bits)
        assert len(values) == self.inputs
        for op, args, _ in self.nodes[self.inputs :]:
            values.append(op(values[i] for i in args))
        return values


def sums(p):
    # Three alternating rounds above a first layer of OR buffers.
    # Leaf one-hot vectors are supplied directly, including zero residues.
    g = (5, [(1, 0), (1, 0), (1, 2), (3, 2), (4, 3), (0, 4)])
    c = Circuit(p * g[0])
    layer = [[c.gate(any, [p * v + i]) for i in range(p)] for v in range(g[0])]
    blocks = [{v} for v in range(g[0])]
    checks = list(zip(blocks, layer, strict=True))
    for op in (all, any, all):
        layer = [c.add(layer[j : j + 2], p, op) for j in range(0, len(layer), 2)]
        blocks = [set.union(*blocks[j : j + 2]) for j in range(0, len(blocks), 2)]
        checks.extend(zip(blocks, layer, strict=True))
    assert len(layer) == 1 and max(d for _, _, d in c.nodes) == 4

    cache = {}

    def outputs(leaves):
        if leaves not in cache:
            vals = c.evaluate(a == i for a in leaves for i in range(p))
            residues = []
            for D, nodes in checks:
                active = [i for i, j in enumerate(nodes) if vals[j]]
                assert active == [sum(leaves[v] for v in D) % p]
                residues.append(active[0])
            cache[leaves] = residues
        return cache[leaves]

    # Check every leaf tuple, even if its sum is inconsistent with any flow.
    for leaf in product(range(p), repeat=g[0]):
        outputs(leaf)
    steps = 0
    for flow in product(range(p), repeat=len(g[1])):
        old = outputs((0,) * g[0])
        for j, (u, v) in enumerate(g[1]):
            prefix = flow[: j + 1] + (0,) * (len(flow) - j - 1)
            new = outputs(div(g, prefix, p))
            for (D, _), x, y in zip(checks, old, new, strict=True):
                assert (y - x - flow[j] * ((u in D) - (v in D))) % p == 0
            assert new[-1] == old[-1] == 0
            steps += 1
            old = new
    print(
        "prime",
        p,
        "sum gates",
        len(c.nodes) - c.inputs,
        "tuples",
        len(cache),
        "prefix steps",
        steps,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for prime in (2, 3):
        packets(prime)
        saturation(prime)
        sums(prime)
