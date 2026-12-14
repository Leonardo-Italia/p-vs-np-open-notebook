"""Boolean boundary DP for Note 14. Pairs are indexed 1 through m.
A layout is (A,B), two disjoint lists partitioning the pair indices.
A tree is a pair index or a tuple of two disjoint subtrees.
"""
from collections import defaultdict
from math import prod

# Port order a,c,b,d. Encode the selector directly and complement carries.
ROWS = ((0,0,1,1), (0,1,0,0), (1,0,0,0), (1,1,0,1))


def comb_tree(order):
    it = iter(order)
    t = next(it)
    for i in it:
        t = (t, i)
    return t


def balanced(order):
    if len(order) == 1:
        return order[0]
    i = len(order)//2
    return balanced(order[:i]), balanced(order[i:])


def interfaces(A, B):
    m = len(A)+len(B)
    assert sorted(list(A)+list(B)) == list(range(1, m+1))
    edges = [(i, i+1, 1) for i in range(1, m)]
    for P in A, B:
        edges.extend((x, y, 0) for x, y in zip(P, P[1:]))
    return m, edges


def pins(A, B):
    m = len(A)+len(B)
    for beta in (0, 1):
        for u, v, gamma in ((1,0,0),(0,1,0),(0,0,1)):
            if (not A and u != beta) or (not B and v != beta):
                continue
            fixed = {(1, 1): beta, (m, 3): gamma}
            for P, last in ((A, u), (B, v)):
                if P:
                    fixed[P[0], 0] = beta
                    fixed[P[-1], 2] = last
            yield fixed


def fib(n):
    x, y = 0, 1
    for _ in range(n):
        x, y = y, x+y
    return x


class Boundary:
    """Crossing wires, grouped inputs and independent-set certificate."""
    def __init__(self, edges, colors):
        self.ids = [i for i, (x, y, _) in enumerate(edges) if colors[x] != colors[y]]
        self.mask = sum(1 << j for j in self.ids)
        out, inc = defaultdict(list), defaultdict(list)
        for i in self.ids:
            x, y, _ = edges[i]
            out[x].append(i)
            inc[y, colors[x]].append(i)
        self.inputs = [sum(1 << j for j in pair) for pair in inc.values() if len(pair) == 2]
        self.adj = {i: [] for i in self.ids}
        for pair in list(out.values()) + list(inc.values()):
            if len(pair) == 2:
                i, j = pair
                self.adj[i].append(j)
                self.adj[j].append(i)
        seen = set()
        self.parts = []
        for i in sorted(self.ids, key=lambda i: len(self.adj[i])):
            if i in seen:
                continue
            ring = len(self.adj[i]) == 2
            seq = []
            while i not in seen:
                seq.append(i)
                seen.add(i)
                nxt = [j for j in self.adj[i] if j not in seen]
                if not nxt:
                    break
                i = nxt[0]
            self.parts.append((seq, ring))
        self.capacity = prod(fib(len(s)+1)+fib(len(s)-1) if ring else fib(len(s)+2)
                             for s, ring in self.parts)

    def key(self, word):
        # In (a,1-c) coordinates the two equivalent cases are 00 and 11.
        w = word & self.mask
        for mask in self.inputs:
            if w & mask == mask:
                w ^= mask
        return w

    def words(self):
        # Iterative independent-set listing, no traversal multiplicities.
        order = [j for s, _ in self.parts for j in s]
        forbidden = {i: sum(1 << j for j in self.adj[i]) for i in order}
        stack = [(0, 0)]
        while stack:
            k, x = stack.pop()
            if k == len(order):
                yield x
                continue
            i = order[k]
            stack.append((k+1, x))
            if x & forbidden[i] == 0:
                stack.append((k+1, x | (1 << i)))


def regions(edges, m, *sets):
    col = [0]*(m+1)
    for k, piece in enumerate(sets, 1):
        for v in piece:
            col[v] = k
    return Boundary(edges, col)


def decide(A, B, tree, *, statistics=False):
    """Existential projection on a supplied binary partition tree."""
    m, edges = interfaces(A, B)
    records = []
    def build(t):
        if isinstance(t, int):
            assert 1 <= t <= m
            piece = {t}
            z = regions(edges, m, piece)
            records.append((piece, z, None))
        else:
            x, p = build(t[0])
            y, q = build(t[1])
            assert not x & y
            piece = x | y
            z = regions(edges, m, piece)
            records.append((piece, z, (p, q, regions(edges, m, x, y))))
        return piece, len(records)-1
    root, _ = build(tree)
    assert len(root) == m
    peak = max((join[2].capacity if join else z.capacity) for _, z, join in records)
    raw = max((len(join[2].ids) if join else len(z.ids)) for _, z, join in records)
    found = False
    for fixed in pins(A, B):
        tables = []
        for piece, z, join in records:
            ok = set()
            if not join:
                v, = piece
                for row in ROWS:
                    if any(fixed.get((v, j), bit) != bit for j, bit in enumerate(row)):
                        continue
                    w = 0
                    for j in z.ids:
                        src, _, t = edges[j]
                        w |= (row[t+2*(v == src)] ^ t) << j
                    ok.add(z.key(w))
            else:
                p, q, joint = join
                left, right = records[p][1], records[q][1]
                for w in joint.words():
                    if left.key(w) in tables[p] and right.key(w) in tables[q]:
                        ok.add(z.key(w))
            assert len(ok) <= z.capacity
            tables.append(ok)
        if tables[-1]:
            found = True
            break
    return (found, peak, raw) if statistics else found


def numerical_capacity(A, B, cut):
    """One-sided projection counts for a cut just after pair cut.
    Read a boundary selector word once on the chosen side, with the
    numerical carry at the cut included. Endpoint conditions relaxed.
    """
    m, edges = interfaces(A, B)
    sa, sb = set(), set()
    for x, y, t in edges:
        if not t and (x <= cut) != (y <= cut):
            sa.add(y)
            sb.add(x)

    def count(seq, reverse):
        # Start each cut-carry value separately. Use subset construction,
        # so internal alternatives producing the same label are identified.
        D = {1: 1, 2: 1}
        for v in seq:
            E = defaultdict(int)
            for mask, num in D.items():
                targets = defaultdict(int)
                for a, c, b, d in ROWS:
                    x, y = (d, c) if reverse else (c, d)
                    if mask & (1 << x):
                        targets[a*(v in sa), b*(v in sb)] |= 1 << y
                for h in targets.values():
                    E[h] += num
            D = E
        return sum(D.values())
    return (len(sa), count(range(cut, 0, -1), True),
            count(range(cut+1, m+1), False))


def numerical(A, B, *, statistics=False):
    """The numeric sweep. Drop internal selector equalities on the future
    side only for the necessary test. Carry recurrence remains exact.
    """
    m, edges = interfaces(A, B)
    incoming = {y: j for j, (_, y, t) in enumerate(edges) if not t}
    outgoing = {x: j for j, (x, _, t) in enumerate(edges) if not t}
    cuts = [[j for j, (x, y, t) in enumerate(edges) if not t and
             (x <= k) != (y <= k)] for k in range(m+1)]
    masks = [sum(1 << j for j in js) for js in cuts]
    bounds = [numerical_capacity(A, B, k) for k in range(m+1)]
    peak = max(min(p, q) for _, p, q in bounds)
    raw = max(1+w for w, _, _ in bounds)
    live = 0
    for fixed in pins(A, B):
        def matches(i, a, b):
            return fixed.get((i, 0), a) == a and fixed.get((i, 2), b) == b

        def suffix(k, d, w):
            possible = {d}
            for i in range(k+1, m+1):
                nxt = set()
                for a, c, b, out in ROWS:
                    if c not in possible or not matches(i, a, b):
                        continue
                    if all(j is None or not (masks[k] >> j & 1) or w >> j & 1 == value
                           for j, value in [(incoming.get(i), a), (outgoing.get(i), b)]):
                        nxt.add(out)
                possible = nxt
            return fixed[m, 3] in possible

        states = {(fixed[1, 1], 0)}
        for i in range(1, m+1):
            nxt = set()
            for carry, w in states:
                for a, c, b, d in ROWS:
                    if c != carry or not matches(i, a, b):
                        continue
                    v = w
                    for j, value in [(incoming.get(i), a), (outgoing.get(i), b)]:
                        if j is None:
                            continue
                        if masks[i-1] >> j & 1 and w >> j & 1 != value:
                            break
                        v |= value << j
                    else:
                        v &= masks[i]
                        if suffix(i, d, v):
                            nxt.add((d, v))
            states = nxt
            assert len(states) <= min(bounds[i][1:])
            live = max(live, len(states))
            if not states:
                break
        if states:
            return (True, peak, raw, live) if statistics else True
    return (False, peak, raw, live) if statistics else False


def optimum(A, B, order):
    """Minimize the largest joint (and leaf) capacity among interval trees."""
    m, edges = interfaces(A, B)
    assert sorted(order) == list(range(1,m+1))
    best = {}
    split = {}
    for size in range(1,m+1):
        for i in range(m-size+1):
            j = i+size
            if size == 1:
                best[i,j] = regions(edges,m,order[i:j]).capacity
            else:
                def cost(k):
                    join = regions(edges,m,order[i:k],order[k:j])
                    return max(best[i,k],best[k,j],join.capacity)
                best[i,j], split[i,j] = min((cost(k),k) for k in range(i+1,j))
    def recover(i,j):
        if j == i+1:
            return order[i]
        k = split[i,j]
        return recover(i,k),recover(k,j)
    return best[0,m], recover(0,m)
