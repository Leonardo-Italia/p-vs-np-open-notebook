"""Finite checks for Note 26. Standard Python, assertions required.

Coord IDs are ordinary directed edges, including internal tree edges.
Decoder inputs exclude the original labels, patterns chosen and baseline.
"""
from collections import Counter
from itertools import product
from random import Random


def words(p, n):
    return product(range(p), repeat=n)


def div(g, x, p):
    n, edges = g
    sums = [0]*n
    for (u, v), t in zip(edges, x, strict=True):
        sums[u] += t
        sums[v] -= t
    return tuple(s % p for s in sums)


def diff(a, b, p):
    return tuple((x-y) % p for x, y in zip(a, b, strict=True))


def stars(g, vertices):
    return sorted(e for e, (u, v) in enumerate(g[1])
                  if u in vertices or v in vertices)


def closed(g, vertices):
    return vertices | {v for e in stars(g, vertices) for v in g[1][e]}


class Bundle:
    def __init__(self, base, L):
        self.base, self.L = base, L
        self.n, self.edges = base
        self.owner, self.paths, self.direction = [], {}, []
        arcs, nxt = [], self.n*L

        def edge(u, v, who):
            self.owner.append(who)
            self.direction.append(e)
            arcs.append((u, v))
            return len(arcs)-1

        def tree(parent, who, labels, forward):
            nonlocal nxt
            u, nxt = nxt, nxt+1
            r = edge(parent, u, who) if forward else edge(u, parent, who)
            if len(labels) == 1:
                return {labels[0]: (u, [r])}
            k = len(labels)//2
            return {i: (leaf, [r]+path)
                    for chunk in (labels[:k], labels[k:])
                    for i, (leaf, path) in tree(u, who, chunk, forward).items()}

        labs = range(L)
        for e, (u, v) in enumerate(self.edges):
            a = [tree(u*L+i, (u, i), labs, True) for i in labs]
            b = [tree(v*L+j, (v, j), labs, False) for j in labs]
            for i, j in product(labs, repeat=2):
                start, left = a[i][j]
                end, right = b[j][i]
                join = edge(start, end, (u, i))
                self.paths[e, i, j] = left+[join]+right[::-1]
        self.fine = nxt, arcs
        for (e, i, j), path in self.paths.items():
            u, v = self.edges[e]
            assert arcs[path[0]][0] == u*L+i and arcs[path[-1]][1] == v*L+j
            assert all(arcs[r][1] == arcs[s][0] for r, s in zip(path, path[1:]))
            assert all(self.owner[r] in {(u, i), (v, j)} for r in path)

    def push(self, x, a, amounts, p):
        y = list(x)
        for e, z in amounts.items():
            u, v = self.edges[e]
            assert a[u] is not None and a[v] is not None
            for r in self.paths[e, a[u], a[v]]:
                y[r] = (y[r]+z) % p
        return tuple(y)

    def residual(self, b, x, a, p):
        q = diff(b, div(self.fine, x, p), p)
        assert all(t == 0 or (w < self.n*self.L and a[w//self.L] == w % self.L)
                   for w, t in enumerate(q))
        return tuple(q[v*self.L+i] if i is not None else 0
                     for v, i in enumerate(a))

    def baseline(self, b, a, seeds, p):
        # Balance each non-root by eliminating a rooted spanning forest.
        roots = {v*self.L+i for v, i in enumerate(a) if i is not None}
        n, g = self.fine
        adj = [[] for _ in range(n)]
        for r, (u, v) in enumerate(g):
            adj[u].append((v, r))
            adj[v].append((u, r))
        order, seen, back = sorted(roots), set(roots), {}
        for u in order:
            for v, r in adj[u]:
                if v not in seen:
                    seen.add(v)
                    order.append(v)
                    back[v] = r
        assert len(order) == n
        free = sorted(set(range(len(g)))-set(back.values()))
        x = [0]*len(g)
        for e, z in zip(free, seeds, strict=True):
            x[e] = z
        debt = list(diff(b, div(self.fine, x, p), p))
        for v in reversed(order[len(roots):]):
            r = back[v]
            i, j = g[r]
            x[r] = (debt[v] if i == v else -debt[v]) % p
            debt[i+j-v] += debt[v]
        self.residual(b, x, a, p)
        return tuple(x)


def matches(x, pattern):
    return all(x[r] == z for r, z in pattern)


def encode(B, a, x, stages, p):
    # A stage consists of positions, forcing, and the newly queried answers.
    lost, changes, tape = set(), {}, []
    for pos, z, new in stages:
        assert not changes.keys() & z.keys()
        changes.update(z)
        lost.update(pos)
        tape.append((tuple(pos[v] for v in sorted(pos)), tuple(z.values()),
                     tuple(new.values())))
    assert len(lost) == sum(len(pos) for pos, _, _ in stages)
    return (tuple(None if v in lost else i for v, i in enumerate(a)),
            B.push(x, a, changes, p), tuple(tape))


def decode(B, p, data, patterns, stats):
    partial, w, tape = data
    a, exposed, tau = list(partial), set(), {}
    trace = []
    for positions, values, answers in tape:
        for index, pattern in enumerate(patterns):
            if matches(w, pattern) and all(a[v] != i or v in exposed
                                           for v, i in (B.owner[r] for r, _ in pattern)):
                break
        else:
            raise AssertionError("no forced pattern")
        trace.append(index)
        U = set()
        for offset in positions:
            v, i = B.owner[pattern[offset][0]]
            assert a[v] is None
            U.add(v)
            a[v] = i
        z = dict(zip(stars(B.base, U), values, strict=True))
        exposed.update(closed(B.base, U))
        new = [e for e in stars(B.base, exposed) if e not in tau]
        delta = {}
        for e, r in zip(new, answers, strict=True):
            u, v = B.edges[e]
            tau[e] = r
            if a[u] is None or a[v] is None:
                assert e not in z
                stats['skip'] += 1
            else:
                delta[e] = r-z.get(e, 0)
                stats['replaced'] += bool(delta[e])
        w = B.push(w, a, delta, p)
    assert None not in a
    return tuple(a), B.push(w, a, {e: -z for e, z in tau.items()}, p), tuple(trace)


def switch(B, p, b, a, x, patterns, stats, replay=False):
    """Output complete leaf paths. No legality pruning at any level."""
    m = len(B.edges)
    q = B.residual(b, x, a, p)
    cache = {}

    def first(exposed, tau):
        for j, pat in enumerate(patterns):
            pos = {v: k for k, (r, _) in enumerate(pat)
                   for v, i in [B.owner[r]] if v not in exposed and a[v] == i}
            scope = stars(B.base, pos)
            for vals in words(p, len(scope)):
                z = dict(zip(scope, vals))
                if any(e in tau and tau[e] != t for e, t in z.items()):
                    continue
                sums = div(B.base, [z.get(i, 0) for i in range(m)], p)
                if any(q[v] != sums[v] for v in pos):
                    continue
                if matches(image(tau | z), pat):
                    return j, pos, z
        return None

    def image(y):
        key = tuple(y.get(i, 0) for i in range(m))
        if key not in cache:
            cache[key] = B.push(x, a, y, p)
        return cache[key]

    def visit(exposed, tau, stages, trace):
        step = first(exposed, tau)
        if step is None or not step[1]:
            yield tau, int(step is None)
            return
        j, pos, z = step
        E = closed(B.base, set(pos)) | exposed
        fresh = [e for e in stars(B.base, E) if e not in tau]
        for vals in words(p, len(fresh)):
            ans = dict(zip(fresh, vals))
            history = stages+[(pos, z, ans)]
            path, indices = tau | ans, trace+(j,)
            if replay:
                data = encode(B, a, x, history, p)
                B.residual(b, data[1], data[0], p)
                assert decode(B, p, data, patterns, stats) == (a, x, indices)
                stats['decoded'] += 1
                stats['multi'] += len(history) > 1
                stats['shared'] += bool(tau.keys() & z.keys())
                stats['many'] += len(pos) > 1
            if matches(image(path), patterns[j]):
                yield path, 0
            else:
                yield from visit(E, path, history, indices)

    return list(visit(set(), {}, [], ()))


def audit_line(p):
    # Lines of length two and three. Baselines for the shorter one are
    # enumerated independently via all matrices of joining-edge flows.
    stats = Counter()
    rng = Random(31+p)
    for n in (3, 4):
        B = Bundle((n, [(i, i+1) for i in range(n-1)]), 2)
        b = tuple(int(i == 2) for i in range(B.fine[0]))
        free = len(B.fine[1])-B.fine[0]+n
        end = [B.paths[0, i, 0][0] for i in range(2)]
        far = [B.paths[1, 0, i][-1] for i in range(2)]
        near = [B.paths[1, i, 0][0] for i in range(2)]
        tests = [[((r, 0),) for r in end[:1]+far[:1]],
                 [((end[0], 0), (near[1], 0)),
                  ((end[1], 0), (near[0], 1)),
                  ((B.paths[1, 0, 0][2], 0), (far[1], 1))],
                 [((r, 1),) for r in end[::2]+far+near]]
        for a in words(2, n):
            if n == 3:
                matrices = set()
                for z in words(p, 8):
                    rows = [[sum(z[4*j+2*i:4*j+2*i+2]) for i in range(2)]
                            for j in (0, 1)]
                    cols = [[z[4*j+i]+z[4*j+i+2] for i in range(2)] for j in (0, 1)]
                    charges = rows[0]+[r-c for r, c in zip(rows[1], cols[0])]
                    charges += [-c for c in cols[1]]
                    if all((t-b[v]) % p == 0 or a[v//2] == v % 2
                           for v, t in enumerate(charges)):
                        matrices.add(z)
                assert len(matrices) == p**free
                seeds = words(p, free)
            else:
                seeds = [tuple(rng.randrange(p) for _ in range(free)) for _ in range(12)]
            for seed in seeds:
                x = B.baseline(b, a, seed, p)
                if n == 3:
                    matrices.remove(tuple(x[B.paths[e, i, j][2]]
                                          for e in range(2) for i, j in words(2, 2)))
                stats['draws', n] += 1
                q = B.residual(b, x, a, p)
                assert sum(q) % p == 1
                for pats in tests:
                    leaves = switch(B, p, b, a, x, pats, stats, True)
                    # Direct arithmetic on every coarse point, including
                    # points that violate some of the rows.
                    for y in words(p, n-1):
                        z = B.push(x, a, dict(enumerate(y)), p)
                        wrong = diff(q, div(B.base, y, p), p)
                        missing = diff(b, div(B.fine, z, p), p)
                        assert all(t == (wrong[v//2] if v < 2*n and a[v//2] == v % 2
                                         else 0) for v, t in enumerate(missing))
                        (path, out), = [(tr, out) for tr, out in leaves
                                       if all(y[e] == t for e, t in tr.items())]
                        if out == 0:
                            assert any(matches(z, pat) and all(
                                r not in B.paths[B.direction[r], a[B.direction[r]],
                                                 a[B.direction[r]+1]] or
                                B.direction[r] in path for r, _ in pat) for pat in pats)
                        else:
                            for pat in pats:
                                if matches(z, pat):
                                    assert any(a[v] == i and wrong[v]
                                               for v, i in (B.owner[r] for r, _ in pat))
                        stats['points'] += 1
                if n == 3 and not matrices:
                    assert seed == (p-1,)*free
            if n == 3:
                assert not matrices
    assert min(stats[k] for k in ('skip', 'multi', 'many', 'shared', 'replaced')) > 0
    print("line", p, "exhaustive", stats['draws', 3], "sampled", stats['draws', 4],
          "points", stats['points'], "prefixes", stats['decoded'],
          "multistage", stats['multi'], "multiple owners", stats['many'],
          "skipped updates", stats['skip'], "shared edges", stats['shared'])



def small_base():
    return 7, [(0, 1), (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 2)]


def negative_control(p):
    # A naive variant queries only the star of U. Two successive forcing
    # prescriptions then clash even if the actual answers are legal.
    B = Bundle(small_base(), 2)
    a = (0,)*7
    unit = tuple(int(i == 6) for i in range(B.fine[0]))
    x = (0,)*len(B.fine[1])
    q = B.residual(unit, x, a, p)
    first, second = B.paths[0, 0, 0][0], B.paths[2, 0, 0][0]
    assert [B.owner[r] for r in (first, second)] == [(0, 0), (1, 0)]
    z1, z2 = {0: 0, 1: 0}, {0: 1, 1: p-1, 2: 0}
    assert [sorted(z1), sorted(z2)] == [stars(B.base, {0}), stars(B.base, {1})]
    for v, z, r in [(0, z1, first), (1, z2, second)]:
        inc = div(B.base, [z.get(i, 0) for i in range(8)], p)
        assert inc[v] == q[v] and B.push(x, a, z, p)[r] == 0
    assert B.push(x, a, z2, p)[first] == 1
    assert z1[0] != z2[0] and z1[1] != z2[1]
    # The correction at 3 lies on the intact five-cycle.
    legal = [1, p-1]+[0]*6
    assert diff(q, div(B.base, legal, p), p) == (0, 0, 0, 1, 0, 0, 0)
    assert 1 in closed(B.base, {0})
    print("neighbor omission", p, "incompatible forces", z1, z2)


def evaluate(tree, y):
    (result,) = [t for tr, t in tree if all(y[e] == v for e, v in tr.items())]
    return result


def tower(p):
    """Two genuine expansions. The small test chooses inputs after the draw
    to force nonconstant gates and check the deterministic implications.
    No estimate of the success probability is inferred.
    """
    base = small_base()
    low = Bundle(base, 2)
    high = Bundle(low.fine, 2)
    rng = Random(p+50)
    stats = Counter()

    def sample(B, b):
        a = tuple(rng.randrange(B.L) for _ in range(B.n))
        free = len(B.fine[1])-B.fine[0]+B.n
        x = B.baseline(b, a, (rng.randrange(p) for _ in range(free)), p)
        return a, x, B.residual(b, x, a, p)

    # The five possible correction vertices lie on the untouched cycle.
    all_defects = [(y, div(base, y, p)) for y in words(p, len(base[1]))]
    for _ in range(4):
        b = tuple(int(i == 0) for i in range(high.fine[0]))
        h, w, midcharge = sample(high, b)
        a, x, q = sample(low, midcharge)

        def coordinate(B, labels, e):
            u, v = B.edges[e]
            return B.paths[e, labels[u], labels[v]][0]

        i, j = [coordinate(low, a, e) for e in (0, 1)]
        r, s = [coordinate(high, h, e) for e in (i, j)]
        zero = (x[i]+w[r]) % p
        linked = (q[0]+x[j]+w[s]) % p
        wrong = (linked+1) % p
        # g is the conjunction of two disequalities. k forbids a pair
        # incompatible with the selected center row.
        g = switch(high, p, b, h, w, [((r, zero),), ((s, linked),)], stats)
        k = switch(high, p, b, h, w, [((r, zero), (s, wrong))], stats)
        assert k == [({}, 1)] and {t for _, t in g} == {0, 1}
        assert all(low.owner[e][0] == 0 for path, _ in g for e in path)
        g_false = [tuple(tr.items()) for tr, t in g if not t]
        g_true = [tuple(tr.items()) for tr, t in g if t]
        k_false = [tuple(tr.items()) for tr, t in k if not t]
        # Product, complement product, definition RHS, short and long
        # defining clauses and Boolean clash, each switched separately.
        x0, x1 = x[i], (x[j]+q[0]) % p
        l_false = [((i, x0),), ((j, x1),)]
        l_true0 = [((i, v),) for v in range(p) if v != x0]
        lists = [g_false+k_false, g_true+k_false, l_false, g_false+l_true0,
                 g_true+l_false, g_true+g_false]
        switched = [switch(low, p, midcharge, a, x, ls, stats) for ls in lists]
        assert all(set(tr) <= {0, 1, 2} for tree in switched for tr, _ in tree)
        points = []
        for u in range(2, 7):
            corrected = tuple((v-(j == u)) % p for j, v in enumerate(q))
            sols = [y for y, row in all_defects if row == corrected]
            assert len(sols) == p**2
            points.append({y[:3] for y in sols})
            for y in sols:
                z = low.push(x, a, dict(enumerate(y)), p)
                fine = high.push(w, h, dict(enumerate(z)), p)
                residual = diff(b, div(high.fine, fine, p), p)
                bad = 2*u+a[u]
                assert [v for v, t in enumerate(residual) if t] == [2*bad+h[bad]]
                val = int(fine[r] != zero and fine[s] != linked)
                assert evaluate(g, z) == val and evaluate(k, z) == 1
                assert not (fine[r] == zero and fine[s] == wrong)
                want = [val, 1-val, val, 0, 0, 0]
                assert [evaluate(tree, y) for tree in switched] == want
                stats['legal'] += 1
                stats['gate true'] += val
        assert all(P == points[0] for P in points) and len(points[0]) == p
        # A nonlegal point disagrees with k. Ordinary global truth-table
        # equivalence would be the wrong test for this switch.
        y = (0, (q[0]+1) % p)+(0,)*6
        z = low.push(x, a, dict(enumerate(y)), p)
        fine = high.push(w, h, dict(enumerate(z)), p)
        assert evaluate(k, z) == 1 and (fine[r], fine[s]) == (zero, wrong)
        stats['nonlegal'] += 1
    assert 0 < stats['gate true'] < stats['legal']
    print("two levels", p, "vertices", base[0], low.fine[0], high.fine[0],
          "corrected solutions", stats['legal'], "gate true", stats['gate true'],
          "off-scope disagreements", stats['nonlegal'])


def stress(p):
    """Fixed-seed lists on a cycle with a parallel edge, asymmetric trees."""
    rng = Random(p+404)
    B = Bundle((6, [(0, 1), (2, 1), (2, 3), (3, 4), (5, 4), (5, 0),
                    (1, 0)]), 3)
    free = len(B.fine[1])-B.fine[0]+B.n
    stats = Counter()
    for _ in range(10):
        b = [rng.randrange(p) for _ in range(B.fine[0])]
        b[0] = (1-sum(b[1:])) % p
        a = tuple(rng.randrange(B.L) for _ in range(B.n))
        x = B.baseline(b, a, (rng.randrange(p) for _ in range(free)), p)
        # These diagnostic lists deliberately follow selected paths to
        # exercise overlapping stages. A singleton may be off its path.
        pats = []
        for vertex in (3, 0, 5, 1):
            e = rng.choice(stars(B.base, {vertex}))
            u, v = B.edges[e]
            r = rng.choice([r for r in B.paths[e, a[u], a[v]]
                            if B.owner[r][0] == vertex])
            pats.append(((r, rng.randrange(p)),))
        for _ in range(4):
            coords = rng.sample(range(len(x)), 3)
            pats.append(tuple((r, rng.randrange(p)) for r in coords))
        out = switch(B, p, b, a, x, pats, stats, True)
        assert sum(p**(len(B.edges)-len(path)) for path, _ in out) == p**len(B.edges)
    assert stats['multi'] and stats['replaced']
    print("three labels", p, "prefixes", stats['decoded'],
          "multistage", stats['multi'], "skipped updates", stats['skip'])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for prime in (2, 3):
        audit_line(prime)
        negative_control(prime)
        tower(prime)
        stress(prime)
