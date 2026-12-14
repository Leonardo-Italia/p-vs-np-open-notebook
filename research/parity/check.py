"""Independent finite tests for Note 13. Run with Python >=3.10, without -O."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("assertions are required")


def positive(n, formula):
    """Signed CNF to positive exact-one triples. Literals are signed, 1-based."""
    zero, one = 2*n, 2*n+1
    out = [(zero, zero, one)] + [(i, n+i, zero) for i in range(n)]
    name = one + 1
    def lit(j):
        return abs(j)-1 + (j < 0)*n
    for row in formula:
        assert 1 <= len(row) <= 3 and all(1 <= abs(i) <= n for i in row)
        row = list(row) + [row[-1]]*(3-len(row))
        us = tuple(range(name, name+3))
        name += 3
        out.append(us)
        for i, u in enumerate(us):
            for other in [-row[i], *row[:i]]:
                out.append((u, lit(other), name))
                name += 1
    assert len(out) == 1+n+7*len(formula)
    return out


def cubic(source):
    """First row E(F,F,T), T occurs only once. Variable numbers are 0-based."""
    C = len(source)
    occ = [v for row in source for v in row]
    assert occ[0] == occ[1] and occ.count(occ[2]) == 1
    groups = defaultdict(list)
    for i, v in enumerate(occ):
        groups[v].append(i)
    rows = [(i, i+1, i+2) for i in range(0, 3*C, 3)]
    a = range(3*C, 6*C)
    b = range(6*C, 9*C)
    end = 12*C-1
    for idx in groups.values():
        for i, j in zip(idx, idx[1:]+idx[:1]):
            rows += [(i, a[i], b[i]), (end if i == 2 else j, a[i], b[i])]
    prev = 2
    for j in range(C):
        i = 3*j
        z, w, t = range(9*C+i, 9*C+i+3)
        rows += [(prev, z, w), (t, z, w), (t, a[i], b[i+2]),
                 (b[i], b[i+1], z), (a[i+1], a[i+2], w)]
        prev = t
    assert prev == end and len(rows) == 12*C
    assert all(len(set(row)) == 3 for row in rows)
    assert Counter(v for row in rows for v in row) == {i: 3 for i in range(12*C)}
    return rows


def solve(rows):
    """Generic exact-one search, independent of variable roles and gadget layout."""
    def visit(values):
        while True:
            before = len(values)
            for row in rows:
                need = 1 - sum(values.get(i, 0) for i in row)
                free = [i for i in row if i not in values]
                if not 0 <= need <= len(free):
                    return
                if need in (0, len(free)):
                    values.update((i, int(need > 0)) for i in free)
            if len(values) == before:
                break
        for row in rows:
            for i in row:
                if i not in values:
                    for x in (0, 1):
                        yield from visit({**values, i: x})
                    return
        yield values
    yield from visit({})


def source_check():
    rng = Random(184)
    signed = direct = cubic_total = odd = 0
    for n, formula in [(0, []), (1, []), (1, [(1,), (-1,)]),
                       (2, [(1, -2)])] + [
            (n, [tuple(rng.choice((-1, 1))*rng.randint(1, n)
                       for _ in range(rng.randint(1, 3)))
                 for _ in range(rng.randint(0, 6))])
            for n in range(1, 6) for _ in range(28)]:
        truth = Counter(x for x in product((0, 1), repeat=n)
                        if all(any(x[abs(j)-1] == int(j > 0) for j in row)
                               for row in formula))
        src = positive(n, formula)
        occ = [i for row in src for i in row]
        old = list(solve(src))
        assert Counter(tuple(v[i] for i in range(n)) for v in old) == truth
        new = list(solve(cubic(src)))
        assert Counter(tuple(v[i] for i in occ) for v in old) == Counter(
            tuple(v[j] for j in range(len(occ))) for v in new)
        signed += 1
        odd += len(new) % 2
        cubic_total += len(new)
    # All ordered pairs of clauses in three names, repeated occurrences included.
    for p in product(range(3), repeat=6):
        src = [(3, 3, 4), p[:3], p[3:]]
        names = sorted(set(p))
        exp = Counter((0, 0, 1)+x for w in product((0, 1), repeat=len(names))
                      for x in [tuple(w[names.index(i)] for i in p)]
                      if sum(x[:3]) == sum(x[3:]) == 1)
        got = Counter(tuple(v[j] for j in range(9)) for v in solve(cubic(src)))
        assert got == exp
        direct += 1
    print(f"source: {signed} signed formulas ({odd} odd, {cubic_total} witnesses), "
          f"{direct} positive cases")


# All indices in a block are local, in increasing order of bit significance.
PIN = (2, 1, 4, 3, 6, 7, 10, 9, 8, 11, 0, 5)
SWAP = ((2, 1, 4, 3, 10, 9), (6, 7, 8, 11, 0, 5))
CROSS = (14, 17, 16, 5, 10, 9, 6, 7, 8, 15, 12, 13, 0, 11, 4, 3, 2, 1)
SMALL, LARGE = [tuple(j for i in order for j in (2*i, 2*i+1))
                for order in [(6, 5, 4, 3, 2, 1, 0, 7),
                              (5, 10, 0, 9, 8, 3, 7, 6, 4, 2, 1)]]
B = (0, 9, 10, 7, 8, 5, 6, 3, 4, 1, 2, 11)
H = (0, 5, 6, 3, 4, 1, 2, 15, 16, 13, 14, 11, 12, 9, 10, 7, 8, 17)


def halves(weights):
    sums = [0]
    for w in weights:
        sums += [x+w for x in sums]
    return sums


@lru_cache(None)
def table(paths, phase=0):
    """All boundary rows and internal masks via two integer subset-sum lists."""
    n = sum(map(len, paths))
    assert sorted(x for p in paths for x in p) == list(range(n))
    assert all((x-y) % 2 for p in paths for x, y in zip(p, p[1:]))
    target = sum((phase ^ (i % 2)) << i for i in range(n))
    weights = [(1 << a)+(1 << b) for p in paths for a, b in zip(p, p[1:])]
    cut = len(weights)//2
    low = defaultdict(list)
    for k, w in enumerate(halves(weights[:cut])):
        low[w].append(k)
    high = halves(weights[cut:])
    edges = [j for p in paths for j in (p[0], p[-1])]
    out = {}
    for key in product(range(2), repeat=2+len(edges)):
        c, d, *bits = key
        want = target+(d << n)-c-sum(b << j for b, j in zip(bits, edges))
        masks = sorted(k+(j << cut) for j, w in enumerate(high)
                       for k in low.get(want-w, ()))
        if masks:
            out[key] = masks
    return out


def templates():
    bits = range(2)
    for paths, expected in [
        ((PIN,), {(0, 0, b, b) for b in bits}),
        (SWAP, {(0, 0, a, b, b, a) for a, b in product(bits, repeat=2)}),
        *[ ((p,), {(c, c, b, b) for b, c in product(bits, repeat=2)})
           for p in (CROSS, CROSS[::-1]) ]]:
        for s in bits:
            rows = table(paths, s)
            assert set(rows) == {tuple(x ^ s for x in key) for key in expected}
            assert all(len(m) == 1 for m in rows.values())
    for p in (SMALL, LARGE):
        assert p[0] != 0 and all(y != x+1 for x, y in zip(p[1::2], p[2::2]))
        for t in bits:
            expected = {(c ^ (1-t), d ^ t, a ^ (1-t), b ^ t)
                        for c, d, a, b in product(bits, repeat=4)
                        if c+a+b == t+2*d}
            assert {k: len(v) for k, v in table((p,), 1).items()} == dict.fromkeys(expected, 1)
    assert table((B,)) == {(0, 0, 0, 0): [390, 1560],
                           (0, 0, 1, 1): [97], (1, 0, 0, 1): [97]}
    assert table((H,)) == {(0, 0, 0, 0): [24984, 99864]}
    print("templates: both phases of pin/swap/cross, both encodings, B and H")


def cycle(p):
    return zip(p, p[1:]+p[:1])


def layout(p):
    """Verify all final promises. Build a proper two-page coloring from scratch."""
    n = len(p)
    assert n >= 6 and n % 2 == 0 and sorted(p) == list(range(n))
    assert all((i-j) % 2 for i, j in cycle(p))
    assert {min(i, j) for i, j in cycle(p) if abs(i-j) == 1} == set(range(1, n-1, 2))
    # This implies degree 3 and excludes the top pair, hence all weights are strict.
    # Chords (2j,2j+1) along the selector cycle. At a close, all newer
    # active chords need the same color, opposite to the one now closing.
    # Store contiguous same-color groups as linked stacks (bottom, top).
    half = n//2
    adj = [[] for _ in range(half)]
    prev, groups = [-2]*half, []
    def constrain(i, j, delta):
        adj[i].append((j, delta))
        adj[j].append((i, delta))
    for v in p:
        j = v//2
        if prev[j] == -2:
            prev[j] = -1
            groups.append((j, j))
            continue
        above = None
        while groups[-1][1] != j:
            lo, hi = groups.pop()
            if above is not None:
                constrain(hi, above[0], 0)
                prev[above[0]] = hi
                hi = above[1]
            above = (lo, hi)
            assert groups, "nonplanar chord pattern"
        lo, _ = groups.pop()
        if lo != j:
            groups.append((lo, prev[j]))
        if above:
            constrain(j, above[1], 1)
            groups.append(above)
    assert not groups
    side = [-1]*half
    for j in range(half):
        if side[j] >= 0:
            continue
        side[j] = 0
        work = [j]
        while work:
            k = work.pop()
            for h, delta in adj[k]:
                x = side[k] ^ delta
                if side[h] < 0:
                    side[h] = x
                    work.append(h)
                assert side[h] == x
    # Independent certificate check. Each page must be properly nested.
    pages, seen = [[], []], bytearray(half)
    for v in p:
        j = v//2
        stack = pages[side[j]]
        if not seen[j]:
            seen[j] = 1
            stack.append(j)
        else:
            assert stack.pop() == j
    assert pages == [[], []]


def neighbors(p):
    adj = [[] for _ in p]
    for x, y in cycle(p):
        adj[x].append(y)
        adj[y].append(x)
    return adj


def guarded(p, adj, s):
    """Evaluate A*s + Delta*h = 1 and guards, without inspecting carries."""
    h = 0
    for i in range(1, len(s)):
        a, = [s[x//2] for x in adj[2*i-1] if x != 2*i]
        h ^= 1 ^ s[i-1] ^ s[i] ^ a
        if (s[i] and a) or (h and not a):
            return False
    u, v = [s[x//2] for x in adj[len(p)-1]]
    return bool((s[-1] ^ u ^ v ^ h) and not (u and v))


def projected(p, pins):
    """Integer witness count by numerical sweep, no knowledge of tile boundaries."""
    adj = neighbors(p)
    # At even vertices the s bit lives on the nonshared selector edge.
    bit = {}
    for j, v in enumerate(pins):
        assert v % 2 == 0 and v != 0
        w, = [x for x in adj[v] if x != v-1]
        bit[min(v, w), max(v, w)] = 1 << j
    states = Counter({(0, (), 0): 1})
    for v, nb in enumerate(adj):
        nxt = Counter()
        later = [w for w in nb if w > v]
        for (c, waiting, mask), count in states.items():
            partial = c + sum(b for w, b in waiting if w == v)
            rest = tuple(x for x in waiting if x[0] != v)
            for choice in product((0, 1), repeat=len(later)):
                d, t = divmod(partial+sum(choice), 2)
                if t == v % 2:
                    m = mask + sum(b*bit.get((v, w), 0) for w, b in zip(later, choice))
                    nxt[d, rest+tuple(zip(later, choice)), m] += count
        states = nxt
    return Counter({m: count for (d, w, m), count in states.items() if d == 0 and not w})


def all_small():
    # Generate both chains by splitting a permutation and identify reversal.
    tested = positive_cases = 0
    for n in range(6, 16, 2):
        m = n//2-1
        def ports(q):
            return tuple(x for i in q for x in (2*i+1, 2*i+2))
        for perm in permutations(range(m)):
            for k in range(m+1):
                a, b = perm[:k], perm[k:]
                if a > b:
                    continue
                p = (0,)+ports(a)+(n-1,)+ports(b)[::-1]
                if sum(abs(i-j) == 1 for i, j in cycle(p)) != m:
                    continue
                # Independent quadratic crossing test.
                chords = [sorted([p.index(i), p.index(i+1)]) for i in range(0, n, 2)]
                conflicts = [(i, j) for i, (a1, a2) in enumerate(chords)
                             for j, (b1, b2) in enumerate(chords) if a1 < b1 < a2 < b2]
                if not any(all(v[i] != v[j] for i, j in conflicts)
                           for v in product(range(2), repeat=m+1)):
                    continue
                layout(p)
                weights = [(1 << i)+(1 << j) for i, j in cycle(p)]
                target = 2*((1 << n)-1)//3
                assert max(weights) < target and len(set(weights)) == n
                counts = Counter(halves(weights[:n//2]))
                answer = sum(counts[target-x] for x in halves(weights[n//2:]))
                adj = neighbors(p)
                assert answer == sum(guarded(p, adj, s)
                                     for s in product(range(2), repeat=n//2))
                tested += 1
                positive_cases += int(answer > 0)
    print(f"small planar layouts up to 14 columns: {tested}, {positive_cases} positive")


def families():
    adj = neighbors(B)
    s_words = [x for x in product((0, 1), repeat=6) if guarded(B, adj, x)]
    assert {x[1:3] for x in s_words} == {(0, 1), (1, 0), (0, 0)}
    assert projected(B, [2, 4]) == {0: 1, 1: 1, 2: 1}
    for r in range(1, 11):
        p = tuple(12*i+v for i, q in enumerate([B]*(r-1)+[H]) for v in q)
        layout(p)
        pins = [12*i+v for i in range(r) for v in (
            (2, 4, 8, 10) if i < r-1 else (8, 10, 14, 16))]
        expect = {sum(w << (4*i) for i, w in enumerate(d)): 1
                  for d in product((5, 10), repeat=r)}
        assert projected(p, pins) == expect
        if r <= 2:
            adj = neighbors(p)
            assert Counter(sum(x[v//2] << j for j, v in enumerate(pins))
                           for x in product((0, 1), repeat=len(p)//2)
                           if guarded(p, adj, x)) == expect
    for q in B, H:
        layout(q)
        n = len(q)
        target = 2*((1 << n)-1)//3
        weights = [(1 << x)+(1 << y) for x, y in cycle(q)]
        assert len(set(weights)) == n and max(weights) < target
        assert halves(weights).count(target) == (3 if q == B else 2)
    print("physical signatures: B and H by integer sums, guarded checks at 12, 18, 30; "
          "unsegmented sweep r=1..10")


def reduce_vector(v, basis):
    while v:
        p = v.bit_length()-1
        if p not in basis:
            basis[p] = v
            return
        v ^= basis[p]


def growth(v, n, depth):
    # A vector is packed in 2^n bits. Index i is the subset of occupied modes.
    allbits = (1 << (1 << n))-1
    low = [allbits // ((1 << (1 << j))+1) for j in range(n)]
    span = {}
    reduce_vector(v, span)
    sizes = [len(span)]
    for _ in range(depth):
        for x in list(span.values()):
            for j, mask in enumerate(low):
                reduce_vector((x & mask) << (1 << j), span)
                reduce_vector((x >> (1 << j)) & mask, span)
        sizes.append(len(span))
    return sizes


def signature(n, m, graph):
    """Principal Pfaffians over F2 by recursive matching enumeration."""
    @lru_cache(None)
    def pf(s):
        if not s:
            return 1
        root = s & -s
        others = s ^ root
        t, value = others & graph[root.bit_length()-1], 0
        while t:
            j = t & -t
            t ^= j
            value ^= pf(others ^ j)
        return value
    return sum(pf((x << m)+(1 << m)-1) << x for x in range(1 << n))


def ranks():
    for r in range(1, 4):
        v = sum(1 << sum(w << (4*i) for i, w in enumerate(d))
                for d in product((5, 10), repeat=r))
        coeff = [1]
        for _ in range(r):
            coeff = [a+8*b+7*c for a, b, c in
                     zip(coeff+[0, 0], [0]+coeff+[0], [0, 0]+coeff)]
        assert growth(v, 4*r, 2*r) == [sum(coeff[:i+1]) for i in range(2*r+1)]
    rng = Random(37)
    tested = 0
    for n, m in [(4, 0), (4, 1), (5, 3), (6, 4)]:
        edges = list(combinations(range(n+m), 2))
        choices = (range(1 << len(edges)) if n+m <= 5 else
                   [rng.getrandbits(len(edges)) for _ in range(100)])
        for w in choices:
            g = [0]*(n+m)
            for i, (a, b) in enumerate(edges):
                if w >> i & 1:
                    g[a] |= 1 << b
                    g[b] |= 1 << a
            v = signature(n, m, g)
            sizes = growth(v, n, n)
            assert sizes == [int(bool(v))*sum(comb(n, j) for j in range(d+1))
                             for d in range(n+1)]
            tested += 1
    print(f"filtered ranks: products r=1..3, {tested} binary Pfaffian signatures")


def paired_pins():
    """Check Theorem 3's support, collision budget and rank-one triple rule."""
    n = 12
    def circuit(s):
        ge = [True, False, False, False, False]
        for bit in s:
            ge = [True]+[ge[j] or (bit and ge[j-1]) for j in range(1, 5)]
        rainbow = all(any(s[i:i+4]) for i in (0, 4, 8))
        return not ge[1] or (ge[3] and not ge[4] and not rainbow)
    accept = [s for s in product(range(2), repeat=n) if circuit(s)]
    assert Counter(map(sum, accept)) == {0: 1, 3: 156}
    triples = {tuple(i for i, x in enumerate(s) if x) for s in accept if sum(s)}
    missing = set(combinations(range(n), 3))-triples
    assert len(missing) == 64 and all(len({i//4 for i in tri}) == 3 for tri in missing)
    for i, j in combinations(range(n), 2):
        assert len({(s[i], s[j]) for s in accept}) == 4
    budget = 0
    for i in range(n):
        edges = [set(t)-{i} for t in missing if i in t]
        assert len(edges) == 16
        assert all(len({i//4, a//4, b//4}) == 3 for a, b in edges)
        budget += len(set.union(*edges))//2
    assert budget == 48 < len(missing)
    # A nonzero rank-one 2x2 block is u*v^t. Exhaust all six vectors.
    tested = 0
    for dirs in product((1, 2, 3), repeat=6):
        g = [0]*6
        for i, j, a, b in [(0, 1, 0, 2), (0, 2, 1, 4), (1, 2, 3, 5)]:
            for x, y in product(range(2), repeat=2):
                if (dirs[a] >> x & 1) and (dirs[b] >> y & 1):
                    g[2*i+x] |= 1 << (2*j+y)
                    g[2*j+y] |= 1 << (2*i+x)
        value = signature(6, 0, g) >> 63
        assert value == int(all(dirs[k] != dirs[k+1] for k in (0, 2, 4)))
        tested += 1
    print(f"paired pins: 4096 inputs, {len(accept)} accepted, "
          f"{len(missing)} forbidden triples vs budget {budget}, {tested} rank-one tests")


if __name__ == "__main__":
    source_check()
    templates()
    all_small()
    families()
    ranks()
    paired_pins()
