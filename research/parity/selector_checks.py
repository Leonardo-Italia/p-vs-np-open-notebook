"""Note 36, Lemma 2 and Theorem 3. Truth tables as binary integers."""

from functools import lru_cache
from itertools import product
from random import Random


@lru_cache(maxsize=16384)
def top(n, word):
    # Subset inversion recovers every coefficient over F2.
    a = [word >> i & 1 for i in range(1 << n)]
    for bit in (1 << j for j in range(n)):
        for mask in range(len(a)):
            if mask & bit:
                a[mask] ^= a[mask ^ bit]
    return max(((i.bit_count(), i) for i in range(len(a)) if a[i]),
               default=(0, 0))


@lru_cache(maxsize=16384)
def shift(n, word, t):
    return sum((word >> (x ^ t) & 1) << x for x in range(1 << n))


def union(words):
    result = 0
    for word in words:
        result |= word
    return result


def submasks(original):
    mask = original
    while True:
        yield mask
        if not mask:
            return
        mask = (mask-1) & original


def selector(n, promise, pos, neg):
    left, right = union(pos), union(neg)
    assert not left & right & promise
    u = next((f for f in pos if promise & f), None)
    if u is None:
        return 0
    b = max((top(n, v)[0] for v in neg), default=0)
    if not b:
        assert not right
        return promise
    a = max(top(n, f)[0] for f in pos)
    s = top(n, promise)[0]
    r = promise & u
    j = top(n, r)[1]
    result = total = 0
    for t in submasks(j):
        child = promise & shift(n, r, t)
        total ^= child
        if not child:
            continue
        differences = tuple(v ^ shift(n, v, t) for v in neg)
        assert all(top(n, f)[0] < b for f in differences)
        assert not (union(differences) ^ right) & child
        result ^= selector(n, child, pos, differences)
    assert total == promise
    assert not result & ~promise and not result & right
    assert result & left == promise & left
    assert top(n, result)[0] <= (1 << b)*(s+a)-a
    return result


def support_lists(n, degree):
    # One representative list per distinct union, including the empty list.
    by_union = {0: ()}
    for f in range(1, 1 << (1 << n)):
        if top(n, f)[0] <= degree:
            for mask, family in list(by_union.items()):
                by_union.setdefault(mask | f, family+(f,))
    return by_union


def check_separators():
    n = 3
    full = 255
    for d in (1, 2):
        lists = support_lists(n, d)
        checked = 0
        for (u, a), (v, b) in product(lists.items(), repeat=2):
            # For linear lists use every promise. For quadratics use
            # the full cube and the largest promise avoiding conflict.
            cases = submasks(full ^ (u & v)) if d == 1 else [full ^ (u & v)]
            for h in cases:
                ans = selector(n, h, a, b)
                assert (u & h) & ~ans == 0 and not ans & v
                assert not ans & ~h
                assert top(n, ans)[0] <= (1 << d)*(top(n, h)[0]+d)-d
                checked += 1
        print(f"degree {d}: {len(lists)} distinct unions, {checked} separators")


def choose(n, parents, rows):
    # rows[v][path] contains forbidden tests at the deepest vertex v.
    full = (1 << (1 << n))-1
    children = {i: [] for i in range(-1, len(parents))}
    for i, p in enumerate(parents):
        assert -1 <= p < i
        children[p].append(i)
    saved = {}

    def eliminate(v, prefix):
        for bit in (0, 1):
            path = prefix+(bit,)
            failures = set(rows[v][path])
            for w in children[v]:
                failures.update(eliminate(w, path))
            failures.discard(0)
            saved[v, path] = tuple(sorted(failures))
        a, b = (saved[v, prefix+(j,)] for j in (0, 1))
        return {f & g for f in a for g in b if f & g}

    impossible = union(union(eliminate(v, ())) for v in children[-1])
    if impossible:
        return impossible, None

    answers = [0]*len(parents)

    def visit(v, prefix, h):
        a, b = (saved[v, prefix+(j,)] for j in (0, 1))
        q = selector(n, h, a, b)
        answers[v] ^= q
        for child in children[v]:
            visit(child, prefix+(0,), h ^ q)
            visit(child, prefix+(1,), q)

    for v in children[-1]:
        visit(v, (), full)
    return 0, answers


def paths(parents):
    out = []
    for i, p in enumerate(parents):
        out.append((out[p] if p >= 0 else ())+(i,))
    return out


def check_forests():
    # Test every ordered parent array on five unknowns. Independently
    # enumerate all output assignments as an oracle for feasibility.
    rng = Random(3603)
    n = 4
    full = (1 << (1 << n))-1
    x = [sum(1 << j for j in range(1 << n) if j >> i & 1) for i in range(n)]
    tests = [0, full]+x+[full ^ f for f in x]+[f & g for f, g in product(x, repeat=2)]
    feasible = impossible = 0
    for parents in product(*(range(-1, i) for i in range(5))):
        scopes = paths(parents)
        for rep in range(12):
            rows = []
            for scope in scopes:
                row = {}
                for values in product(range(2), repeat=len(scope)):
                    row[values] = [rng.choice(tests) for _ in range(rng.randrange(2+rep % 2))]
                rows.append(row)
            bad, answers = choose(n, parents, rows)
            rejected = full
            for assignment in product((0, 1), repeat=5):
                failed = 0
                for scope, row in zip(scopes, rows):
                    failed |= union(row[tuple(assignment[i] for i in scope)])
                rejected &= failed
            assert bad == rejected
            if rejected:
                assert answers is None
                impossible += 1
                continue
            feasible += 1
            for index in range(1 << n):
                for scope, row in zip(scopes, rows):
                    val = tuple(answers[i] >> index & 1 for i in scope)
                    assert not (union(row[val]) >> index & 1)
    assert feasible and impossible
    print(f"120 forests, {feasible} total systems, {impossible} failing on some input")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_separators()
    check_forests()
