"""Guarded cycles, exhaustive controls, and an optional physical replay."""
import argparse
from collections import Counter
from itertools import combinations, product
from random import Random

from check import cubic, positive
from mod3 import discover, propagator, verify
from mod3_adaptive import extract_tree, replay_tree, search_tree, verify_tree


def gated(lengths, seed=None):
    f = []
    lo = 2
    for b, n in enumerate(lengths):
        v = list(range(lo, lo+n))
        lo += n
        g = 1 if b == 0 else -1
        for x, y in zip(v, v[1:]+v[:1]):
            f.extend([(g, x, y), (g, -x, -y)])
    if seed is not None:
        rng = Random(seed)
        p = list(range(1, lo))
        rng.shuffle(p)
        p = [x*rng.choice((-1, 1)) for x in p]
        f = [tuple(p[abs(x)-1] * (1 if x > 0 else -1) for x in c) for c in f]
        rng.shuffle(f)
    return lo-1, f


def count(n, f):
    return sum(all(any(a[abs(x)-1] == (x > 0) for x in c) for c in f)
               for a in product((False, True), repeat=n))


def vars_of(tree):
    return set() if tree is None else {tree[0]} | vars_of(tree[1]) | vars_of(tree[2])


def small():
    for lens in ((3, 3), (3, 4), (4, 4), (5, 5)):
        for seed in range(5):
            n, f = gated(lens, seed)
            witnesses = count(n, f)
            assert witnesses == sum(2 * 2**lens[1-i] for i in (0, 1) if lens[i]%2 == 0)
            rows = cubic(positive(n, f))
            assert discover(rows) is None
            found, tree = search_tree(rows)
            assert found == (witnesses == 0)
            if found:
                assert verify_tree(rows, tree) and len(vars_of(tree)) == 3
                assert verify(rows, [[1, sorted(vars_of(tree)), [0]*3, 1]])
                assert not verify_tree(rows, [tree[0], None, None])
                assert not verify_tree(rows, [tree[0], [tree[0], None, None], None])
            else:
                assert not verify_tree(rows, None)
            if lens == (3, 3):
                c, names = propagator(rows)
                for k in range(3):
                    assert all(not c(scope, (1 << (1 << k))-1)
                               for scope in combinations(sorted(names), k))
        print(lens, len(rows), witnesses, found, flush=True)


def selector_control():
    """Independently test the signed-source family for two selector bits."""
    k = 2
    m = 1 << k
    f = []
    for j in range(m):
        guard = [(-1 if j >> i & 1 else 1) * (i+1) for i in range(k)]
        a = k + 1 + 3*j
        for x, y in ((a, a+1), (a+1, a+2), (a+2, a)):
            f.extend([guard+[x,y], guard+[-x,-y]])

    def conflict(pins):
        facts = dict(pins)
        again = True
        while again:
            again = False
            for clause in f:
                if any(facts.get(abs(x)) == (x > 0) for x in clause):
                    continue
                free = [x for x in clause if abs(x) not in facts]
                if not free:
                    return True
                if len(free) == 1:
                    x = free[0]
                    facts[abs(x)] = x > 0
                    again = True
        return False

    trials = 0
    for d in range(m):
        for scope in combinations(range(1, k+3*m+1), d):
            assert not all(conflict(zip(scope, t)) for t in product((False, True), repeat=d))
            trials += 1
    assert trials == 470
    for j in range(m):
        pins = [(i+1, bool(j >> i & 1)) for i in range(k)]
        assert all(conflict(pins+[(k+1+3*j, b)]) for b in (False, True))
    print("signed scopes below four:", trials, flush=True)


def physical():
    from array import array
    from mod3_physical import compiled, layout_rows, bipartite, layout
    from mod3_weights import decode

    n, f = gated((3, 3))
    rows, m = layout_rows(cubic(positive(n, f)))
    p = bipartite(rows, m, None)[0]
    size, edges = compiled(p)
    q = array('I', (u for u, _ in edges))
    print('physical columns', size, flush=True)
    layout(q)

    def stream():
        for k in range(size-1, -1, -1):
            yield q[(k+37) % size], q[(k+38) % size]

    got = decode(size, stream())
    assert Counter(map(frozenset, got)) == Counter(map(frozenset, rows))
    assert discover(got) is None
    yes, tree = extract_tree(size, stream())
    assert yes and replay_tree(size, stream(), tree)
    print('physical verified', size, len(got), tree, flush=True)


if __name__ == '__main__':
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--physical', action='store_true')
    args = a.parse_args()
    small()
    selector_control()
    if args.physical:
        physical()
