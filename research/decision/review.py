"""Independent integer and column checks for the decision-frontier note."""
from functools import lru_cache
from itertools import product
from random import Random

from frontier import balanced, decide, numerical
from lift import half


def bank(paths, x, y, c, d):
    """Check all consistent column carries for fixed external ports.

    No gadget relations, register simulation, or generated witness bits.
    Each internal selection edge is guessed only at its earlier column.
    """
    n = sum(map(len, paths))
    external, before, after = [0]*n, [0]*n, [()] * n
    starts = [[] for _ in range(n)]
    for p, a, b in zip(paths, x, y):
        external[p[0]] += a
        external[p[-1]] += b
        for u, v in zip(p, p[1:]):
            lo, hi = sorted((u, v))
            bit = 1 << (lo*2 + len(starts[lo]))
            starts[lo].append(bit)
            before[hi] |= bit
    for i, bits in enumerate(starts):
        after[i] = tuple((sum(g), len(g)) for take in product((False, True), repeat=len(bits))
                         for g in [[b for b, t in zip(bits, take) if t]])

    @lru_cache(None)
    def forward(i, carry, chosen):
        if i == n:
            return carry == d
        q = carry + external[i] + (chosen & before[i]).bit_count()
        return any(f % 2 == i % 2 and forward(i+1, f//2, (chosen & ~before[i]) | mask)
                   for mask, degree in after[i] for f in [q+degree])
    return forward(0, c, 0)


def independent_banks():
    checked = 0
    for k in (1, 2):
        bits = tuple(product((0,1), repeat=k))
        zero = (0,)*k
        for left in (True, False):
            good = {(x,y,z) for x,y,z in product(bits,bits,(0,1))
                    if (sum(x)-sum(y)-(z if left else -z)) % 3 == 0}
            paths, _, _ = half(left, zero, zero, 0, False)
            for x, y, z in product(bits,bits,(0,1)):
                assert bank(paths, x, y, 0 if left else z, z if left else 0) == ((x,y,z) in good)
                checked += 1
            for fx,fy,fz in sorted(good):
                paths, _, _ = half(left, fx, fy, fz, True)
                for x,y,z in product(bits,bits,(0,1)):
                    assert bank(paths, x, y, 0 if left else z, z if left else 0) == ((x,y,z) == (fx,fy,fz))
                    checked += 1
    print(f'{checked} full free or pinned bank tests by raw column addition')


def test_dp():
    rng = Random(13413)
    checked = 0
    positives = 0
    for m in (2, 5, 8, 11):
        for _ in range(60):
            order = list(range(1,m+1))
            rng.shuffle(order)
            t = rng.randrange(m+1)
            a,b = order[:t], order[t:]
            if any(y == x+1 for p in (a,b) for x,y in zip(p,p[1:])):
                continue
            n = 2*m+2
            def col(p):
                return [v for i in p for v in (2*i-1,2*i)]
            cycle = [0] + col(a) + [n-1] + col(b)[::-1]
            weights = [(1<<i)+(1<<j) for i,j in zip(cycle, cycle[1:]+cycle[:1])]
            target = 2*((1<<n)-1)//3
            def sums(seq):
                s = [0]
                for w in seq:
                    s += [w+x for x in s]
                return s
            mid = n//2
            rhs = set(sums(weights[mid:]))
            expected = any(target-s in rhs for s in sums(weights[:mid]))
            for _ in range(3):
                rng.shuffle(order)
                assert decide(a,b,balanced(order)) == expected
            assert numerical(a,b) == expected
            checked += 1
            positives += expected
    print(f'{checked} fresh numerical instances, {positives} yes, checked against integer subset search')


if __name__ == '__main__':
    test_dp()
    independent_banks()
