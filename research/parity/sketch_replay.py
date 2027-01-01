"""Note 39. Row elimination, pinned affine sampling, and parity of pivot counts."""

from collections import Counter, defaultdict
from itertools import combinations, product


def combinations_of(rows):
    v = [0]
    for row in rows:
        v.extend([x ^ row for x in v])
    return v


def peel(rows, budget):
    coeff = combinations_of(rows)
    span, deleted = {0}, 0
    while True:
        j = next((i for i, mask in enumerate(coeff)
                  if i not in span and (mask & ~deleted).bit_count() <= budget), None)
        if j is None:
            return span, deleted
        deleted |= coeff[j]
        span |= {i ^ j for i in span}


def evaluate(rows, s):
    return sum(((mask & s).bit_count() & 1) << i for i, mask in enumerate(rows))


def subsets(mask, budget):
    bits = [i for i in range(mask.bit_length()) if mask >> i & 1]
    for k in range(budget+1):
        for chosen in combinations(bits, k):
            yield sum(1 << i for i in chosen)


def check_elimination():
    count = repeats = 0
    for rows in product(range(32), repeat=3):
        span, deleted = peel(rows, 2)
        coeff = combinations_of(rows)
        first = 0
        for word in coeff:
            if word.bit_count() <= 2:
                first |= word
        repeats += deleted != first
        dim = len(span).bit_length()-1
        assert deleted.bit_count() <= 2*dim
        assert all(not coeff[j] & ~deleted for j in span)
        # Directly enumerate images after each possible further erasure.
        for erase in subsets(31 ^ deleted, 2):
            remaining = 31 ^ (deleted | erase)
            image = Counter(evaluate(rows, s) for s in range(32) if s & ~remaining == 0)
            assert len(image) == 1 << (3-dim)
            assert len(set(image.values())) == 1
            count += 1
    assert repeats
    print(f"32,768 binary matrices, {count} image checks, {repeats} need repeated deletion")


# Distinct binary rows of D_s on ten bits. There are two independent
# complementary rows after peeling and deleting the first three bits.
ROWS = (1, 7, 120, 960)
W, PIN = peel(ROWS, 2)
assert W == {0, 1, 2, 3} and PIN == 7


def offset(y):
    return (int(y[0] == 1) | (int(y[0] == 2) << 1)
            | (int((y[1]+y[4]) % 3 == 0) << 2) | (int(y[3] == 1) << 3))


def check_sampling():
    # Five-cycle with edges oriented i -> i+1. Sample all solutions of
    # every one-defect system and all ten-bit vectors, with equal mass.
    records = defaultdict(list)
    for y in product(range(3), repeat=5):
        rem = tuple((int(i == 0)-y[i]+y[i-1]) % 3 for i in range(5))
        if sum(rem) != 1:
            continue
        v = rem.index(1)
        for s in range(1024):
            a = offset(y) ^ evaluate(ROWS, s)
            records[y[0], s & PIN, a].append((v, y, s))
    replay = totals = 0
    for (edge, pins, a), samples in records.items():
        assert len(samples) == 5*32
        assert Counter(v for v, _, _ in samples) == Counter({v: 32 for v in range(5)})
        for v in range(5):
            words = [s for u, _, s in samples if u == v]
            for mask in subsets(1023 ^ PIN, 2):
                counts = Counter(s & mask for s in words)
                assert len(counts) == 1 << mask.bit_count()
                assert len(set(counts.values())) == 1
                totals += 1
        # Pinning edge zero and edge j leaves components {1,...,j}
        # and its complement. Test replay of an edge and one binary bit.
        for j in range(1, 5):
            for value in range(3):
                left = (edge-value) % 3
                if (left if j <= 2 else (1-left) % 3) != 0:
                    continue
                for bit in range(3, 10):
                    for target in range(2):
                        matches = sum(y[j] == value and s >> bit & 1 == target
                                      for _, y, s in samples)
                        assert matches*(2*4**2) >= len(samples)
                        replay += 1
        # Sum over bits 3 and 9 with all other unpinned bits set to 0.
        # Check all edge assignments, including those outside the pins.
        for y in product(range(3), repeat=5):
            pivots = (pins, pins | 8, pins | 512, pins | 520)
            parity = sum(y[0] == edge and offset(y) ^ evaluate(ROWS, s) == a
                         for s in pivots) % 2
            assert parity == (y[0] == edge)
    print(f"{len(records)} records, {totals} conditional uniformity checks, "
          f"{replay} balanced replay tests, {len(records)*3**5} pivot sums")


def check_classes():
    # For every class on four bits, compare degree < g with degree <= g
    # by direct binary elimination on the restricted monomial tables.
    words = [sum(1 << x for x in range(16) if x & mon == mon) for mon in range(16)]
    order = sorted(range(16), key=int.bit_count)
    tight = [0]*5
    for domain in range(1, 1 << 16):
        basis = {}
        ranks = [0]*5
        for mon in order:
            row = words[mon] & domain
            while row:
                lead = row.bit_length()
                if lead not in basis:
                    basis[lead] = row
                    break
                row ^= basis[lead]
            ranks[mon.bit_count()] = len(basis)
        for g in range(1, 5):
            if ranks[g] == ranks[g-1]:
                size = domain.bit_count()
                assert ranks[g-1] == size
                bound = sum(mon.bit_count() < g for mon in order)
                assert size <= bound
                tight[g] += size == bound
    assert all(tight[1:])
    print(f"65,535 classes, tight examples for g = 1 to 4: {tight[1:]}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_classes()
    check_elimination()
    check_sampling()
