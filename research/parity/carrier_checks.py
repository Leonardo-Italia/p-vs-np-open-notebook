"""Note 35, Lemma 2. Point-set checks with exact binary linear algebra."""

from fractions import Fraction
from math import comb

V = 4
POINTS = 1 << V
FULL = (1 << POINTS)-1
COLUMNS = [[sum(1 << x for x in range(POINTS) if x & mask == mask)
            for mask in range(POINTS) if mask.bit_count() <= degree]
           for degree in range(V+1)]


def kernel(columns, subset):
    # Return full truth tables for a basis of functions vanishing on subset.
    # Eliminate keeping track of unrestricted truth tables, not coefficients.
    pivots = {}
    out = []
    for table in columns:
        while table & subset:
            top = (table & subset).bit_length()
            if top not in pivots:
                pivots[top] = table
                break
            table ^= pivots[top]
        else:
            assert table
            out.append(table)
    return out


def rank_table(columns):
    # Independent row implementation of the restriction ranks.
    rows = [sum(1 << j for j, t in enumerate(columns) if t >> i & 1)
            for i in range(POINTS)]
    ranks = bytearray(FULL+1)
    for subset in range(1, FULL+1):
        left = subset
        pivots = {}
        while left:
            row = rows[left.bit_length()-1]
            left ^= 1 << (left.bit_length()-1)
            while row:
                lead = row.bit_length()
                if lead not in pivots:
                    pivots[lead] = row
                    break
                row ^= pivots[lead]
        ranks[subset] = len(pivots)
    return ranks


def degree(table):
    # Boolean Mobius inversion.
    coeff = [(table >> x) & 1 for x in range(POINTS)]
    for bit in (1, 2, 4, 8):
        for x in range(POINTS):
            if x & bit:
                coeff[x] ^= coeff[x ^ bit]
    return max(i.bit_count() for i, a in enumerate(coeff) if a)


def polynomial_checks():
    ranks = [rank_table(col) for col in COLUMNS]
    counts = [len(c) for c in COLUMNS]
    for subset in range(1, FULL+1):
        assert ranks[V][subset] == subset.bit_count()
        for j in range(1, V+1):
            assert ranks[j][subset]*counts[j-1] <= ranks[j-1][subset]*counts[j]

    total = strict = rounds = nonempty = 0
    for e, r in ((1, 2), (2, 3)):
        for subset in range(1, FULL+1):
            basis = kernel(COLUMNS[e], subset)
            assert len(basis) == counts[e]-ranks[e][subset]
            error = 0
            for g in basis:
                assert not g & subset
                error |= g
            strict += int((FULL ^ error) != subset)
            nonempty += bool(error)
            # Select q by minimizing remaining rank over ALL linear combinations.
            choices = [0]
            for g in basis:
                choices += [g ^ q for q in choices]
            target = ranks[r][subset]
            steps = 0
            approx = FULL
            while ranks[r][error] >= target:
                old = error
                q = min(choices, key=lambda a: ranks[r][old & ~a])
                error &= ~q
                approx &= ~q
                gain = ranks[r][old]-ranks[r][error]
                assert 2*gain >= ranks[r-e][old] > 0
                assert 2*gain*counts[r] >= ranks[r][old]*counts[r-e]
                steps += 1
            rounds += steps
            f = next(a for a in kernel(COLUMNS[r], error) if a & subset)
            carrier = f & approx
            assert carrier & subset and degree(carrier) <= r+steps*e
            assert all(not carrier & g for g in basis)
            total += 1
    print(f"{FULL} nonempty sets, {total} carriers, {strict} strict closures")
    print(f"{nonempty} nonempty initial error sets, {rounds} rank contractions")


def budget():
    # A nontrivial parameter check outside the small enumeration.
    # U = an affine hyperplane, so e=1 and alpha=1/2.
    v, e, r, t = 10, 1, 4, 3
    sums = [sum(comb(v, i) for i in range(j+1)) for j in range(r+1)]
    loss = 1-Fraction(sums[r-e], 2*sums[r])
    assert loss**t < Fraction(1, 2) <= loss**(t-1)
    assert r+e*t < v
    print(f"v={v}, affine example, error ratio bound {loss**t}, degree budget {r+e*t}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    polynomial_checks()
    budget()
