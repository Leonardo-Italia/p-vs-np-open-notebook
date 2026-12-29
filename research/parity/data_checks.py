"""Independent finite tests for Note 32 and planted tests of the actual decoder."""

from itertools import product, permutations
from math import prod
from random import Random

from data_proofs import Lift, Writer


def violations(cnf, raw, address):
    """One bit per invalid selected clause, then one per broken chain link."""
    flags, extra = 0, len(cnf)
    pos, previous = 0, {}
    for i, row in enumerate(cnf):
        valid = False
        for lit in row:
            bit = (raw >> (pos + ((address >> i) & 1))) & 1
            pos += 2
            valid |= bit != (lit < 0)
            x = abs(lit)
            if x in previous:
                flags |= (bit ^ previous[x]) << extra
                extra += 1
            previous[x] = bit
        flags |= int(not valid) << i
    return flags


def exhaustive():
    for formula in [((1,),), ((1,), (-1,)), ((1, 2), (-1,), (-2,)),
                    ((1, 2), (-1, 2), (1, -2)),
                    ((1, 2), (-1, 2), (1, -2), (-1, -2))]:
        n = len(formula)
        count = 1 << (2*sum(map(len, formula)))
        sat = different = 0
        for raw in range(count):
            values = [violations(formula, raw, a) for a in range(1 << n)]
            c = values[0]
            cols = [values[1 << i] ^ c for i in range(n)]
            # Generate every affine evaluation without calling the predicate.
            affine = [c]
            for col in cols:
                affine.extend([v ^ col for v in affine])
            assert affine == values
            # A dual vector is built as a linear functional separating c
            # from the column span. Witnesses in the span carry addresses.
            basis = {}
            for i, v in enumerate(cols):
                word = 1 << i
                while v:
                    j = v.bit_length()-1
                    if j not in basis:
                        basis[j] = v, word
                        break
                    u, w = basis[j]
                    v ^= u
                    word ^= w
            residual, b = c, 0
            for j in sorted(basis, reverse=True):
                if (residual >> j) & 1:
                    v, word = basis[j]
                    residual ^= v
                    b ^= word
            if residual:
                dual = residual & -residual
                for j in sorted(basis):
                    if (dual & basis[j][0]).bit_count() & 1:
                        dual |= 1 << j
                assert not any((dual & col).bit_count() & 1 for col in cols)
                assert (dual & c).bit_count() & 1
                assert 0 not in values
            else:
                assert values[b] == 0
                sat += 1
                different += values.count(0) > 1
        expect = any(all(any(bool(x & (1 << abs(l))) == (l > 0) for l in row)
                         for row in formula) for x in range(8))
        assert bool(sat) == expect
        print("formula", formula, "arrays, feasible, nonunique", count, sat, different)


def planted():
    rng = Random(320)
    for n, arcs in [(2, [(0, 1)]), (3, [(0, 2), (1, 2)])]:
        f = Lift(n, arcs, last=0)
        w = Writer(f)
        w.inputs()
        w.eliminate()
        gates = [op[1:] for op in w.ops if op[0] == "gate"]
        changed = 0
        for run in range(128):
            values, original = {}, {}
            for key, (positions, _) in f.by_clause.items():
                t = rng.randrange(2)
                for x, (a, l, r) in zip(f.src[key], positions):
                    original[a] = t
                    correct = int((abs(x)-1) % 3 == 0)
                    values[l], values[r] = correct, correct
                    if run:
                        values[(l, r)[1-t]] = rng.randrange(2)
            for out, (args, table) in enumerate(gates, f.bits+1):
                i = 0
                for x in args:
                    i = 2*i+values[x]
                values[out] = table[i]
            address = {a: values[z] for a, z in zip(w.old[1:], w.new[1:])}
            changed += address != original
            # Evaluate all clauses of the true zero-charge lift, including gates.
            values.update(address)

            def read(x):
                return values[abs(x)] ^ int(x < 0)

            for x, y, z, is_and in f.gates:
                values[z] = read(x) & read(y) if is_and else read(x) | read(y)
            assert all(any(read(x) for x in row) for row in f.clauses)
        assert changed
        print("vertices, planted, changed choices", n, 128, changed)


def det(columns):
    return sum(prod((col >> j) & 1 for j, col in zip(order, columns))
               for order in permutations(range(len(columns)))) % 2


def bordered():
    tested = active = 0
    # Symmetry permits taking J as the first r columns.
    for k in range(4):
        for r in range(k+1):
            points = range(1 << (r+1))
            for a in product(points, repeat=k):
                rhs = {0}
                for col in a:
                    rhs |= {v ^ col for v in rhs}
                prefix = a[:r]
                delta = det(prefix)
                minors = [det((*prefix, col)) for col in a]
                for t in rhs:
                    tested += 1
                    gamma = det((*prefix, t))
                    active += gamma
                    hits = 0
                    expansion = 0
                    for lam in points:
                        if any((v & lam).bit_count() & 1 for v in prefix):
                            continue
                        if not ((lam & t).bit_count() & 1):
                            continue
                        hits += 1
                        earlier = 1
                        for v, m in zip(a, minors):
                            bit = (v & lam).bit_count() & 1
                            if gamma:
                                assert m == bit
                            expansion ^= gamma*m*earlier
                            earlier *= 1-bit
                        assert not earlier
                    assert gamma == expansion
                    if gamma:
                        assert hits == 1
                    # Check the H_y partition and the remaining row identity.
                    matches = 0
                    for y in range(1 << r):
                        err = t
                        for j, v in enumerate(prefix):
                            if y & (1 << j):
                                err ^= v
                        if not (err & ((1 << r)-1)):
                            matches += 1
                            assert delta*(err >> r) == gamma
                    assert not delta or matches == 1
    print("consistent bordered systems, invertible borders", tested, active)


def swaps():
    for s, u, v, p, q in product(range(3), range(3), range(3), [-1, 1], [-1, 1]):
        first = (s+p*u) % 3
        other = (s+q*v) % 3
        assert (first+q*v) % 3 == (other+p*u) % 3
        assert (first-p*u) % 3 == s
    print("108 signed adjacent swaps and cancellations")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    exhaustive()
    planted()
    bordered()
    swaps()
