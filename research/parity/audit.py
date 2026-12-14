"""Independent exact-cover audit of the cubic source compiler in Note 13."""
from collections import Counter
from itertools import product
from random import Random

from check import cubic, positive


def exact_covers(rows):
    # The vertices chosen true must cover every clause vertex once.
    # This solver branches on a clause and deletes overlapping covers.
    covers = {}
    for clause, row in enumerate(rows):
        for v in row:
            covers[v] = covers.get(v, 0) | 1 << clause

    def go(remaining, chosen):
        if not remaining:
            yield frozenset(chosen)
            return
        cursor = remaining
        options = None
        while cursor:
            low = cursor & -cursor
            cursor ^= low
            i = low.bit_length() - 1
            feasible = [v for v in rows[i] if remaining & covers[v] == covers[v]]
            if not feasible:
                return
            if options is None or len(feasible) < len(options):
                options = feasible
                if len(options) == 1:
                    break
        for v in options:
            yield from go(remaining ^ covers[v], chosen + (v,))

    return go((1 << len(rows)) - 1, ())


def audit():
    rng = Random(20261214)
    fixtures = [(0, []), (1, []), (7, []), (1, [(1,), (-1,)]),
                (3, [(3, 3), (2, -2, 1)]), (4, [(1, 1, -1), (-1, 2)])]
    for _ in range(90):
        n = rng.randrange(1, 7)
        formula = [tuple(rng.choice((-1, 1)) * rng.randrange(1, n + 1)
                         for _ in range(rng.randrange(1, 4)))
                   for _ in range(rng.randrange(9))]
        fixtures.append((n, formula))
    total = 0
    for n, formula in fixtures:
        rows = positive(n, formula)
        flat = [v for row in rows for v in row]
        columns = [flat.index(i) for i in range(n)]
        got = Counter(tuple(int(p in sol) for p in columns)
                      for sol in exact_covers(cubic(rows)))
        expected = Counter(bits for bits in product((0, 1), repeat=n)
                           if all(any(bits[abs(lit) - 1] == (lit > 0) for lit in clause)
                                  for clause in formula))
        assert got == expected, (n, formula, got, expected)
        total += sum(got.values())
    print(f"exact-cover audit: {len(fixtures)} formulas, {total} lifted witnesses")


if __name__ == "__main__":
    audit()
