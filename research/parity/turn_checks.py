"""Independent finite checks for Note 29. Python 3.10+, standard library."""

from collections import deque
from itertools import combinations, product
from math import comb, factorial


def triangular(h):
    rows = []
    pred = []
    for i in range(h + 1):
        layer = []
        for j in range(h + 1 - i):
            layer.append(len(pred))
            pred.append(0 if not i else sum(1 << v for v in rows[i-1][j:j+2]))
        rows.append(layer)
    return pred


def walk(pred, cap):
    # Reversible moves, including deletion of a nonsource.
    done = {0}
    queue = deque(done)
    while queue:
        s = queue.popleft()
        for v, parents in enumerate(pred):
            if s & parents == parents:
                t = s ^ (1 << v)
                if t not in done and t.bit_count() <= cap:
                    queue.append(t)
                    done.add(t)
    return done


def constraints(pred):
    for v, parents in enumerate(pred):
        yield parents, 1 << v
    yield 1 << (len(pred) - 1), 0


def patterns(h):
    pred = triangular(h)
    n = len(pred)
    legal = walk(pred, h)
    top = 1 << (n - 1)
    assert 0 in legal and not any(t & top for t in legal)
    checks = 0
    for yes, no in constraints(pred):
        for size in range(h - (yes | no).bit_count() + 1):
            for indices in combinations(range(n), size):
                m = yes | sum(1 << i for i in indices)
                assert int(m in legal) == (int(m | no in legal) if no else 0)
                checks += 1
    print(f"h={h} configurations={len(legal)} dual tests={checks}")
    return legal


def ranks(rows, p):
    if p == 2:
        basis = {}
        for row in rows:
            x = sum((v & 1) << i for i, v in enumerate(row))
            while x and x.bit_length() in basis:
                x ^= basis[x.bit_length()]
            if x:
                basis[x.bit_length()] = x
        return len(basis)
    basis = {}
    for row in rows:
        vec = [x % p for x in row]
        for j, a in enumerate(vec):
            if not a:
                continue
            if j not in basis:
                inv = pow(a, -1, p)
                basis[j] = [(v * inv) % p for v in vec]
                break
            vec[:] = [(v - a*w) % p for v, w in zip(vec, basis[j])]
    return len(basis)


def matrices(h, R, primes):
    # Construct entries two ways, in the configuration basis and
    # by multilinear expansion of the point indicator on the y cube.
    pred = triangular(h)
    n = len(pred)
    legal = walk(pred, h)
    coords = list(product(range(R), repeat=n))
    patterns = list(constraints(pred))
    wt = []
    for y in range(1 << n):
        w = sum((-1)**s.bit_count() for s in legal if y & s == y)
        literal = {0: 1}
        for i in range(n):
            new = {}
            bit = 1 << i
            for s, coeff in literal.items():
                if y & bit:
                    new[s | bit] = coeff
                else:
                    new[s] = coeff
                    new[s | bit] = -coeff
            literal = new
        assert w == (-1)**y.bit_count() * sum(literal.get(s, 0) for s in legal)
        wt.append(w)
    lookup = [[sum((i != j) << k for k, (i, j) in enumerate(zip(a, b)))
               for b in coords] for a in coords]
    # Check the abstract constraints on distinct y patterns. Every possible
    # assignment to y occurs on this array when R>=2.
    for y in range(1 << n):
        fails = [y & yes == yes and not y & no for yes, no in patterns]
        assert any(fails)  # UNSAT
        if y == (1 << n) - 1:
            assert not any(fails[:-1]) and fails[-1]  # remove top ban for SAT
    for p in primes:
        full = ranks(([wt[y] for y in row] for row in lookup), p)
        assert full >= (R - 1)**n
        masks = []
        for yes, no in patterns:
            k = (yes | no).bit_count()
            mask = [w if y & yes == yes and not y & no else 0
                    for y, w in enumerate(wt)]
            rank = ranks(([mask[y] for y in row] for row in lookup), p)
            limit = sum(comb(n, j) * R**(n-j) for j in range(max(h-k+1, 0), n+1))
            assert rank <= limit
            masks.append(rank)
            # All index tuples have the same rank by independent permutations.
            rs = [a for a, xs in enumerate(coords)
                  if all(not x for v, x in enumerate(xs) if (yes | no) >> v & 1)]
            cs = [b for b, xs in enumerate(coords)
                  if all(x != 0 for v, x in enumerate(xs) if yes >> v & 1)
                  and all(x == 0 for v, x in enumerate(xs) if no >> v & 1)]
            assert all(mask[lookup[i][j]] == wt[lookup[i][j]] for i in rs for j in cs)
            assert ranks(([wt[lookup[i][j]] for j in cs] for i in rs), p) <= rank
        print(f"h={h} R={R} p={p} rank={full} pattern ranks={masks}")


def gaps():
    # Integer arithmetic, no exponential arrays. T <= (# bans)*B_h.
    for h in (24, 48, 96, 192, 384):
        n = (h + 1) * (h + 2) // 2
        R = h*h
        count = (h+2)*R + (n-h-1)*R**3
        # The tail divided by R^n is at most 2/(h-2)!,
        # and (1-1/R)^n >= 1-n/R by Bernoulli's inequality.
        ratio = (R-n) * factorial(h-2) // (2*R*count)
        assert ratio > 1
        print(f"h={h} certified gap >= 2^{ratio.bit_length()-1}")


def exhaustive_cnf():
    """Only import the input generator. Solve its small CNF by propagation."""
    from turn_proofs import Formula

    f = Formula(1, 2)
    raw = [x for bank in (f.a, f.b) for row in bank.values() for x in row]
    bans = [set(q) for q in f.bans]
    sink = [{x, y} for x, y in zip(f.a[f.top], f.b[f.top])]
    assert all(q in bans for q in sink)

    def complete(true):
        # Remove the sink clauses. Propagate until contradiction or completion.
        while True:
            start = len(true)
            false = {-x for x in true}
            for q in bans:
                if q in sink or q & false:
                    continue
                rest = q - true
                if not rest:
                    return None
                if len(rest) == 1:
                    x, = rest
                    true.add(-x)
                    false.add(x)
            if len(true) == start:
                assert len(true) == len(f.side)-1 and not true & false
                return true

    sat = 0
    for bits in product((False, True), repeat=len(raw)):
        selected = {i if b else -i for i, b in zip(raw, bits)}
        # The two sources force both inputs to the top, hence all values are 1.
        expected = all(sum(x in selected for x in aa) == 1 and
                       all(x not in selected or y in selected for x, y in zip(aa, f.b[v]))
                       for v, aa in f.a.items())
        result = complete(selected)
        assert (result is not None) == expected
        if result is not None:
            sat += 1
            assert sum(q <= result for q in sink) == 1
    assert sat == 64
    print(f"CNF assignments={2**len(raw)} SAT without top ban={sat} with ban=0")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are active")
    exhaustive_cnf()
    for height in range(1, 7):
        patterns(height)
    matrices(1, 2, (2, 3, 5))
    matrices(2, 2, (2, 3, 5))
    matrices(2, 3, (2,))
    gaps()
