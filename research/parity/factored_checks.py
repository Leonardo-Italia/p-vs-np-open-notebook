"""Note 37, Lemma 2 and Theorem 1. Run from the repository root."""

from functools import reduce
from itertools import product
from math import comb
from operator import and_, xor
from random import Random

from selector_checks import paths, shift, submasks, top, union


def bits(length):
    return product((0, 1), repeat=length)


def parity(words):
    return reduce(xor, words, 0)


class Cube:
    # Each word stores a truth table. A piece stores a tuple of words.
    def __init__(self, n, e):
        self.n, self.e = n, e
        self.full = (1 << (1 << n))-1
        self.x = [sum((j >> i & 1) << j for j in range(1 << n))
                  for i in range(n)]
        self.derivatives = 0

    def value(self, piece):
        return reduce(and_, piece, self.full)

    def cost(self, piece):
        return sum(top(self.n, f)[0] for f in piece)

    def split(self, piece, left, right, budget):
        # Left retains factor lists. Right only needs the multiplied words.
        h = self.value(piece)
        u = next((p for p in left if self.value(p) & h), None)
        if u is None:
            return [(0, piece)]
        b = max((top(self.n, v)[0] for v in right), default=0)
        assert b <= budget
        if not b:
            assert not union(right)
            return [(1, piece)]

        r = self.value(u) & h
        assert not r & union(right)
        support = top(self.n, r)[1]
        answer = []
        for t in submasks(support):
            child = h & shift(self.n, r, t)
            if not child:
                continue
            new = list(piece)
            for p in piece:
                f = self.full ^ p ^ shift(self.n, p, t)
                if f != self.full:
                    assert top(self.n, f)[0] < top(self.n, p)[0]
                    self.derivatives += 1
                    new.append(f)
            new.extend(shift(self.n, f, t) for f in u if f != self.full)
            assert self.value(new) == child
            diff = [v ^ shift(self.n, v, t) for v in right]
            assert all(not child & (v ^ w) for v, w in zip(right, diff))
            answer.extend(self.split(tuple(new), left, diff, b-1))
        assert parity(self.value(p) for _, p in answer) == h
        return answer

    def weight(self, rounds):
        return sum((self.e-j)*comb(rounds, j) for j in range(self.e))

    def solve(self, parents, rows):
        chain = paths(parents)
        height = max(map(len, chain), default=0)
        kids = {v: [] for v in range(-1, len(parents))}
        for v, p in enumerate(parents):
            kids[p].append(v)
        lists = {}

        def eliminate(v, prefix):
            for c in (0, 1):
                key = prefix+(c,)
                tests = [(f,) for f in rows[v][key] if f]
                for w in kids[v]:
                    tests.extend(eliminate(w, key))
                assert all(len(p) <= 1 << (height-len(key)) for p in tests)
                lists[v, key] = tests
            a, b = (lists[v, prefix+(c,)] for c in (0, 1))
            return [p+q for p, q in product(a, b) if self.value(p+q)]

        bad = union(self.value(p) for v in kids[-1] for p in eliminate(v, ()))
        if bad:
            return bad, None, None

        sums = {}
        overlaps = 0

        def propagate(v, prefix, pieces):
            nonlocal overlaps
            key = prefix+(0,)
            a = lists[v, key]
            b = [self.value(p) for p in lists[v, prefix+(1,)]]
            failures = [union(map(self.value, a)), union(b)]
            k = 1 << (height-len(key))
            groups = [[], []]
            rounds = sum(self.e << (height-i) for i in range(1, len(key)+1))
            marks = sum(self.e*4**(height-i) for i in range(1, len(key)+1))
            for piece in pieces:
                h = self.value(piece)
                assert not h & failures[0] & failures[1]
                for c, p in self.split(piece, a, b, self.e*k):
                    assert not self.value(p) & (failures[c] | ~h)
                    assert self.cost(p) <= marks*self.weight(rounds)
                    groups[c].append(p)
            zero, one = [parity(map(self.value, g)) for g in groups]
            assert zero ^ one == parity(map(self.value, pieces))
            overlaps += bool(zero & one)
            for c, value in enumerate((zero, one)):
                path = prefix+(c,)
                sums[v, path] = value
                for w in kids[v]:
                    propagate(w, path, groups[c])

        for v in kids[-1]:
            propagate(v, (), [()])
        result = []
        wrong = []
        bound = height*(self.e*((4**height-1)//3))*self.weight(self.e*(2**height-1))
        for path in chain:
            products = []
            for key in bits(len(path)):
                if key[-1]:
                    products.append(self.value(sums[v, key[:j]]
                                               for j, v in enumerate(path, 1)))
            result.append(parity(products))
            assert top(self.n, result[-1])[0] <= bound
            # Deliberately omit the prefix factors as a negative control.
            wrong.append(parity(sums[path[-1], key] for key in bits(len(path))
                                if key[-1]))
        return 0, result, (overlaps, wrong)


def oracle(cube, parents, rows):
    # Directly enumerate outputs without using elimination or a selector.
    scopes = paths(parents)
    rejected = cube.full
    for assignment in bits(len(parents)):
        rejected &= union(f for scope, row in zip(scopes, rows)
                          for f in row[tuple(assignment[i] for i in scope)])
    return rejected


def fails(cube, parents, rows, answers):
    for x in range(1 << cube.n):
        for scope, row in zip(paths(parents), rows):
            key = tuple(answers[i] >> x & 1 for i in scope)
            if union(row[key]) >> x & 1:
                return True
    return False


def check_splits():
    c = Cube(3, 2)
    all_tests = [f for f in range(c.full+1) if top(3, f)[0] <= 2]
    affine = [f for f in all_tests if f and top(3, f)[0] <= 1]
    count = 0
    for h, u, v in product(affine, all_tests, all_tests):
        if h & u & v:
            continue
        pieces = c.split((h,) if h != c.full else (), [(u,)], [v], 2)
        assert parity(c.value(p) for _, p in pieces) == h
        for bit, p in pieces:
            assert not c.value(p) & (~h | (u, v)[bit])
        count += 1
    assert c.derivatives > 0
    print(f"Affine promises, two single quadratic-or-lower tests: {count} splits")


def check_forests():
    rng = Random(3701)
    for degree in (1, 2, 3):
        cube = Cube(5, degree)
        monomials = [cube.value(x for x, bit in zip(cube.x, mask) if bit)
                     for mask in bits(cube.n) if sum(mask) <= degree]
        assert cube.solve((), []) == (0, [], (0, []))
        good = bad = overlaps = 0
        for parents in product(*(range(-1, v) for v in range(5))):
            for rep in range(8):
                rows = []
                for scope in paths(parents):
                    row = {}
                    for key in bits(len(scope)):
                        count = rng.choice((0, 0, 1, 1, 2)) if rep >= 4 else rng.randrange(2)
                        row[key] = [parity(rng.sample(monomials, rng.randrange(1, 6)))
                                    for _ in range(count)]
                    rows.append(row)
                rejected, answers, info = cube.solve(parents, rows)
                assert rejected == oracle(cube, parents, rows)
                if rejected:
                    assert answers is None
                    bad += 1
                else:
                    good += 1
                    overlaps += bool(info[0])
                    assert not fails(cube, parents, rows, answers)
        assert bad and good
        if degree > 1:
            assert cube.derivatives > 0
        print(f"Degree {degree}: {good} total, {bad} infeasible somewhere, "
              f"{overlaps} with overlapping sibling parities")


def check_cancellation():
    c = Cube(4, 2)
    parents = (-1, 0, 0)
    rows = [{(0,): [0xb1d7], (1,): []},
            {(0, 0): [], (0, 1): [], (1, 0): [0xd288], (1, 1): [0x271b]},
            {(0, 0): [0x12e2], (0, 1): [], (1, 0): [], (1, 1): [c.full]}]
    assert all(top(4, f)[0] <= 2 for row in rows for fs in row.values() for f in fs)
    bad, out, (overlaps, wrong) = c.solve(parents, rows)
    assert bad == oracle(c, parents, rows) == 0 and overlaps
    assert out == [0xfdf7, 0xd0a0, 0x0200]
    assert wrong == [out[0], out[1], 0x4600]
    assert not fails(c, parents, rows, out) and fails(c, parents, rows, wrong)
    assert wrong[0] & wrong[2] == (1 << 10) | (1 << 14)
    print("Omitting (4) violates the last constraint at inputs 10 and 14")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_cancellation()
    check_splits()
    check_forests()
