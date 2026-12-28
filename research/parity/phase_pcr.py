"""Generate and replay small PCR refutations for Note 28 over F4.

Bit 0 of each coefficient is the constant and bit 1 is the coefficient
of omega. Positive IDs name bits or shifts. Negative IDs denote formal
complements of bits. Monomials are sorted tuples, with repetitions kept.
Python 3.10+ with assertions. No equations for shifts except definitions.
"""

import argparse
import json
from collections import Counter
from itertools import combinations, product
from pathlib import Path


def subsets(a):
    for k in range(len(a) + 1):
        yield from combinations(a, k)


def times(a, b):
    # Polynomial multiplication modulo w^2 + w + 1.
    v = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return v ^ 7 if v & 4 else v


def phase(j):
    return (1, 2, 3)[j % 3]


def guard(p):
    return 1 if p == 3 else -1


def bit(p, e, j):
    i = 2 + 5 * e + (2 if p == 3 else 0) + j
    # Deliberately test both signs of representative literals.
    return -i if (e + j) % 2 else i


def shift(m, e, j):
    assert j in (1, 2)
    return 2 + 5 * m + 2 * e + j - 1


def star(arcs, v):
    return [i for i, edge in enumerate(arcs) if v in edge]


def value(arcs, v, edges, digits, p):
    return (
        sum(a if arcs[e][0] == v else -a for e, a in zip(edges, digits, strict=True))
        % p
    )


def axioms(n, arcs):
    """Fixed guarded, unsplit formula with unit charge at vertex n-1."""
    m = len(arcs)
    assert all(0 <= u < n and 0 <= v < n and u != v for u, v in arcs)
    out = {}
    for i in range(1, 2 + 5 * m):
        out["comp", i] = {(): 1, (i,): 1, (-i,): 1}
        for a in (i, -i):
            out["bool", a] = {(a, a): 1, (a,): 1}
    for e in range(m):
        for j in (1, 2):
            z, x = shift(m, e, j), abs(bit(3, e, j))
            out["def", z] = {(z,): 1, (x,): 1, (): 2}
    for p in (2, 3):
        g = guard(p)
        for e in range(m):
            xs = [bit(p, e, j) for j in range(p)]
            out["some", p, e] = {tuple(sorted([g] + [-x for x in xs])): 1}
            for i, j in combinations(range(p), 2):
                out["pair", p, e, i, j] = {tuple(sorted((g, xs[i], xs[j]))): 1}
        for v in range(n):
            edges = star(arcs, v)
            for digits in product(range(p), repeat=len(edges)):
                if value(arcs, v, edges, digits, p) != int(v == n - 1):
                    lits = [bit(p, e, j) for e, j in zip(edges, digits, strict=True)]
                    out["forbid", p, v, digits] = {tuple(sorted([g] + lits)): 1}
    return out


class Writer:
    """Issue instructions on line numbers only. Does not evaluate polynomials."""

    def __init__(self, n, arcs):
        self.ids = {k: i for i, k in enumerate(axioms(n, arcs))}
        self.ops = []

    def emit(self, *op):
        self.ops.append(list(op))
        return len(self.ids) + len(self.ops) - 1

    def add(self, i, j, c=1):
        return self.emit("+", i, j, c)  # line i plus c times line j

    def total(self, terms):
        seq = iter(terms)
        result = next(seq)
        for j in seq:
            result = self.add(result, j)
        return result

    def mul(self, i, variables):
        for x in variables:
            i = self.emit("*", i, x)
        return i

    def onehot(self, p, e):
        # G product(1-X_i)=0 -> G(1+sum X_i)=0.
        xs = [bit(p, e, j) for j in range(p)]
        row = self.ids["some", p, e]
        for j, x in enumerate(xs):
            for prefix in subsets(xs[:j]):
                ctx = [guard(p), *prefix, *[-y for y in xs[j + 1 :]]]
                row = self.add(row, self.mul(self.ids["comp", abs(x)], ctx))
        for sub in subsets(range(p)):
            if len(sub) >= 2:
                pair = self.ids["pair", p, e, sub[0], sub[1]]
                row = self.add(row, self.mul(pair, [xs[i] for i in sub[2:]]))
        return row

    def condition(self, p, e, j, i):
        # G X_j (X_i + [i=j]).
        if j == i:
            return self.mul(self.ids["bool", bit(p, e, i)], [guard(p)])
        return self.ids["pair", p, e, min(i, j), max(i, j)]

    def cube(self, m, e, j):
        # D^2 + D + (x^2+x) = Z^2+Z+1. Multiply by Z+1.
        z, x = shift(m, e, j), abs(bit(3, e, j))
        d = self.ids["def", z]
        square = self.add(self.add(self.mul(d, [z]), self.mul(d, [x])), d, 2)
        quad = self.total([square, d, self.ids["bool", x]])
        return self.add(quad, self.mul(quad, [z]))


def word(m, e, sign):
    # Factors of A_e at the tail and A_e^2 at the head.
    return [
        (shift(m, e, j), j)
        for j in (1, 2)
        for _ in range(sign * j * (2 if bit(3, e, j) < 0 else 1))
    ]


def generate(n, arcs):
    P, m = Writer(n, arcs), len(arcs)
    roots = []
    for p in (2, 3):
        g = guard(p)
        hot = [P.onehot(p, e) for e in range(m)]
        prefix = None
        for v in range(n):
            q = int(v == n - 1)
            edges = star(arcs, v)
            # Derive partition G + sum_digits G product X_{e,digit}=0.
            split = []
            for k, e in enumerate(edges):
                for ds in product(range(p), repeat=k):
                    split.append(
                        P.mul(
                            hot[e],
                            [bit(p, i, a) for i, a in zip(edges[:k], ds, strict=True)],
                        )
                    )
            partition = P.total(split)
            factors = [
                (e, z, i)
                for e in edges
                for z, i in word(m, e, 1 if arcs[e][0] == v else 2)
            ]
            mon = [z for _, z, _ in factors]
            binary = [bit(p, e, 1) for e in edges]

            def action(line):
                if p == 3:
                    return P.add(P.mul(line, mon), line, phase(q))
                terms = [P.mul(line, [x]) for x in binary]
                return P.total(terms + ([line] if q else []))

            row = action(partition)
            for digits in product(range(p), repeat=len(edges)):
                if value(arcs, v, edges, digits, p) != q:
                    row = P.add(row, action(P.ids["forbid", p, v, digits]))
                    continue
                chosen = dict(zip(edges, digits, strict=True))

                def rest(e):
                    return [bit(p, k, j) for k, j in chosen.items() if k != e]

                if p == 2:
                    for e in edges:
                        row = P.add(
                            row, P.mul(P.condition(p, e, chosen[e], 1), rest(e))
                        )
                else:
                    # Under this tuple replace each Z by its scalar value.
                    scalar = 1
                    for k, (e, z, i) in enumerate(factors):
                        j = chosen[e]
                        lit = bit(3, e, i)
                        ctx = [g, bit(3, e, j)]
                        piece = P.add(
                            P.mul(P.ids["def", z], ctx), P.condition(3, e, j, i)
                        )
                        if lit < 0:
                            piece = P.add(piece, P.mul(P.ids["comp", -lit], ctx))
                        row = P.add(row, P.mul(piece, rest(e) + mon[k + 1 :]), scalar)
                        scalar = times(scalar, 2 ^ int((j == i) != (lit < 0)))
                    assert scalar == phase(q)
            if prefix is None:
                prefix = row
            elif p == 2:
                prefix = P.add(prefix, row)
            else:
                # Earlier charges are all zero.
                prefix = P.add(P.mul(prefix, mon), row)
        if p == 3:
            all_factors = Counter(
                z for e in range(m) for z, _ in word(m, e, 1) + word(m, e, 2)
            )
            for e in range(m):
                for i in (1, 2):
                    z = shift(m, e, i)
                    eq = P.cube(m, e, i)
                    assert all_factors[z] % 3 == 0
                    while all_factors[z]:
                        all_factors[z] -= 3
                        prefix = P.add(prefix, P.mul(eq, [g, *all_factors.elements()]))
            # Scale (1+w)G by w via L + (1+w)L.
            prefix = P.add(prefix, prefix, 3)
        roots.append(prefix)
    P.total(roots + [P.ids["comp", 1]])
    return P.ops


def replay(n, arcs, ops):
    """Reconstruct every polynomial from the fixed axioms, checking the rules."""
    rows = list(axioms(n, arcs).values())
    m = len(arcs)
    for op in ops:
        if op[0] == "+":
            _, i, j, c = op
            assert 0 <= i < len(rows) and 0 <= j < len(rows) and 0 <= c < 4
            row = rows[i].copy()
            for u, a in rows[j].items():
                row[u] = row.get(u, 0) ^ times(a, c)
            rows.append({u: a for u, a in row.items() if a})
        else:
            assert op[0] == "*"
            _, i, x = op
            assert 0 <= i < len(rows) and -(1 + 5 * m) <= x <= 1 + 7 * m and x != 0
            rows.append({tuple(sorted((*u, x))): a for u, a in rows[i].items()})
    assert rows[-1] == {(): 1}
    terms = {u for row in rows for u in row}
    degree = max(
        sum(k % 3 != 0 for x, k in Counter(u).items() if x > 1 + 5 * m) for u in terms
    )
    return len(rows) - len(ops), len(ops), len(terms), degree


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    folder = parser.parse_args().export
    if folder is not None:
        folder.mkdir()
    for n, arcs in [
        (3, [(0, 1), (1, 2), (2, 0)]),
        (5, [(0, 1), (0, 1), (1, 2), (3, 2), (3, 4), (4, 0)]),
    ]:
        proof = generate(n, arcs)
        print(n, len(arcs), replay(n, arcs, proof))
        # Last line before the complement equation is G + bar G, not 1.
        try:
            replay(n, arcs, proof[:-1])
        except AssertionError:
            pass
        else:
            raise AssertionError("accepted truncated proof")
        if folder is not None:
            data = {"vertices": n, "arcs": arcs, "ops": proof}
            (folder / f"phase{n}.json").write_text(json.dumps(data) + "\n")
