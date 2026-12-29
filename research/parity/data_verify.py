"""Read the Note 32 resolution certificates independently. No project imports.

A signed clause stands for the product of the opposite formal literals.
Resolution is checked also as a formal PCR identity over the integers.
"""

from collections import Counter
import json
from pathlib import Path
import sys


def problem(n, arcs, charge):
    assert (n, arcs) in [(2, [[0, 1]]), (3, [[0, 2], [1, 2]])]
    stars = [[] for _ in range(n)]
    source = []
    for j, (u, v) in enumerate(arcs):
        x, y, z = 3*j+1, 3*j+2, 3*j+3
        source.extend([(x, y, z), (-x, -y), (-x, -z), (-y, -z)])
        stars[u].append((x, 1))
        stars[v].append((x, -1))
    for i, star in enumerate(stars):
        for h in range(3**len(star)):
            values = [(h // 3**j) % 3 for j in reversed(range(len(star)))]
            total = sum(v*s for v, (_, s) in zip(values, star))
            if total % 3 != (charge if i == n-1 else 0):
                source.append(tuple(-x-v for v, (x, _) in zip(values, star)))
    clauses, raw, forbidden = [], set(), set()
    occurrences = [[] for _ in range(3*len(arcs))]
    size = 0
    for row in source:
        a, w = size+1, len(row)
        forbidden.add(a)
        for t, x in enumerate(row):
            l = a+1+2*t
            raw.update([l, l+1])
            occurrences[abs(x)-1].append((a, l))
        for bit in (0, 1):
            words = [(a+1+2*t+bit)*(1 if x > 0 else -1) for t, x in enumerate(row)]
            out = words[0]
            for t, right in enumerate(words[1:], 1):
                g = a+2*w+(w-1)*bit+t
                clauses.extend([(g, -out), (g, -right), (-g, out, right)])
                out = g
            clauses.append((a*(1-2*bit), out))
        size += 4*w-1
    for chain in occurrences:
        for (u, x), (v, y) in zip(chain, chain[1:]):
            for h in range(4):
                i, j = divmod(h, 2)
                size += 1
                p, q = (2*i-1)*u, (2*j-1)*v
                g = size
                clauses.extend([(-g, p), (-g, q), (g, -p, -q),
                                (-g, -x-i, y+j), (-g, -y-j, x+i)])
    return source, list(map(frozenset, clauses)), raw, forbidden, size


def word(row):
    return tuple(sorted(-x for x in row))


def check_resolution(left, right, pivot):
    assert type(pivot) is int and pivot > 0 and pivot in left and -pivot in right
    out = (left | right) - {pivot, -pivot}
    assert not any(-x in out for x in out)
    # Multiply each parent by the missing factors. Subtract the complement
    # axiom times the target. Concatenation keeps duplicate variables.
    poly = Counter()
    for parent in (left, right):
        poly[tuple(sorted(word(parent)+word(out-parent)))] += 1
    for x in (pivot, -pivot):
        poly[tuple(sorted(word(out)+(x,)))] -= 1
    poly[word(out)] += 1
    assert {m: c for m, c in poly.items() if c} == {word(out): 1}
    return out


def replay(doc, charge=1, inject_address=False, damage=False):
    n, arcs, ops = doc
    source, rows, available, addresses, last = problem(n, arcs, charge)
    initial = len(rows)
    counts = Counter()
    degree = max(map(len, rows))
    seen = False

    def get(i):
        assert type(i) is int and 0 <= i < len(rows)
        return rows[i]

    for kind, *args in ops:
        counts[kind] += 1
        if kind == "gate":
            inputs, values = args
            if inject_address and inputs:
                inputs = [min(addresses)]+inputs[1:]
            assert len(inputs) <= 4 and len(set(inputs)) == len(inputs)
            assert all(type(x) is int and x in available for x in inputs)
            assert len(values) == 1 << len(inputs)
            last += 1
            for i, bit in enumerate(values):
                assert type(bit) is int and bit in (0, 1)
                row = [last if bit else -last]
                row.extend(-x if (i >> j) & 1 else x for j, x in enumerate(reversed(inputs)))
                rows.append(frozenset(row))
                degree = max(degree, len(row))
            available.add(last)
        elif kind == "res":
            i, j, pivot = args
            if damage and counts[kind] == 1:
                pivot = last+1
            out = check_resolution(get(i), get(j), pivot)
            degree = max(degree, len(out)+1)
            rows.append(out)
        elif kind == "weak":
            i, target = args
            old = get(i)
            assert all(type(x) is int and 1 <= abs(x) <= last for x in target)
            out = frozenset(target)
            assert old < out and not any(-x in out for x in out)
            assert tuple(sorted(word(old)+word(out-old))) == word(out)
            degree = max(degree, len(out))
            rows.append(out)
        elif kind == "source":
            assert not seen and len(args) == 1 and frozenset() not in rows
            reps = args[0]
            assert len(set(reps)) == len(reps) == 3*len(arcs)
            assert all(type(x) is int and x in available for x in reps)
            derived = set(rows)
            for c in source:
                assert frozenset(reps[abs(x)-1]*(1 if x > 0 else -1) for x in c) in derived
            seen = True
        else:
            raise ValueError(kind)
    assert seen and rows[-1] == frozenset()
    return initial, len(rows), degree, dict(counts)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for filename in sys.argv[1:]:
        data = json.loads(Path(filename).read_text())
        print(filename, "clauses, rows, degree, operations", replay(data))
        for change in (dict(charge=0), dict(inject_address=True), dict(damage=True)):
            try:
                replay(data, **change)
            except AssertionError:
                continue
            raise AssertionError(f"accepted alteration {change}")
        print("rejected zero charge, address input and altered pivot")
