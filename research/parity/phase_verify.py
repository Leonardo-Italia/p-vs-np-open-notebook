"""Independent replayer for JSON exports of phase_pcr.py. Python 3.10+.

Use one unique prime for each formal variable, including each complement.
A monomial is the unbounded positive integer product of its prime factors.
This is a small-test checker, not intended for untrusted or enormous inputs.
"""

from itertools import count, product
from math import prod
from pathlib import Path
import json
import sys


def primes():
    seen = []
    for n in count(2):
        if all(n % p for p in seen):
            seen.append(n)
            yield n


def initial(n, edges):
    m = len(edges)
    no_bits = 5 * m + 1
    stream = primes()
    key = {a: next(stream) for a in range(-no_bits, no_bits + 2 * m + 1) if a}
    shifts = [key[j] for j in range(no_bits + 1, no_bits + 2 * m + 1)]
    units = []
    for j in range(1, no_bits + 1):
        a, b = key[j], key[-j]
        units.extend([{1: 1, a: 1, b: 1}, {a * a: 1, a: 1}, {b * b: 1, b: 1}])
    for h, z in enumerate(shifts):
        units.append({1: 2, z: 1, key[5 * (h // 2) + 5 + h % 2]: 1})
    for p, guard, start in [(2, key[-1], 2), (3, key[1], 4)]:
        lit = [
            [(start + 5 * i + j) * (-1) ** (i + j) for j in range(p)] for i in range(m)
        ]
        for row in lit:
            units.append({guard * prod(key[-a] for a in row): 1})
            for a in range(p):
                for b in range(a + 1, p):
                    units.append({guard * key[row[a]] * key[row[b]]: 1})
        for v in range(n):
            col = [int(a == v) - int(b == v) for a, b in edges]
            used = [i for i in range(m) if col[i]]
            for js in product(range(p), repeat=len(used)):
                defect = -int(v + 1 == n)
                word = guard
                for pos, i in enumerate(used):
                    residue = js[pos]
                    defect += col[i] * residue
                    word *= key[lit[i][residue]]
                if defect % p:
                    units.append({word: 1})
    return key, shifts, units


def replay(obj):
    n, edges, ops = obj["vertices"], obj["arcs"], obj["ops"]
    assert type(n) is int and n >= 2
    assert all(
        type(u) is int and type(v) is int and 0 <= u < n and 0 <= v < n and u != v
        for u, v in edges
    )
    key, shifts, rows = initial(n, edges)
    axioms = len(rows)
    times = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    for op in ops:
        tag, *args = op
        assert all(type(a) is int for a in args)
        if tag == "*":
            i, x = args
            assert 0 <= i < len(rows) and x in key
            row = {mon * key[x]: c for mon, c in rows[i].items()}
        else:
            assert tag == "+"
            i, j, c = args
            assert 0 <= i < len(rows) and 0 <= j < len(rows) and 0 <= c < 4
            a, b = rows[i], rows[j]
            row = {}
            for mon in a.keys() | b.keys():
                scalar = a.get(mon, 0) ^ times[c][b.get(mon, 0)]
                if scalar:
                    row[mon] = scalar
        rows.append(row)
    assert rows[-1] == {1: 1}
    words = {w for row in rows for w in row}

    def degree(mon):
        active = 0
        for z in shifts:
            while not mon % (z**3):
                mon //= z**3
            if not mon % z:
                active += 1
        return active

    return axioms, len(ops), len(words), max(map(degree, words)), sum(map(len, rows))


def check(source):
    packet = json.loads(Path(source).read_text())
    print(source, replay(packet))
    op = packet["ops"][-1]
    packet["ops"][-1] = ["+", op[1], op[2], 0]
    try:
        replay(packet)
    except AssertionError:
        pass
    else:
        raise AssertionError("mutant accepted")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) < 2:
        raise SystemExit("Enable assertions and supply JSON paths.")
    for f in sys.argv[1:]:
        check(f)
