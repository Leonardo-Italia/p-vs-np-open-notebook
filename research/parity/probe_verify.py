"""Independent checker of the three Note 30 examples. No generator imports.

A formal indeterminate gets a prime. The product of its primes, with
repetition, encodes a monomial uniquely. 1 codes the constant monomial.
Use 1,2,3 for the nonzero elements 1,w,w^2 of GF(4) in cyclic order.
Run with python3 -B probe_verify.py certs/lift*.json
"""
from itertools import product
from pathlib import Path
from math import prod
import json
import sys


def variables(nbits, nshift):
    # Positive and negative labels are separate formal variables.
    primes = []
    candidate = 2
    for _ in range(2*nbits + nshift):
        while any(candidate % p == 0 for p in primes if p*p <= candidate):
            candidate += 1
        primes.append(candidate)
        candidate += 1
    return dict(zip([x for x in range(-nbits, nbits+nshift+1) if x], primes))


def source(n, arcs):
    stars = [[] for _ in range(n)]
    for e, (tail, head) in enumerate(arcs):
        assert type(tail) is type(head) is int and 0 <= tail < n and 0 <= head < n and tail != head
        stars[tail].append((e, +1))
        stars[head].append((e, -1))
        x, y, z = [3*e + j for j in (1, 2, 3)]
        yield (x, y, z)
        yield (-x, -y)
        yield (-x, -z)
        yield (-y, -z)
    for v, incident in enumerate(stars):
        assert incident
        for residues in product(range(3), repeat=len(incident)):
            if (sum(s*j for (_, s), j in zip(incident, residues)) - int(v == n-1)) % 3:
                yield tuple(-(1+3*e+j) for (e, _), j in zip(incident, residues))


def reconstruct(n, arcs):
    cnf = []
    chains = [[] for _ in range(3*len(arcs))]
    last = 0
    for clause in source(n, arcs):
        a = last+1
        width = len(clause)
        for j, literal in enumerate(clause):
            chains[abs(literal)-1].append((a, a+2*j+1))
        for t in (0, 1):
            raw = [(1 if x > 0 else -1)*(a+2*j+1+t) for j, x in enumerate(clause)]
            z = raw[0]
            for j in range(1, width):
                left, right = z, raw[j]
                z = a + 2*width + (width-1)*t + j
                cnf.extend([(z, -left), (z, -right), (-z, left, right)])
            cnf.append(((1-2*t)*a, z))
        last += 4*width-1
    shifts = []
    for k, chain in enumerate(chains):
        if k % 3:
            a, b = chain[0]
            shifts.extend([(b,), (b+1,), (a, b), (a, b+1)])
        for (a, x), (b, y) in zip(chain, chain[1:]):
            for t in range(4):
                i, j = divmod(t, 2)
                last += 1
                u, v = (2*i-1)*a, (2*j-1)*b
                cnf.extend([(-last, u), (-last, v), (last, -u, -v),
                            (-last, -x-i, y+j), (-last, -y-j, x+i)])
    labels = variables(last, len(shifts))
    lines = [{prod(labels[-x] for x in clause): 1} for clause in cnf]
    for i in range(1, last+1):
        p = labels[i]
        lines.extend([{p: 1, labels[-i]: 1, 1: 1}, {p*p: 1, p: 1}])
    for j, args in enumerate(shifts, last+1):
        line = {1: 2, labels[j]: 1}
        line.update({labels[i]: 1 for i in args})
        lines.append(line)
    return labels, lines, (len(cnf), last, len(shifts))


def read(doc):
    n, arcs, blocks = doc
    assert type(n) is int and n >= 2
    labels, lines, header = reconstruct(n, arcs)
    nterms = cost = 0
    for terms in blocks:
        row = {}
        assert terms
        for i, scalar, word in terms:
            assert type(i) is int and 0 <= i < len(lines)
            assert type(scalar) is int and 1 <= scalar <= 3
            assert isinstance(word, list)
            nterms += 1
            cost += len(word)
            multiplier = 1
            for x in word:
                assert type(x) is int and x in labels
                multiplier *= labels[x]
            for m, coefficient in lines[i].items():
                key = m*multiplier
                value = row.get(key, 0) ^ (1+(scalar+coefficient-2) % 3)
                if value:
                    row[key] = value
                else:
                    del row[key]
        lines.append(row)
    assert lines[-1] == {1: 1}
    return n, *header, len(blocks), nterms, cost


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) < 2:
        raise SystemExit('Use python3 probe_verify.py certs/lift*.json')
    for file in sys.argv[1:]:
        data = json.loads(Path(file).read_text())
        print(file, read(data), flush=True)
        # An extra copy of a formal variable in the last step must not disappear.
        data[-1][-1] = [[i, c, w + [1]] for i, c, w in data[-1][-1]]
        try:
            read(data)
        except AssertionError:
            continue
        raise AssertionError('Changed last block accepted')
