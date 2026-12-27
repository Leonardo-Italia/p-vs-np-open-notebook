"""Finite checks for Note 25. Standard Python except the optional physical run.

All indices in clauses start at 1. No test establishes an asymptotic bound.
"""
from collections import Counter
from itertools import combinations, product
from math import comb


def words(r):
    return product((0, 1), repeat=r)


def lift(v, formula, d):
    """Use one address for each variable and each clause, 2**d lanes.
    Track which variables could be live at each wire and stage.
    """
    assert v > 0 and d > 0
    assert all(1 <= len(c) <= 3 and all(0 < abs(x) <= v for x in c)
               for c in formula)
    L = 1 << d
    clauses = []
    tags = [None]
    rules = []

    def fresh(tag=None):
        tags.append(tag)
        return len(tags)-1

    def gate(ins, pred, tag=None):
        z = fresh(tag)
        rules.append((z, ins, pred))
        for row in words(len(ins)):
            out = int(pred(*row))
            clauses.append(tuple(-x if b else x for x, b in zip(ins, row))
                           + ((z if out else -z),))
        return z

    addr = [[fresh() for _ in range(d)] for _ in range(v+len(formula))]
    data = [[fresh((i, None, 0, l)) for l in range(L)] for i in range(v)]
    for j, clause in enumerate(formula):
        b = v+j
        outputs = []
        for lit in clause:
            i = abs(lit)-1
            prev = data[i]
            for t in range(d):
                move = gate((addr[i][t], addr[b][t]), lambda x, y: x ^ y)
                layer = []
                for l in range(L):
                    x, y = prev[l], prev[l ^ (1 << t)]
                    z = fresh((i, b, t+1, l))
                    rules.append((z, (move, x, y), lambda c, u, w: w if c else u))
                    clauses.extend([(move, -x, z), (move, x, -z),
                                    (-move, -y, z), (-move, y, -z)])
                    layer.append(z)
                prev = layer
            outputs.append([u if lit > 0 else -u for u in prev])

        for l in range(L):
            match = [x if (l >> t) & 1 else -x for t, x in enumerate(addr[b])]
            flag = match[0]
            for x in match[1:]:
                flag = gate((flag, x), lambda y, z: y & z)
            row = tuple(col[l] for col in outputs)
            if len(row) <= 2:
                clauses.append((-flag, *row))
            else:
                z = gate(row[:2], lambda x, y: x | y,
                         tuple((abs(lit)-1, b, d, l) for lit in clause[:2]))
                clauses.append((-flag, z, row[2]))
    return len(tags)-1, clauses, addr, data, rules, tags


def literal(x, lit):
    return int(x[abs(lit)] == (lit > 0))


def valid(x, clauses):
    return all(any(literal(x, lit) for lit in c) for c in clauses)


def complete(lifted, indices, arrays):
    _, _, addr, data, rules, _ = lifted
    x = {name: (idx >> t) & 1
         for row, idx in zip(addr, indices) for t, name in enumerate(row)}
    for names, values in zip(data, arrays):
        x.update(zip(names, values))
    for z, ins, pred in rules:
        x[z] = int(pred(*(literal(x, lit) for lit in ins)))
    assert len(x) == lifted[0]
    return x


def active(tag, indices):
    """Return possible original variable IDs using the prescribed substitutions."""
    if tag is None:
        return set()
    if type(tag[0]) is tuple:
        return set.union(*(active(t, indices) for t in tag))
    i, b, stage, l = tag
    mask = (1 << stage)-1
    lane = indices[i] & ~mask
    if b is not None:
        lane |= indices[b] & mask
    return {i} if lane == l else set()


def physical():
    """Stream exact pairs of set-bit positions to the public decoder."""
    from check import cubic, positive
    from integration import bipartite
    from mod3 import signed
    from mod3_physical import compiled, layout_rows
    from mod3_weights import decode

    for F in [[(1,)], [(1,), (-1,)]]:
        n, formula, *_ = lift(1, F, 1)
        rows, match = layout_rows(cubic(positive(n, formula)))
        p, _, _ = bipartite(rows, match, None)
        N, stream = compiled(p)
        print("physical dimensions", len(F), n, len(formula), len(p), N, flush=True)

        def reverse_pairs():
            count = 0
            shared = 0
            for i, j in stream:
                assert (i-j) % 2 and max(i, j) < N and min(i, j) >= 0
                assert {i, j} != {N-2, N-1}
                if abs(i-j) == 1:
                    assert min(i, j) % 2
                    shared += 1
                count += 1
                yield j, i
            assert count == N and shared == N//2-1

        got = signed(decode(N, reverse_pairs()))
        names = sorted({i for c in got for i, b in c})
        assert len(names) == n and len(got) == len(formula)
        ren = {x: j+1 for j, x in enumerate(names)}
        cnf = [tuple(ren[i] if b else -ren[i] for i, b in c) for c in got]
        count = sum(valid(dict(enumerate(x, 1)), cnf) for x in words(n))
        expected = 8 if len(F) == 1 else 0
        assert count == expected
        print("from final weights, decoded satisfying assignments", count, flush=True)


def lift_checks():
    # Includes repetitions, tautologies, both unit controls and every binary
    # clause on two variables. Test arbitrary inactive data, not just zeros.
    cases = [(1, [row], 1) for k in (1, 2, 3) for row in product((1, -1), repeat=k)]
    cases += [(1, [(x,), (y,)], 1) for x, y in product((1, -1), repeat=2)]
    cases += [(2, [row], 1) for row in product((1, -1, 2, -2), repeat=2)]
    cases += [(2, [(2, -1, 1)], 2), (2, [(-1, 2, -1)], 2)]
    count = brute = 0
    for v, formula, d in cases:
        L = 1 << d
        inst = lift(v, formula, d)
        n, clauses = inst[:2]
        assert all(1 <= len(c) <= 3 for c in clauses)
        lifted_yes = 0
        for indices in product(range(L), repeat=v+len(formula)):
            for word in words(v*L):
                arrays = [word[i*L:(i+1)*L] for i in range(v)]
                source = {i+1: row[indices[i]] for i, row in enumerate(arrays)}
                x = complete(inst, indices, arrays)
                yes = valid(x, clauses)
                assert valid(source, formula) == yes
                lifted_yes += yes
                count += 1
        direct = sum(valid(dict(enumerate(x, 1)), formula) for x in words(v))
        assert lifted_yes == direct * L**(v+len(formula))*2**(v*(L-1))
        if n <= 14:
            # Counts computed from the CNF itself, without the gate rules.
            assert sum(valid(dict(enumerate(x, 1)), clauses)
                       for x in words(n)) == lifted_yes
            brute += 1
    print("lifts", len(cases), "completions", count, "brute CNFs", brute)


def dependency_checks():
    # For every address choice compare each predicted support with the
    # actual essential inputs obtained by flipping one original variable.
    cases = [(3, [(1, -2, 3)], 2),
             (2, [(1, -1, -2), (-1, 2, 1)], 2),
             (2, [(1, 2, -1)], 3)]
    checks = strict = 0
    for v, formula, d in cases:
        L = 1 << d
        inst = lift(v, formula, d)
        tags = inst[-1]
        for indices in product(range(L), repeat=v+len(formula)):
            values = {}
            for x in words(v):
                data = [tuple(x[i] if l == indices[i] else 0 for l in range(L))
                        for i in range(v)]
                result = complete(inst, indices, data)
                assert valid(result, inst[1]) == valid(dict(enumerate(x, 1)), formula)
                values[x] = result
            for z in range(1, inst[0]+1):
                observed = {i for i in range(v) if any(
                    values[x][z] != values[x[:i]+(1,)+x[i+1:]][z]
                    for x in values if not x[i])}
                predicted = active(tags[z], indices)
                assert observed <= predicted
                strict += observed != predicted
                checks += 1
    assert strict > 0
    print("dependencies", checks, "strict overestimates", strict)


def collision_checks():
    # Two disjoint ternary clauses, all addresses exhausted, before transfer.
    d = 2
    L = 1 << d
    tags = lift(6, [(1, 2, 3), (-4, -5, -6)], d)[-1]
    pool = {tag for tag in tags if tag is not None and type(tag[0]) is int}
    groups = [
        [(i, 6+i//3, d, 0) for i in range(6)],
        [(i, 6+i//3, 1, i % L) for i in range(6)],
        [(i, None, 0, i % L) for i in range(6)],
        [(i, 6+i//3, 1+i%2, i//3) for i in range(6)] +
        [(i, None, 0, i % L) for i in (0, 3)]]
    assert all(set(g) <= pool for g in groups)
    N = L**8
    for g in groups:
        hist = Counter()
        for indices in product(range(L), repeat=8):
            z = len(set().union(*(active(t, indices) for t in g)))
            hist[z] += 1
        for r in (1, 2):
            assert sum(c for z, c in hist.items() if z >= 3*r)*L**r <= N*comb(len(g), r)
        if g == groups[0]:
            assert hist[6]*L**2 == N and hist[6]*L**6 != N
        print("collision histogram", sorted(hist.items()))
    # With all inputs at the same final lane, three events in a clause
    # are identical. Their joint probability is 1/L rather than 1/L**3.
    first = groups[0][:3]
    assert sum(all(active(t, x) for t in first)
               for x in product(range(L), repeat=7)) == L**6


def tree_checks(p):
    """Test pending leaves against exact probabilities in a small legal model.

    Five triangles share a central vertex. In triangle i expose edges
    center -> a_i -> b_i, called x_i and y_i. Keep b_i -> center hidden.
    Each a_i has charge 1 and set the central charge for total 1.
    The giant always contains the center and the five b_i. The joint
    projection on the ten exposed edges is y_i = x_i + 1.
    """
    from fractions import Fraction
    domain = range(p)
    points = [tuple(a for v in x for a in (v, (v+1) % p))
              for x in product(domain, repeat=5)]
    # A factor is false on the single indicated pattern of its scope.
    factors = [
        [((2*i+1,), (1,)) for i in range(1, 5)],
        [((0, 2*i+1), (0, 1)) for i in range(1, 5)],
        [((0, 1), (0, 0))],  # always true locally
        [((0, 1), (0, 1)), ((0,), (1,))],
        [((2*i, 2*i+1), (0, 1)) for i in range(1, 5)]]
    pending, leaves = [], []

    def agrees(point, pat):
        return all(point[i] == b for i, b in pat)

    def visit(path, terms, stage):
        rows = [x for x in points if agrees(x, path)]
        if not rows:
            return
        family = []
        used = set()
        for term in terms:
            if not any(agrees(x, term) for x in rows):
                continue
            left = term-path
            if not left:
                leaves.append((path, terms, 0))
                return
            assert len(left) <= 3-stage
            support = {i for i, _ in left}
            if used.isdisjoint(support):
                used.update(support)
                family.append(left)
        if not family:
            leaves.append((path, terms, 1))
        elif len(family) >= (2 if stage == 1 else 3):
            # For this test use blocks in distinct petals. Independence is
            # explicit in the projection, without an asymptotic distance test.
            petals = [{i//2 for i, _ in pat} for pat in family]
            assert sum(map(len, petals)) == len(set.union(*petals))
            pending.append((path, terms, family, stage))
        else:
            for a in product(domain, repeat=len(used)):
                visit(path | frozenset(zip(sorted(used), a)), terms, stage+1)

    for fs in factors:
        visit(frozenset(), [frozenset(zip(s, w)) for s, w in fs], 1)
    assert {stage for *_, stage in pending} == {1, 2}
    for path, terms, truth in leaves:
        if truth:
            assert all(not agrees(x, term) for x in points if agrees(x, path)
                       for term in terms)
        else:
            assert any(term <= path for term in terms)
    # A uniform legal point and an independent fair mask project to exactly
    # the Note 25 law on these edges. Compute all misses by counting masks.
    numerators = [0]*len(pending)
    total = all_hits = 0
    members = [[(sum(1 << i for i, _ in pat), pat) for pat in family]
               for _, _, family, _ in pending]
    for x in points:
        eligible = [[m for m, pat in family if agrees(x, pat)] for family in members]
        for mask in range(1 << 10):
            hits = [any(mask & m == m for m in choices) for choices in eligible]
            for i, hit in enumerate(hits):
                numerators[i] += not hit
            total += 1
            if all(hits):
                all_hits += 1
                fixed = frozenset((i, a) for i, a in enumerate(x) if (mask >> i) & 1)
                for path, terms, _, _ in pending:
                    assert any(term <= path | fixed for term in terms)
    assert 0 < all_hits < total
    for m, (_, _, family, _) in zip(numerators, pending):
        assert Fraction(m, total) <= (1-Fraction(1, (2*p)**2))**len(family)
    print("prime", p, "pending", len(pending), "simultaneous", all_hits, "of", total)


def pair_checks(p):
    """Eight doubled spokes oriented towards a hub of total charge one.
    Correcting the hub gives opposite edge values within each pair. A
    deletion of at most six edges isolates at most three leaves.
    """
    pairs = tuple(range(8))
    names = {tuple(zip(pair, addr)) for pair in combinations(pairs, 2)
             for addr in words(2)}
    assert len(names) == 112
    tried = 0
    for fixed, value in [(None, 0)]+list(product(range(16), range(p))):
        available = [i for i in pairs if fixed is None or i != fixed//2]
        a, b = available[:2]
        for addresses in words(8):
            group = ((a, addresses[a]), (b, addresses[b]))
            assert group in names
            # Use only a slice of the full corrected solutions. A clash here
            # is already enough to falsify every single-edge table.
            outputs = [dict() for _ in range(16)]
            for u, v in product(range(p), repeat=2):
                flow = [0]*16
                if fixed is not None:
                    flow[fixed], flow[fixed ^ 1] = value, (-value) % p
                flow[2*a], flow[2*a+1] = u, (-u) % p
                flow[2*b], flow[2*b+1] = v, (-v) % p
                assert all((flow[2*i]+flow[2*i+1]) % p == 0 for i in pairs)
                assert fixed is None or flow[fixed] == value
                banks = [(int(l == addresses[i] and flow[2*i] == 0))
                         for i in pairs for l in range(2)]
                result = all(banks[2*i+l] for i, l in group)
                for e, t in enumerate(flow):
                    outputs[e].setdefault(t, set()).add(result)
            assert all(any(len(v) == 2 for v in obs.values()) for obs in outputs)
            tried += len(outputs)
    print("prime", p, "conjunctions", len(names), "single-edge conflicts", tried)


if __name__ == "__main__":
    import sys
    if not __debug__:
        raise RuntimeError("Enable assertions")
    if sys.argv[1:] == ["--physical"]:
        physical()
    elif sys.argv[1:]:
        raise SystemExit("use no arguments or --physical")
    else:
        lift_checks()
        dependency_checks()
        collision_checks()
        tree_checks(2)
        tree_checks(3)
        pair_checks(2)
        pair_checks(3)
