"""Exact finite checks for the research notebook. Run with Python 3.10+."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations, product
from random import Random

from passive_cycle import passive_cycle, conflict_quotient
from mixed_scan import mixed_scan
from run_counting import count_by_runs


# Paths are listed in graph order, with column labels relative to each block.
IDENTITIES = {
    0: ((0, 4, 3, 1, 2), 10, ((10,), (17, 24))),
    1: ((0, 1, 3, 4, 5, 6, 2), 85, ((3, 10, 24, 48), (48, 96, 68))),
}
BRIDGE = ((0, 3, 2, 5, 1, 4), 21, (9, 12))
CLOSURE = ((0, 2, 3, 1, 5, 4, 6), 85, (5, 80))
A0 = ((0, 0, 0, 2), (2, 1, 1, 0), (0, -1, 1, 2), (-2, 1, 1, 0))
A1 = tuple((row[3], row[1], row[2], row[0]) for row in A0)
D0 = ((0, 2, -2, 2), (1, 1, 1, 0), (0, -2, 2, 0), (-1, 1, 1, 0))
D1 = tuple((row[3], row[1], row[2], row[0]) for row in D0)


def bit(integer, index):
    return (integer >> index) & 1


def weights(edges):
    return [(1 << u) + (1 << v) for u, v in edges]


def target(bits):
    return sum(value << i for i, value in enumerate(bits))


def add_block(bits, pattern, separator=True):
    start = len(bits)
    bits.extend(pattern)
    if separator:
        bits.append(0)
    return start


def core(clauses):
    """Reduce a nonempty positive exact-one 3-CNF to a forest of paths."""
    bits, edges = [], []
    occurrences = {}
    for clause_index, clause in enumerate(clauses):
        for literal_index, name in enumerate(clause):
            occurrences.setdefault(name, []).append(3 * clause_index + literal_index)
    ports = {}
    for positions in occurrences.values():
        k = len(positions)
        start = add_block(bits, [0] * k + [1, 1])
        ports.update((position, start + j) for j, position in enumerate(positions))
        edges.extend(((start, start + k + 1), (start + k, start + k + 1)))
    for clause_index in range(len(clauses)):
        col = add_block(bits, (0, 1))
        cap = add_block(bits, (0, 1, 1))
        i = 3 * clause_index
        edges.extend(
            ((col, ports[i]), (col + 1, ports[i + 1]), (col + 1, ports[i + 2]),
             (col, cap), (cap, cap + 2), (cap + 1, cap + 2))
        )
    return bits, edges


def path_ends(size, edges):
    adjacent = [[] for _ in range(size)]
    for u, v in edges:
        adjacent[u].append(v)
        adjacent[v].append(u)
    assert all(len(neighbors) <= 2 for neighbors in adjacent)
    seen, paths = set(), []
    for start, neighbors in enumerate(adjacent):
        if start in seen or len(neighbors) > 1:
            continue
        current = start
        while current is not None:
            seen.add(current)
            last = current
            current = next((v for v in adjacent[current] if v not in seen), None)
        paths.append((start, last))
    assert len(seen) == size, "the components must be paths, including singletons"
    return paths


def alternating_cycle(original_bits, original_edges):
    """Insert carry identities, then connect the path components into one cycle."""
    bits, edges, _, _ = cycle_layout(original_bits, original_edges)
    return bits, edges


def cycle_layout(original_bits, original_edges):
    bits, edges, translated, insertions = [], [], [], []

    def insert(path, local_target, configurations, tails=(), *, column=None):
        start = add_block(bits, (bit(local_target, j) for j in range(len(path))), False)
        order = [start + j for j in path]
        if tails:
            order = [tails[0], *order, tails[1]]
        edges.extend(zip(order, order[1:]))
        insertions.append((start, configurations, column))

    for column, value in enumerate(original_bits):
        if bits and bits[-1] == value:
            insert(*IDENTITIES[1 - value], column=column)
        translated.append(len(bits))
        bits.append(value)
    edges.extend((translated[u], translated[v]) for u, v in original_edges)
    paths = path_ends(len(bits), edges)
    for (_, end), (start, _) in zip(paths, paths[1:]):
        insert(*BRIDGE, (end, start))
    insert(*CLOSURE, (paths[-1][1], paths[0][0]))
    return bits, edges, translated, insertions


def assert_cycle(bits, edges):
    size = len(bits)
    assert size >= 6 and size % 2 == 0
    assert bits == [j % 2 for j in range(size)]
    assert len(edges) == len(set(map(frozenset, edges))) == size
    adjacent = [set() for _ in bits]
    for u, v in edges:
        assert u != v
        adjacent[u].add(v)
        adjacent[v].add(u)
    assert all(len(neighbors) == 2 for neighbors in adjacent)
    pending, seen = [0], {0}
    for u in pending:
        for v in adjacent[u] - seen:
            seen.add(v)
            pending.append(v)
    assert len(seen) == size
    assert target(bits) == 2 * ((1 << size) - 1) // 3
    assert max(weights(edges)) < target(bits)


def count_subsets(items, total):
    """Independent exact integer search with suffix bounds."""
    items = sorted(items, reverse=True)
    suffix = [0] * (len(items) + 1)
    for i in range(len(items) - 1, -1, -1):
        suffix[i] = items[i] + suffix[i + 1]
    memo = {}

    def count(i, remaining):
        if remaining == 0:
            return 1
        if remaining < 0 or remaining > suffix[i]:
            return 0
        key = (i, remaining)
        if key not in memo:
            memo[key] = count(i + 1, remaining) + count(i + 1, remaining - items[i])
        return memo[key]

    return count(0, total)


def count_formula(clauses):
    names = sorted(set().union(*map(set, clauses)))
    return sum(
        all(sum(assignment[v] for v in clause) == 1 for clause in clauses)
        for values in product((0, 1), repeat=len(names))
        for assignment in (dict(zip(names, values)),)
    )


def check_block_tables():
    for path, local_target, configurations in (*IDENTITIES.values(), BRIDGE, CLOSURE):
        is_identity = (path, local_target, configurations) in IDENTITIES.values()
        items = weights(zip(path, path[1:]))
        if not is_identity:
            items = [1 << path[0], *items, 1 << path[-1]]
        for incoming in (0, 1):
            for outgoing in (0, 1):
                required = local_target + (outgoing << len(path)) - incoming
                found = [
                    tuple(w for w, chosen in zip(items, bits) if chosen)
                    for bits in product((0, 1), repeat=len(items))
                    if sum(w * chosen for w, chosen in zip(items, bits)) == required
                ]
                if is_identity and incoming == outgoing:
                    expected = [configurations[incoming]]
                elif not is_identity and incoming == outgoing == 0:
                    expected = [configurations]
                else:
                    expected = []
                assert found == expected, (path, incoming, outgoing, found)


def check_alternating_reduction():
    check_block_tables()
    atoms = list(combinations_with_replacement(range(3), 3))
    formulas = [(a,) for a in atoms] + list(combinations_with_replacement(atoms, 2))
    rng = Random(73501)
    formulas.extend(
        tuple(tuple(rng.randrange(6) for _ in range(3)) for _ in range(rng.randint(3, 5)))
        for _ in range(100)
    )
    positive, max_columns = 0, 0
    for formula in formulas:
        original_bits, original_edges = core(formula)
        bits, edges = alternating_cycle(original_bits, original_edges)
        assert_cycle(bits, edges)
        expected = count_formula(formula)
        assert count_subsets(weights(original_edges), target(original_bits)) == expected
        assert count_subsets(weights(edges), target(bits)) == expected, formula
        positive += bool(expected)
        max_columns = max(max_columns, len(bits))
    return len(formulas), positive, max_columns


def affine_tseitin_core(vertex_count, graph_edges, charged_vertex, doubled_bits):
    """Build the cubic Tseitin path forest and evaluate twice its affine edge values."""
    bits, edges, values = [], [], []
    ports = [[] for _ in range(vertex_count)]

    def edge(u, v, value):
        edges.append((u, v))
        values.append(value)

    def cap(column, value):
        start = add_block(bits, (0, 1, 1))
        edge(column, start, value)
        edge(start, start + 2, value)
        edge(start + 1, start + 2, 2 - value)

    for (u, v), value in zip(graph_edges, doubled_bits):
        start = add_block(bits, (0, 0, 1, 1))
        ports[u].append((start, value))
        ports[v].append((start + 1, value))
        edge(start, start + 3, value)
        edge(start + 2, start + 3, 2 - value)

    for vertex, ((u, a), (v, b), (w, c)) in enumerate(ports):
        charge = int(vertex == charged_vertex)
        start = add_block(bits, (0, charge, 1))
        quotient, remainder = divmod(a + b + c - 2 * charge, 2)
        assert remainder == 0
        edge(u, start, a)
        edge(v, start + 1, b)
        edge(w, start + 1, c)
        cap(start, a)
        cap(start + 2, 2 - quotient)

    return bits, edges, values


def cycle_with_opposite_matching(vertex_count):
    halfway = vertex_count // 2
    return (
        [(v, (v + 1) % vertex_count) for v in range(vertex_count)]
        + [(v, v + halfway) for v in range(halfway)]
    )


def check_carry_windows():
    cases = 0
    column_types = tuple(product(range(3), range(2)))
    for size in range(6):
        for columns in product(column_types, repeat=size):
            residuals = tuple(selected - wanted for selected, wanted in columns)
            residual = target(residuals)
            for i in range(size + 1):
                low = residuals[:i]
                carry = -target(residuals[i:])
                scale = 1 << i
                slack_below = 1 + target(tuple(value + 1 for value in low))
                slack_above = 2 + target(tuple(2 - value for value in low))
                assert scale * (carry + 1) + residual == slack_below >= 1
                assert scale * (2 - carry) - residual == slack_above >= 2
                if residual == 0:
                    assert carry in (0, 1)
                cases += 1
    return cases


def check_affine_tseitin():
    evaluations = 0
    for vertex_count in (4, 6, 8, 10, 12):
        graph_edges = cycle_with_opposite_matching(vertex_count)
        for charged_vertex in (0, vertex_count - 1):
            for basis_index in range(-1, len(graph_edges)):
                # The zero vector and each unit vector determine an affine polynomial.
                doubled_bits = [2 * int(j == basis_index) for j in range(len(graph_edges))]
                bits, edges, values = affine_tseitin_core(
                    vertex_count, graph_edges, charged_vertex, doubled_bits
                )
                selected = [0] * len(bits)
                for (u, v), value in zip(edges, values):
                    selected[u] += value
                    selected[v] += value
                carries = [0]
                for degree, wanted in zip(selected, bits):
                    carry, remainder = divmod(degree + carries[-1] - 2 * wanted, 2)
                    assert remainder == 0
                    carries.append(carry)
                assert carries[-1] == 0

                cycle_bits, cycle_edges, translated, insertions = cycle_layout(bits, edges)
                assert_cycle(cycle_bits, cycle_edges)
                assert len(cycle_bits) == 194 * vertex_count - 14
                moved_edges = [(translated[u], translated[v]) for u, v in edges]
                doubled_sum = sum(w * value for w, value in zip(weights(moved_edges), values))
                for start, configurations, column in insertions:
                    # The connector's two terminal edges have selection zero.
                    if column is None:
                        local_sum = 2 * sum(configurations)
                    else:
                        zeros, ones = configurations
                        carry = carries[column]
                        local_sum = (2 - carry) * sum(zeros) + carry * sum(ones)
                    doubled_sum += local_sum << start
                assert doubled_sum == 2 * target(cycle_bits)
                evaluations += 1

    # Both polynomials have individual degree at most two in each sign variable.
    local_cases = 0
    for sign in (-1, 1):
        for a, b, c in product((-1, 0, 1), repeat=3):
            total = a + b + c
            parity = a * b * c - sign
            lhs = (2 + sign - total) * (sign - total - 2)
            rhs = (
                2 * total * parity
                + (1 - 2 * b * c) * (a * a - 1)
                + (1 - 2 * a * c) * (b * b - 1)
                + (1 - 2 * a * b) * (c * c - 1)
            )
            assert lhs == rhs
            local_cases += 1
    return evaluations, local_cases


def bounded_xor_lines(equations, width):
    """Close the Boolean-sign equations under binary sums up to the given width."""
    lines = [(0, 0), *dict.fromkeys((mask, b) for mask, b in equations if mask.bit_count() <= width)]
    seen = set(lines)
    for index, (mask, charge) in enumerate(lines):
        for other, other_charge in lines[:index]:
            merged = mask ^ other, charge ^ other_charge
            if merged not in seen and merged[0].bit_count() <= width:
                seen.add(merged)
                if merged == (0, 1):
                    return seen
                lines.append(merged)
    return seen


def optimal_carving_tree(vertex_count, edges):
    """Find an optimal binary tree of vertex cuts by subset dynamic programming."""
    full = (1 << vertex_count) - 1
    widths, splits = [0] * (full + 1), [0] * (full + 1)
    for vertices in range(1, full + 1):
        cut = sum(bit(vertices, u) != bit(vertices, v) for u, v in edges)
        anchor = vertices & -vertices
        if vertices == anchor:
            widths[vertices] = cut
            continue
        best = len(edges) + 1
        part = (vertices - 1) & vertices
        while part:
            if part & anchor:
                cost = max(cut, widths[part], widths[vertices ^ part])
                if cost < best:
                    best, splits[vertices] = cost, part
                    if best == cut:
                        break
            part = (part - 1) & vertices
        widths[vertices] = best

    def reconstruct(vertices):
        part = splits[vertices]
        if not part:
            return vertices.bit_length() - 1
        return reconstruct(part), reconstruct(vertices ^ part)

    return widths[full], reconstruct(full)


def check_carving_tree(vertex_count, edges, equations):
    width, tree = optimal_carving_tree(vertex_count, edges)

    def evaluate(branch):
        if isinstance(branch, int):
            mask, charge = equations[branch]
            return 1 << branch, mask, charge, mask.bit_count()
        left, right = branch
        left_vertices, left_mask, left_charge, left_width = evaluate(left)
        right_vertices, right_mask, right_charge, right_width = evaluate(right)
        assert not left_vertices & right_vertices
        mask = left_mask ^ right_mask
        return (
            left_vertices | right_vertices,
            mask,
            left_charge ^ right_charge,
            max(left_width, right_width, mask.bit_count()),
        )

    assert evaluate(tree) == ((1 << vertex_count) - 1, 0, 1, width)
    assert (0, 1) in bounded_xor_lines(equations, width)
    assert (0, 1) not in bounded_xor_lines(equations, width - 1)
    return width


def incident_edge_bits(vertex_count, edges):
    incident = [[] for _ in range(vertex_count)]
    for i, (u, v) in enumerate(edges):
        incident[u].append(1 << i)
        incident[v].append(1 << i)
    return incident


def check_small_graph_carving():
    checked = 0
    for size in range(2, 6):
        possible = tuple(combinations(range(size), 2))
        for selected in product((False, True), repeat=len(possible)):
            edges = [edge for edge, keep in zip(possible, selected) if keep]
            adjacent = [[] for _ in range(size)]
            for u, v in edges:
                adjacent[u].append(v)
                adjacent[v].append(u)
            reached, queue = {0}, [0]
            for v in queue:
                for u in adjacent[v]:
                    if u not in reached:
                        reached.add(u)
                        queue.append(u)
            if len(reached) != size:
                continue
            incident = incident_edge_bits(size, edges)
            equations = [(sum(ports), int(v == 0)) for v, ports in enumerate(incident)]
            check_carving_tree(size, edges, equations)
            checked += 1
    return checked


def check_merge_square_degrees():
    checked = 0
    for a, b, c in product(range(7), repeat=3):
        def degree(p, q, r):
            return 2 * max(
                p + q + r,
                (a - p) + (b - q) + r,
                (a - p) + q + (c - r),
                p + (b - q) + (c - r),
            )

        odd_parts = a % 2 + b % 2 + c % 2
        expected = a + b + c + (2 if odd_parts == 2 else odd_parts % 2)
        optimum = min(degree(p, q, r) for p, q, r in product(
            range(a + 1), range(b + 1), range(c + 1)
        ))
        width = max(a + b, a + c, b + c)
        assert optimum == degree(a // 2, b // 2, c // 2) == expected
        assert optimum <= 2 * ((3 * width + 3) // 4)
        checked += 1
    return checked


def monomial_masks(variable_count, degree):
    return [
        sum(1 << variable for variable in variables)
        for size in range(degree + 1)
        for variables in combinations(range(variable_count), size)
    ]


def check_xor_width_moments():
    graphs = [(n, cycle_with_opposite_matching(n)) for n in (4, 6, 8, 10, 12)]
    # Petersen graph: outer pentagon, inner star, and corresponding spokes.
    outer_cycle = [(v, (v + 1) % 5) for v in range(5)]
    inner_star = [(5 + v, 5 + (v + 2) % 5) for v in range(5)]
    spokes = [(v, 5 + v) for v in range(5)]
    graphs.append((10, outer_cycle + inner_star + spokes))
    widths = []
    for vertex_count, edges in graphs:
        incident = incident_edge_bits(vertex_count, edges)
        equations = [(sum(ports), int(v == 0)) for v, ports in enumerate(incident)]
        width = check_carving_tree(vertex_count, edges, equations)
        widths.append(width)
        degree = 2 * ((width - 1) // 2)
        lines = bounded_xor_lines(equations, max(3, degree))
        moments = {mask: 1 - 2 * charge for mask, charge in lines}
        assert len(moments) == len(lines) and moments[0] == 1

        basis = monomial_masks(len(edges), degree // 2)
        rows = []
        for mask in basis:
            representative = next(other for other in basis if moments.get(mask ^ other, 0))
            rows.append((mask, representative, moments[mask ^ representative]))
        for mask, rep, sign in rows:
            for other, other_rep, other_sign in rows:
                expected = sign * other_sign if rep == other_rep else 0
                assert moments.get(mask ^ other, 0) == expected

        multipliers = monomial_masks(len(edges), degree - 2)
        for vertex, ports in enumerate(incident):
            sign = -1 if vertex == 0 else 1
            for single in ports:
                pair = sum(ports) ^ single
                for multiplier in multipliers:
                    assert moments.get(multiplier ^ pair, 0) == sign * moments.get(multiplier ^ single, 0)
    return widths


def degree_vectors(bits):
    def visit(i, carry, degrees):
        if i == len(bits):
            if not carry:
                yield degrees
            return
        for following in (0, 1):
            degree = bits[i] + 2 * following - carry
            if 0 <= degree <= 2:
                yield from visit(i + 1, following, (*degrees, degree))

    return visit(0, 0, ())


def cycle_penalty(cycle, degrees, seed):
    value, score = seed, 0
    for vertex in cycle:
        value = degrees[vertex] - value
        score += value * (value - 1)
    return score + (value - seed) ** 2


def check_cycle_counting():
    rng = Random(841)
    cases, multiple, schedules = 0, 0, 0
    for size in range(3, 13):
        for _ in range(24):
            vertices = list(range(size))
            rng.shuffle(vertices)
            cycles = [vertices]
            if size >= 6 and rng.randrange(2):
                cut = rng.randrange(3, size - 2)
                cycles = [vertices[:cut], vertices[cut:]]
            edges = [(v, cycle[(i + 1) % len(cycle)])
                     for cycle in cycles for i, v in enumerate(cycle)]
            wanted = rng.randrange(1 << size)
            found = 0
            for degrees in degree_vectors([bit(wanted, j) for j in range(size)]):
                schedules += 1
                scores = [(cycle_penalty(c, degrees, 0), cycle_penalty(c, degrees, 1))
                          for c in cycles]
                if sum(a * b for a, b in scores) == 0:
                    free = sum(a == b == 0 for a, b in scores)
                    assert free == sum(len(c) % 2 == 0 and all(degrees[v] == 1 for v in c)
                                       for c in cycles)
                    found += 1 << free
            assert found == count_subsets(weights(edges), wanted)
            cases += 1
            multiple += len(cycles) > 1
    return cases, multiple, schedules


def check_open_matchgates():
    for t, matrix in enumerate((A0, A1)):
        # Exterior coordinate order is incoming carry, the two choices, outgoing carry.
        phi = {0: 1, 4: 1, 3: 1, 10: 1, 7: 1, 14: -1}
        for c, d, slot in product(range(2), range(2), range(4)):
            lhs = sum(matrix[slot][ab] for ab in range(4)
                      if ab.bit_count() + c == t + 2 * d)
            index = c | (slot << 1) | (d << 3)
            assert lhs == 2 * phi.get(index ^ (1 if t else 8), 0)
    checked = 0
    for length in range(1, 4):
        for target_word in product((0, 1), repeat=length):
            v = []
            for state in range(1 << (2 * length)):
                dp = [1, 0]
                for i, t in enumerate(target_word):
                    row = (A0, A1)[t][(state >> (2 * i)) & 3]
                    dp = [
                        sum(dp[c] * sum(row[ab] for ab in range(4)
                                        if ab.bit_count() + c == t + 2 * d)
                            for c in (0, 1))
                        for d in (0, 1)
                    ]
                v.append(dp[0])
            for parity in (0, 1):
                signature = [x if i.bit_count() % 2 == parity else 0 for i, x in enumerate(v)]
                for a, b in product(range(len(v)), repeat=2):
                    different = a ^ b
                    value, sign = 0, 1
                    while different:
                        low_bit = different & -different
                        value += sign * signature[a ^ low_bit] * signature[b ^ low_bit]
                        different ^= low_bit
                        sign = -sign
                    assert value == 0
                    checked += 1
    return checked


def rank_mod(matrix_columns, modulus=1009):
    basis = {}
    for column in matrix_columns:
        v = [x % modulus for x in column]
        for i, a in enumerate(v):
            if not a:
                continue
            if i not in basis:
                inv = pow(a, -1, modulus)
                basis[i] = [x * inv % modulus for x in v]
                break
            w = basis[i]
            for j in range(i, len(v)):
                v[j] = (v[j] - a * w[j]) % modulus
    return len(basis)


def clifford_word(values, word):
    for operator in reversed(word):
        mask = 1 << (operator // 2)
        prefix = (mask << (operator % 2)) - 1
        values = [(-1 if ((j ^ mask) & prefix).bit_count() % 2 else 1) * values[j ^ mask]
                  for j in range(len(values))]
    return values


def check_triangle_rank():
    # D is 4 A^{-T}; check the normalization before evaluating the closed triangle.
    for a, d in ((A0, D0), (A1, D1)):
        for i, j in product(range(4), repeat=2):
            assert sum(a[k][i] * d[k][j] for k in range(4)) == 4 * (i == j)
    vectors = []
    for state in range(64):
        total = 0
        for assignment in range(8):
            term = 1
            for i, matrix in enumerate((D1, D1, D0)):
                local_choice = bit(assignment, i) + 2 * bit(assignment, (i - 1) % 3)
                term *= matrix[(state >> (2 * i)) & 3][local_choice]
            total += term
        vectors.append(total)
    assert sum(x * x for x in vectors) == 2616
    columns, ranks = [], []
    for degree in range(4):
        columns.extend(clifford_word(vectors, w) for w in combinations(range(12), degree))
        ranks.append(rank_mod(columns))
    assert ranks == [1, 13, 63, 64], ranks
    return ranks


def check_local_constraints():
    cases = 0
    examples = (
        ((2, 2, 2), (1, 1, 1), 1),
        ((3, 4, 5), (1, 2, 3), 1),
        ((2,) * 6, (1,) * 6, 2),
    )
    for sizes, forbidden, group_size in examples:
        for values in product(*(range(size) for size in sizes)):
            matches = tuple(value == blocked for value, blocked in zip(values, forbidden))
            a, b, c = (
                all(matches[i:i + group_size]) for i in range(0, len(matches), group_size)
            )
            degrees = (int(a), 1 - b, 1 - a, int(b), 1 - c, 1 - c)
            solutions = sum(
                all(wires[j - 1] + wires[j] == degree for j, degree in enumerate(degrees))
                for wires in product((0, 1), repeat=len(degrees))
            )
            assert solutions == (values != forbidden), (values, solutions)
            cases += 1
    return cases


def smallest_forbidden_triple_cycle():
    assignments = tuple(product((0, 1), repeat=3))
    degree_profiles = {
        tuple(table[assignment[variable]] for assignment in assignments)
        for variable in range(3)
        for table in product(range(3), repeat=2)
    }
    dead = (-1, -1)
    frontier = {((0, 1),) * len(assignments)}
    for length in range(1, 7):
        advanced = set()
        for state in frontier:
            for profile in degree_profiles:
                updated = tuple(
                    tuple(degree - bit if bit != -1 and 0 <= degree - bit <= 1 else -1
                          for bit in wire_map)
                    for wire_map, degree in zip(state, profile)
                )
                # An allowed assignment with neither entering bit feasible
                # cannot be recovered by adding columns.
                if dead not in updated[:-1]:
                    advanced.add(updated)
        frontier = advanced
        if length >= 3:
            for state in frontier:
                accepted = tuple(zero == 0 or one == 1 for zero, one in state)
                if all(accepted[:-1]) and not accepted[-1]:
                    return length
    raise AssertionError("No cycle for the isolated forbidden triple through length six")


def check_connected_dual_rank():
    # Pair indices are x + 2*y in the local port order.
    caps = ((0, 2, -1, 0), (0, 2, 1, 0))
    projected = tuple(
        tuple(sum(cap[k] * D0[k][p] for k in range(4)) for p in range(4))
        for cap in caps
    )
    assert projected == ((2, 4, 0, 0), (2, 0, 4, 0))

    def port_index(incoming, outgoing, swapped):
        if swapped:
            return outgoing + 2 * incoming
        return incoming + 2 * outgoing

    def column(matrix, row, swapped):
        return tuple(matrix[row][port_index(a, b, swapped)]
                     for b, a in product((0, 1), repeat=2))

    def active_columns(state, swaps):
        return tuple(column(matrix, (state >> (2 * j)) & 3, swaps[j])
                     for j, matrix in enumerate((D1, D0, D1)))

    vectors = {}
    for swaps in product((0, 1), repeat=3):
        values = []
        for state in range(64):
            first, second, third = active_columns(state, swaps)
            value = sum(
                first[2 * a] * second[a + 2 * b] * third[b + 2 * c] * (1 + c)
                for a, b, c in product((0, 1), repeat=3)
            )
            values.append(value)
        prior_words = []
        ranks = []
        for degree in range(4):
            prior_words.extend(clifford_word(values, word)
                               for word in combinations(range(12), degree))
            ranks.append(rank_mod(prior_words))
        assert ranks == [1, 13, 63, 64], (swaps, ranks)
        vectors[swaps] = values

    def cycle_trace(factors):
        result = (1, 0, 0, 1)
        for factor in factors:
            result = tuple(
                sum(result[a + 2 * k] * factor[k + 2 * b] for k in (0, 1))
                for b, a in product((0, 1), repeat=2)
            )
        return result[0] + result[3]

    patterns = (
        ((0, (0, 0, 0)),),
        ((0, (0, 0, 1)), (1, (1, 0, 1))),
    )
    compared = 0
    for pattern in patterns:
        for states in product(range(64), repeat=len(pattern)):
            factors, expected = [], 1
            for (sep_swap, swaps), state in zip(pattern, states):
                factors.append(tuple(projected[sep_swap][port_index(a, b, sep_swap)]
                                     for b, a in product((0, 1), repeat=2)))
                factors.extend(active_columns(state, swaps))
                expected *= 2 * vectors[swaps][state]
            assert cycle_trace(factors) == expected, (pattern, states)
            compared += 1

    for blocks in range(1, 6):
        size = 4 * blocks
        edges = [(j, (j + 1) % size) for j in range(size)]
        alternating = 2 * ((1 << size) - 1) // 3
        assert count_subsets(weights(edges), alternating) == (2 if blocks % 3 == 0 else 0)
    return len(vectors), compared


def check_run_frontiers():
    rng = Random(757)

    def check(cycle, wanted):
        size = len(cycle)
        target_bits = [bit(wanted, i) for i in range(size)]
        edges = [(v, cycle[(i + 1) % size]) for i, v in enumerate(cycle)]
        expected = count_subsets(weights(edges), wanted)
        runs = 1 + sum(a != b for a, b in zip(target_bits, target_bits[1:]))
        order = list(range(runs))
        rng.shuffle(order)
        assert count_by_runs(target_bits, cycle) == expected, (target_bits, cycle)
        assert count_by_runs(target_bits, cycle, order) == expected, (target_bits, cycle, order)

    exhaustive = 0
    for size in range(3, 6):
        for tail in permutations(range(1, size)):
            cycle = (0, *tail)
            if cycle[1] > cycle[-1]:
                continue  # A cycle and its reversal have the same weights.
            for wanted in range(1 << size):
                check(cycle, wanted)
                exhaustive += 1

    sampled = 0
    for size in range(3, 13):
        for _ in range(24):
            cycle = list(range(size))
            rng.shuffle(cycle)
            check(cycle, rng.randrange(1 << size))
            sampled += 1
    return exhaustive, sampled


def check_passive_layout():
    pin_order = (1, 2, 0, 4, 5, 3, 6)
    for carry, wanted in enumerate((83, 44)):
        table = Counter()
        for x in product(range(2), repeat=8):
            value = sum((x[i] + x[i+1]) << v for i, v in enumerate(pin_order))
            for cin in (0, 1):
                cout, low = divmod(value + cin, 128)
                if low == wanted:
                    table[cin, cout, x[0], x[-1]] += 1
        assert table == {(carry, carry, b, b): 1 for b in (0, 1)}
    for h in (1, 2, 3):
        clauses = [(2*i, 2*i+1, 2*i+2) for i in range(h)]
        bits, order = passive_cycle(clauses)
        m = 2*h + 1
        assert sorted(order) == list(range(20*m + 6*h + 7))
        gadget = {}
        for i, v in enumerate(order):
            end = 6*(m+h)
            gadget[v] = i//6 if i < end else m+h+(i-end)//7
        labels, equations = conflict_quotient(order, gadget)
        first_ports = [order[6*i+1] for i in range(m)]  # P -> first port
        assert all(labels[v] == (v, 0) for v in first_ports)
        assert all((a, b, 1) in equations for a, b in combinations(first_ports, 2))
        for i in range(2*m+1):
            start = min(order[end+7*i:end+7*(i+1)])
            local = [labels[start+j] for j in range(6)]
            assert [local[j][1] for j in (0, 2, 3, 5)] == [0, 1, 1, 0]
            assert len({local[j][0] for j in (0, 2, 3, 5)}) == 1
        if h <= 2:
            edges = list(zip(order, order[1:]+order[:1]))
            assert count_subsets(weights(edges), target(bits)) == count_formula(clauses)


def check_guard_orders():
    def consistent(equations):
        neighbors = defaultdict(list)
        for a, b, rhs in equations:
            neighbors[a].append((b, rhs))
            neighbors[b].append((a, rhs))
        colors = {}
        for root in neighbors:
            if root in colors:
                continue
            colors[root] = 0
            pending = [root]
            while pending:
                a = pending.pop()
                for b, rhs in neighbors[a]:
                    value = colors[a] ^ rhs
                    if b in colors:
                        if colors[b] != value:
                            return False
                    else:
                        colors[b] = value
                        pending.append(b)
        return True

    checked = 0
    for h in (1, 2, 3):
        clauses = [(2*i, 2*i+1, 2*i+2) for i in range(h)]
        m = 2*h + 1
        reverse = tuple(reversed(range(m)))
        bits, original = passive_cycle(clauses)
        end = 6*(m+h)
        owners = {v: i//6 if i < end else m+h+(i-end)//7
                  for i, v in enumerate(original)}
        orders = permutations(range(m)) if h <= 2 else [reverse]
        for names in orders:
            target_bits, cycle = passive_cycle(clauses, guard_order=names)
            assert target_bits == bits and cycle[6*m:] == original[6*m:]
            labels, equations = conflict_quotient(cycle, owners)
            assert not consistent(equations)
            for j in range(1, m):
                _, private, first, _, last, _ = original[6*j:6*j+6]
                wires = sorted((private, first-1, last))
                assert all(labels[v] == (v, 0) for v in wires)
                assert all((a, b, 1) in equations for a, b in combinations(wires, 2))
            if names == reverse and h <= 2:
                edges = list(zip(cycle, cycle[1:]+cycle[:1]))
                assert count_subsets(weights(edges), target(bits)) == count_formula(clauses)
            checked += 1
    return checked


def check_reordered_closing_pins():
    clauses = [(0, 1, 2)]
    bits, order = passive_cycle(clauses, guard_order=(2, 1, 0))
    core = order[:24]
    pins = [order[i:i+7] for i in range(24, len(order), 7)]
    owners = {v: i//6 for i, v in enumerate(core)}
    owners.update({v: 4+j for j, pin in enumerate(pins) for v in pin})
    reversed_tail = [v for pin in reversed(pins) for v in pin]
    layouts = [core + reversed_tail,
               core[:12] + pins[6] + core[12:] + reversed_tail[7:]]
    for i, cycle in enumerate(layouts):
        labels, equations = conflict_quotient(cycle, owners)
        triangle = (20, 68, 70)
        assert all(labels[v] == (v, 0) for v in triangle)
        assert all((a, b, 1) in equations for a, b in combinations(triangle, 2))
        def conflicts(a, b):
            x, y = sorted((cycle.index(a), cycle.index(a+1)))
            u, v = sorted((cycle.index(b), cycle.index(b+1)))
            return x < u < y < v or u < x < v < y
        assert conflicts(70, 64) == (i == 0)
        assert conflicts(70, 57) == (i == 0)
        edges = list(zip(cycle, cycle[1:]+cycle[:1]))
        assert count_subsets(weights(edges), target(bits)) == 3


def check_traversal_fillers():
    bits, original = passive_cycle([(0, 1, 2)], guard_order=(2, 1, 0))
    core = original[:24]
    pins = [original[i:i+7] for i in range(24, len(original), 7)]
    fillers = iter(range(65, 73))
    core = [next(fillers) if v >= 65 else v for v in core]
    positions = {v: i for i, v in enumerate(core)}
    core_wires = [v for v in core if v+1 in positions]
    for a, b in combinations(core_wires, 2):
        if (a >= 65) == (b >= 65):
            x, y = sorted((positions[a], positions[a+1]))
            u, v = sorted((positions[b], positions[b+1]))
            assert not (x < u < y < v or u < x < v < y)
    tail = [v for pin in reversed(pins) for v in pin]
    owners = {v: i//6 for i, v in enumerate(core)}
    owners.update({v: 4+i for i, pin in enumerate(pins) for v in pin})
    for cycle in (core + tail, core[:12] + pins[6] + core[12:] + tail[7:]):
        labels, equations = conflict_quotient(cycle, owners)
        triangle = (11, 20, 22)
        assert all(labels[v] == (v, 0) for v in triangle)
        assert all((a, b, 1) in equations for a, b in combinations(triangle, 2))
        edges = list(zip(cycle, cycle[1:]+cycle[:1]))
        assert count_subsets(weights(edges), target(bits)) == 3


def check_monotone_normalization():
    # A proper node with four children, including a simple middle child.
    parts = ((0,), (1, 2, 3, 4), (5,), (6,))
    def groupable(word):
        if len(word) == 1:
            return True
        for i in range(1, len(word)):
            a, b = word[:i], word[i:]
            if (max(a) < min(b) or max(b) < min(a)) and groupable(a) and groupable(b):
                return True
        return False

    words = list(permutations(range(4)))
    binary = [word for word in words if groupable(word)]
    assert len(binary) == 22
    for path in ((0, 2, 4, 1, 3, 5, 6), (6, 5, 2, 4, 1, 3, 0)):
        edges = list(zip(path, path[1:])) + [(i, i+1) for i in range(6)]
        for context in product(range(2), repeat=4):
            terminals = tuple(zip((0, 6, path[0], path[-1]), context))
            cut = [sum(((m >> u) ^ (m >> v)) & 1 for u, v in edges)
                   + sum(((m >> u) & 1) != x for u, x in terminals) for m in range(128)]
            for middle in permutations(parts[1]):
                scans = (parts[0], middle, parts[2], parts[3])
                def peak(word):
                    m, cost = 0, cut[0]
                    for child in word:
                        for v in scans[child]:
                            m |= 1 << v
                            cost = max(cost, cut[m])
                    return cost
                assert min(map(peak, words)) == min(map(peak, binary))


def check_interrupted_children():
    cycle = (0, 5, 3, 4, 1, 2, 11, 6, 8, 7, 10, 9)
    n = len(cycle)
    full = (1 << n)-1
    selections = list(zip(cycle, cycle[1:] + cycle[:1]))
    wires = selections + [(i, i+1) for i in range(n-1)]
    cut = [sum(((m >> u) ^ (m >> v)) & 1 for u, v in wires) for m in range(full+1)]

    def optimum(blocks):
        best = [len(wires)+1]*(full+1)
        best[0] = 0
        for m in range(full):
            allowed = full ^ m
            for block in blocks:
                if block & m and block & ~m:
                    allowed &= block
            while allowed:
                bit = allowed & -allowed
                allowed -= bit
                nxt = m | bit
                best[nxt] = min(best[nxt], max(best[m], cut[nxt]))
        return best[full]

    # Enumerate the five-column visits on each side of one exterior step.
    for child, step, prior, unique, signature, pareto in (
        (range(1, 6), 0, 0, {3, 4, 5}, {1, 2}, {(4, 7), (6, 5)}),
        (range(6, 11), 11, 63, {9, 10}, {6}, {(5, 6), (7, 4)}),
    ):
        ports = {v for edge in wires if len(set(edge).intersection(child)) == 1
                 for v in edge if v in child}
        pairs = set()
        feasible = set()
        for order in permutations(child):
            masks = [prior]
            for v in order:
                masks.append(masks[-1] | (1 << v))
            for j, mask in enumerate(masks):
                start = max(cut[m] for m in masks[:j+1])
                finish = max(cut[m | (1 << step)] for m in masks[j:])
                paused = frozenset(order[:j])
                if max(start, finish) <= 5:
                    feasible.add(paused)
                if paused & ports == signature:
                    pairs.add((start, finish))
        assert feasible == {frozenset(unique)}
        assert {p for p in pairs if not any(q != p and q[0] <= p[0] and q[1] <= p[1]
                                            for q in pairs)} == pareto

    left, right = 62, 1984
    assert [optimum(b) for b in ((), (left,), (right,))] == [5, 6, 6]
    for i in range(n):
        order = cycle[i:] + cycle[:i]
        for traversal in (order, order[::-1]):
            common = []
            for start in range(n):
                for end in range(start+1, n+1):
                    part = traversal[start:end]
                    if max(part)-min(part)+1 == len(part):
                        common.append(sum(1 << v for v in part))
            strong = [a for a in common if a != full and a & (a-1) and
                      not any(a & b and a & ~b and b & ~a for b in common)]
            assert left in strong or right in strong
            assert optimum(strong) == (7 if i in (1, 7) else 6)
            assert mixed_scan(traversal, simple_nodes=True)[0] == 6

    pos = {v: i for i, v in enumerate(cycle)}
    conflicts = set()
    for i, j in combinations(range(n-1), 2):
        a, b = sorted((pos[i], pos[i+1]))
        c, d = sorted((pos[j], pos[j+1]))
        if a < c < b < d or c < a < d < b:
            conflicts.add((i, j))
    assert conflicts == {(0, 2), (0, 5), (2, 4), (5, 10), (6, 8), (8, 10)}
    w = weights(selections)
    assert max(w) < 2113
    assert [m for m in range(full+1) if sum(v for j, v in enumerate(w) if m >> j & 1)
            == 2113] == [2822, 2842, 3078, 3098]


def check_nested_scans():
    prime = (1, 3, 0, 5, 2, 6, 4)
    wires = list(zip(prime, prime[1:] + prime[:1])) + [(i, i+1) for i in range(6)]
    def peak(order):
        prefix = set()
        width = 0
        for v in order:
            prefix.add(v)
            width = max(width, sum((a in prefix) != (b in prefix) for a, b in wires))
        return width
    assert mixed_scan(prime)[0] == 6
    width, order = mixed_scan(prime, simple_nodes=True)
    assert peak(order) == width == min(map(peak, permutations(prime))) == 5
    cycle = (7, 6, 2, 4, 3, 1, 5, 0, 8)
    edges = list(zip(cycle, cycle[1:] + cycle[:1]))
    assert count_subsets(weights(edges), 493) == 2
    assert mixed_scan(cycle, one_split=True)[0] == 6
    width, order = mixed_scan(cycle)
    assert sorted(order) == list(range(9))
    wires = edges + [(i, i+1) for i in range(8)]
    cuts = [set(order[:i]) for i in range(10)]
    assert width == max(sum((u in cut) != (v in cut) for u, v in wires)
                        for cut in cuts) == 4
    for m in (2, 3):
        length = 2*m
        a = [v for i in range(m) for v in (i, length-1-i)]
        b = list(range(0, length, 2)) + list(range(length-1, 0, -2))
        assert mixed_scan(a + [length+v for v in b])[0] == 4


def main():
    check_interrupted_children()
    check_monotone_normalization()
    check_nested_scans()
    check_traversal_fillers()
    check_reordered_closing_pins()
    print(f"Whole-guard permutations: {check_guard_orders()} signed quotients checked")
    check_passive_layout()
    print("Seven-column passive compiler: numerical counts and signed conflict certificates checked")
    formula_count, positive, largest = check_alternating_reduction()
    print(f"Alternating target: {formula_count} formulas; {positive} positive; up to {largest} columns")
    evaluations, local_cases = check_affine_tseitin()
    print(f"Affine Tseitin transfer: {evaluations} basis evaluations; {local_cases} polynomial checks")
    print(f"Weighted carry windows: {check_carry_windows()} prefix checks")
    widths = check_xor_width_moments()
    assert widths == [4, 4, 4, 4, 4, 5]
    print(f"XOR widths with checked moments: {widths}")
    carving_cases = check_small_graph_carving()
    assert carving_cases == 771
    print(f"Carving trees and XOR width: {carving_cases} exhaustive graphs and {len(widths)} cubic examples")
    print(f"Balanced XOR squares: {check_merge_square_degrees()} exact shift optima")
    cases, multiple, schedules = check_cycle_counting()
    print(f"Carry counting: {cases} instances; {multiple} with multiple cycles; {schedules} schedules")
    print(f"Open chain: {check_open_matchgates()} matchgate identities")
    print(f"Dual triangle: cumulative ranks modulo 1009 = {check_triangle_rank()}")
    port_orders, projected_coefficients = check_connected_dual_rank()
    print(f"Connected dual: {port_orders} port orders; {projected_coefficients} projected coefficients")
    local_cases = check_local_constraints()
    smallest = smallest_forbidden_triple_cycle()
    assert smallest == 6, smallest
    print(f"Local constraints: {local_cases} gadget assignments; shortest cycle {smallest} columns")
    exhaustive, sampled = check_run_frontiers()
    print(f"Run frontiers: {exhaustive} exhaustive and {sampled} sampled instances in two orders")


if __name__ == "__main__":
    main()
