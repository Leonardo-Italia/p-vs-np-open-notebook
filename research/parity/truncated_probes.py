"""Note 38. Transcript replay, small obstructions and truncated identities."""

from itertools import combinations, product

from masked_routes import DEFECTS, FLOWS, TRIPLES, add, charge, placements, route


def check_components():
    # Complete graph on four vertices, directed in increasing order.
    edges = tuple(combinations(range(4), 2))
    valid = []
    for assignment in product(range(3), repeat=len(edges)):
        demand = [1, 0, 0, 0]
        for (u, v), x in zip(edges, assignment):
            demand[u] -= x
            demand[v] += x
        if sorted(t % 3 for t in demand) == [0, 0, 0, 1]:
            valid.append(assignment)
    assert len(valid) == 4*3**3
    impossible = 0
    for partial in product((-1, 0, 1, 2), repeat=len(edges)):
        extends = any(all(x == -1 or x == y for x, y in zip(partial, row))
                      for row in valid)
        sums = []
        unseen = set(range(4))
        while unseen:
            group = {unseen.pop()}
            for _ in range(4):
                for (u, v), x in zip(edges, partial):
                    if x == -1 and group.intersection((u, v)):
                        group.update((u, v))
            unseen.difference_update(group)
            balance = int(0 in group)
            for (u, v), x in zip(edges, partial):
                if (u in group) != (v in group):
                    assert x != -1
                    balance -= x*(int(u in group)-int(v in group))
            sums.append((len(group), balance % 3))
        assert extends == (sorted(t for _, t in sums) == [0]*(len(sums)-1)+[1])
        if not extends:
            k = sum(x >= 0 for x in partial)
            assert any(t and size <= min(2, k/2) for size, t in sums)
            impossible += 1
    print(f"K4: {4**len(edges)} transcripts, {impossible} with small obstructions")


def queries(Y, word):
    # Edge 0, then either a free word (index 3) or edge 1, then possibly edge 2.
    if Y[0] != 0:
        return (0, 3), word & 1
    if Y[1] != 1:
        return (0, 1), 0
    return (0, 1, 2), int(Y[2] == 0)


def crossing(Y, word, dependencies):
    seen = set()
    for i in queries(Y, word)[0]:
        seen.update(dependencies[i])
        if len(seen) >= 3:
            return tuple(sorted(seen))
    return ()


def check_replay():
    # For every projection compare existential extendibility of a first
    # crossing with directly sampling all defect inputs. The toy words
    # and small edge assignments are independent and uniform.
    samples = [(v, y, w) for v, rows in DEFECTS.items() for y in rows for w in range(4)]
    cases = good = changed = 0
    for pi, cols in placements(kinds=2):
        deps = [{j for j, col in enumerate(cols) if col[i]} for i in range(3)]+[{3}]
        routed = {y: route(cols, y) for y in TRIPLES}
        for offset in FLOWS[charge(pi[0])]:
            cases += 1
            rows = {y: add(offset, img) for y, img in routed.items()}
            paths = {y+(w,): crossing(rows[y], w, deps)
                     for y in TRIPLES for w in range(4)}
            sampled = [y+(w,) for _, y, w in samples]
            extendible = False
            for point, items in paths.items():
                if not items:
                    continue
                matches = [z for z in sampled if all(z[i] == point[i] for i in items)]
                if matches:
                    extendible = True
                    assert all(paths[z] == items for z in matches)
                    assert len(matches)*4**len(items) >= len(DEFECTS[0])*4
            assert extendible == any(paths[z] for z in sampled)
            if not extendible:
                good += 1
                changed += any(paths.values())
    assert 0 < changed < good < cases
    print(f"{cases} projections, {good} with no extendible crossing, "
          f"{changed} still truncating some branches")


def check_identity():
    # Identity routes, offset zero. Two distinct names have values f and
    # 1+f. Truncate both to zero on crossing. The resulting identity need
    # not vanish on the cube, but every error minterm violates a clause.
    def decode(bits):
        return bits.index(1) if sum(bits) == 1 else 0

    deps = [{0}, {1}, {2}, {3}]
    errors = invalid = 0
    for bits in product(range(2), repeat=9):
        triples = [bits[3*i:3*i+3] for i in range(3)]
        y = tuple(map(decode, triples))
        for word in range(4):
            _, f = queries(y, word)
            a, b = (0, 0) if crossing(y, word, deps) else (f, 1-f)
            error = a ^ b ^ 1
            assert error == (y[:2] == (0, 1))
            if error:
                errors += 1
                if any(sum(t) != 1 for t in triples):
                    invalid += 1
                    continue
                residual = ((1-y[0]+y[2]) % 3, (y[0]-y[1]) % 3, (y[1]-y[2]) % 3)
                assert any(residual)
                assert all(y not in rows for rows in DEFECTS.values())
    assert 0 < invalid < errors
    print(f"2,048 Boolean rows, {errors} errors covered by clauses, "
          f"{invalid} with invalid triples")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_components()
    check_replay()
    check_identity()
