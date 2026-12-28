"""Small independent RUP audit of the gate part of Note 27.
Standalone. Use --export DIR to write DIMACS and DRAT in a new directory.
"""

import argparse
import itertools as it
from pathlib import Path
from collections import Counter, defaultdict
from dataclasses import dataclass

if not __debug__:
    raise RuntimeError("Enable assertions")


def conflict(clauses, conclusion):
    # Unit propagation on a hand-selected local list plus negated target.
    assignment = set(-x for x in conclusion)
    if any(-x in assignment for x in assignment):
        return True
    again = True
    while again:
        again = False
        for clause in clauses:
            unassigned = 0
            for lit in clause:
                if lit in assignment:
                    break
                if -lit not in assignment:
                    if unassigned:
                        break
                    unassigned = lit
            else:
                if not unassigned:
                    return True
                assignment.add(unassigned)
                again = True
    return False


class Proof:
    def __init__(self):
        self.depth = {}
        self.defs = {}
        self.count = Counter()
        self.known = set()
        self.axioms = []
        self.steps = []
        self.peak = 0

    def bit(self, depth=0):
        name = len(self.depth) + 1
        self.depth[name] = depth
        return name

    def ax(self, *clause):
        c = frozenset(clause)
        self.count["axioms"] += 1
        self.axioms.append(c)
        self.known.add(c)
        return c

    def step(self, clauses, goal):
        g = frozenset(goal)
        assert all(c in self.known for c in clauses)
        assert conflict(clauses, g), (clauses, g)
        self.count["RUP"] += 1
        self.peak = max(self.peak, len(g))
        self.steps.append(g)
        self.known.add(g)
        return g

    def export(self, prefix):
        def write(f, clauses):
            for clause in clauses:
                assert all(-k not in clause for k in clause)
                print(*sorted(clause), 0, file=f)

        with prefix.with_suffix(".cnf").open("x") as f:
            print("p cnf", len(self.depth), len(self.axioms), file=f)
            write(f, self.axioms)
        with prefix.with_suffix(".drat").open("x") as f:
            write(f, self.steps)

    def gate(self, kind, inputs):
        args = tuple(dict.fromkeys(inputs))
        sgn = 1 if kind == "and" else -1
        g = self.bit(1 + max((self.depth[abs(lit)] for lit in args), default=0))
        axioms = [self.ax(-sgn * g, sgn * x) for x in args]
        axioms.append(self.ax(sgn * g, *(-sgn * x for x in args)))
        self.defs[g] = (kind, args, axioms)
        return g

    def flatten(self, kind, calls):
        assert all(self.defs[k][0] == kind for k in calls)
        g = self.gate(kind, (x for k in calls for x in self.defs[k][1]))
        assert self.depth[g] <= max(self.depth[k] for k in calls)
        basis = [c for k in [g, *calls] for c in self.defs[k][2]]
        sign = 1 if kind == "and" else -1
        short = [self.step(basis, (-sign * g, sign * k)) for k in calls]
        long = self.step(basis, (sign * g, *(-sign * k for k in calls)))
        self.count["flatten_" + kind] += 1
        return g, short + [long]

    def split(self, clauses, blocks, goal):
        # Use the at-least-one clauses in "clauses" to discharge every split.
        def loop(i, c):
            if i == len(blocks):
                return self.step(clauses, c)
            children = [loop(i + 1, (*c, -x)) for x in blocks[i]]
            return self.step(clauses + children, c)

        return loop(0, tuple(goal))


def onehot(bits):
    return [tuple(bits)] + [(-x, -y) for x, y in it.combinations(bits, 2)]


@dataclass
class Node:
    vertices: frozenset
    out: tuple
    table: list
    hot: list


def proof_prime(P, p, q, arcs, r, guard):
    residues = range(p)
    M = len(q)
    edge = [tuple(P.bit() for _ in residues) for e in arcs]
    eh = [[P.ax(guard, *c) for c in onehot(row)] for row in edge]
    inc = [[i for i, (u, v) in enumerate(arcs) if u == a or v == a] for a in range(M)]

    def tuples(rows):
        return it.product(residues, repeat=len(rows))

    def pattern(rows, t):
        return tuple(-row[z] for row, z in zip(rows, t))

    def total(v, digits, end):
        return (
            sum(
                a * (1 if arcs[i][0] == v else -1)
                for i, a in zip(inc[v], digits)
                if i < end
            )
            % p
        )

    bad = []
    for v in range(M):
        rows = [edge[i] for i in inc[v]]
        bad.append(
            [
                P.ax(guard, *pattern(rows, t))
                for t in tuples(rows)
                if total(v, t, len(arcs)) != q[v]
            ]
        )

    def node(vertices, rows, hot, out, logic, evaluate):
        # Force every output bit under each complete choice of child residues.
        entries = [
            P.step(
                logic + hot, (guard, *pattern(rows, t), g if a == evaluate(t) else -g)
            )
            for t in tuples(rows)
            for a, g in enumerate(out)
        ]
        newhot = [P.split(entries + hot, rows, (guard, *c)) for c in onehot(out)]
        return Node(frozenset(vertices), tuple(out), entries, newhot)

    def leaf(v, end):
        rows = [edge[i] for i in inc[v]]
        # Decode a total function even on malformed edge indicators. Bit 0
        # may be ignored: return 0 when no higher residue is indicated.
        terms = defaultdict(list)
        for t in it.product((0, 1), repeat=(p - 1) * len(rows)):
            digits = [
                next((a for a in range(1, p) if t[k * (p - 1) + a - 1]), 0)
                for k in range(len(rows))
            ]
            args = [x for row in rows for x in row[1:]]
            terms[total(v, digits, end)].append(
                P.gate("and", [x if b else -x for x, b in zip(args, t)])
            )
        out = [P.gate("or", terms[a]) for a in residues]
        logic = [
            c for a, g in enumerate(out) for k in [g, *terms[a]] for c in P.defs[k][2]
        ]
        hot = [c for i in inc[v] for c in eh[i]]
        return node([v], rows, hot, out, logic, lambda t: total(v, t, end))

    def merge(children):
        rows = [child.out for child in children]
        hot = [c for child in children for c in child.hot]
        inner = P.defs[rows[0][0]][0]
        outer = "and" if inner == "or" else "or"
        out = []
        logic = []
        for a in residues:
            terms = []
            for t in tuples(rows):
                if (sum(t) % p == a) != (inner == "and"):
                    continue
                calls = [
                    x
                    for row, z in zip(rows, t)
                    for i, x in enumerate(row)
                    if (i == z) == (inner == "and")
                ]
                g, equiv = P.flatten(inner, calls)
                terms.append(g)
                logic += equiv
            result = P.gate(outer, terms)
            logic += P.defs[result][2]
            out.append(result)
        return node(
            set().union(*(c.vertices for c in children)),
            rows,
            hot,
            out,
            logic,
            lambda t: sum(t) % p,
        )

    def tree(end):
        layers = [[leaf(v, end) for v in range(M)]]
        while len(layers[-1]) > 1:
            prev = layers[-1]
            layers.append([merge(prev[i : i + r]) for i in range(0, len(prev), r)])
        return layers

    def force(layers, end):
        expected = 0 if end == 0 else 1
        layer = layers[0]
        forced = []
        for v, obj in enumerate(layer):
            rows = [edge[i] for i in inc[v]]
            local = [c for i in inc[v] for c in eh[i]]
            if end:
                local += bad[v]
            forced.append(
                P.split(obj.table + local, rows, (guard, obj.out[q[v] if end else 0]))
            )
        for layer in layers[1:]:
            next_outputs = []
            for j, obj in enumerate(layer):
                residue = sum(q[v] for v in obj.vertices) % p if end else 0
                next_outputs.append(
                    P.step(
                        obj.table + forced[j * r : j * r + r], (guard, obj.out[residue])
                    )
                )
            forced = next_outputs
        assert forced == [frozenset((guard, layers[-1][0].out[expected]))]
        return forced[0]

    old = tree(0)
    zero = force(old, 0)
    for i, (u, v) in enumerate(arcs):
        new = tree(i + 1)
        rel = []
        for depth, (before, after) in enumerate(zip(old, new)):
            cur = []
            for j, (A, B) in enumerate(zip(before, after)):
                assert A.vertices == B.vertices
                local = A.table + B.table + A.hot + B.hot
                if depth == 0:
                    vertex = next(iter(A.vertices))
                    rows = [edge[k] for k in inc[vertex]]
                    local += [c for k in inc[vertex] for c in eh[k]]
                else:
                    rows = [child.out for child in old[depth - 1][j * r : j * r + r]]
                    for other in (old, new):
                        local += [
                            c
                            for obj in other[depth - 1][j * r : j * r + r]
                            for c in obj.hot
                        ]
                    local += [c for group in rel[j * r : j * r + r] for c in group]
                d = (u in A.vertices) - (v in A.vertices)
                cur.append(
                    [
                        P.split(local, rows, (guard, -edge[i][a], -A.out[x], -B.out[y]))
                        for a, x, y in it.product(residues, repeat=3)
                        if (x + a * d) % p != y
                    ]
                )
            rel = cur
        before, after = old[-1][0], new[-1][0]
        eq = [
            P.step(eh[i] + rel[0], (guard, -before.out[x], -after.out[y]))
            for x in residues
            for y in residues
            if x != y
        ]
        zero = P.step([zero] + eq + after.hot, (guard, after.out[0]))
        old = new
    root = old[-1][0]
    assert max(P.depth[x] for x in root.out) <= 1 + len(old)
    unit = force(old, len(arcs))
    return P.step([zero, unit] + root.hot, (guard,))


def run(m, arcs, r, export=None):
    P = Proof()
    switch = P.bit()
    q = [0] * (m - 1) + [1]
    units = [proof_prime(P, p, q, arcs, r, h) for p, h in [(2, switch), (3, -switch)]]
    empty = P.step(units, ())
    assert not empty
    if export is not None:
        P.export(export / f"prefix{m}")
    print(m, len(arcs), r, dict(P.count), len(P.depth), max(P.depth.values()), P.peak)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    folder = parser.parse_args().export
    if folder is not None:
        folder.mkdir()
    run(5, [(0, 1), (0, 1), (1, 2), (2, 3), (3, 4), (4, 2)], 2, folder)
    run(7, [(i, (i + 1) % 7) for i in range(7)], 3, folder)
