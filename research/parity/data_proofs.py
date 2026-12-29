"""Write data-only Boolean circuits and resolution proofs for Note 32.

Run with Python 3.10+ and a destination directory. The source closing
steps here are exhaustive on at most six reconstructed bits. All
address elimination and reconstruction steps precede this closing proof.
"""

from collections import defaultdict
from itertools import combinations, product
import json
from pathlib import Path
import sys

from probe_proofs import Lift


def clause(*xs):
    return frozenset(xs)


def forbidden(args, bits):
    return clause(*(-x if b else x for x, b in zip(args, bits)))


def ordered(row):
    return sorted(row, key=abs)


class Writer:
    def __init__(self, lift):
        self.f = lift
        self.last = lift.bits
        self.ops = []
        self.rows = [clause(*xs) for xs in lift.clauses]
        self.ids = {r: i for i, r in enumerate(self.rows)}
        self.defs = {}
        self.zero = self.gate([], lambda: 0)
        self.old = [self.zero] + [ps[0][0] for ps, _ in lift.by_clause.values()]
        self.new = [self.zero]
        self.pending = {}
        self.goals = {}

    def record(self, row):
        assert not any(-x in row for x in row)
        self.ids[row] = len(self.rows)
        self.rows.append(row)
        return row

    def gate(self, args, fn):
        assert len(set(args)) == len(args)
        self.last += 1
        z = self.last
        rows, values = [], []
        for bits in product(range(2), repeat=len(args)):
            val = int(fn(*bits))
            assert val in (0, 1)
            values.append(val)
            rows.append(self.record(forbidden(args, bits) | {z if val else -z}))
        self.ops.append(["gate", args, values])
        self.defs[z] = rows
        return z

    def local(self, goal, premises):
        """Bounded DPLL. Internal nodes record actual resolution steps."""
        if goal in self.ids:
            return goal
        premises = list(premises)

        def prove(false):
            choice = None
            for row in premises:
                if any(-x in false for x in row):
                    continue
                rest = row - false
                if not rest:
                    return row
                if choice is None or len(rest) < len(choice):
                    choice = rest
            assert choice, ("invalid consequence", goal, false)
            pivot = min(map(abs, choice))
            a = prove(false | {pivot})
            if pivot not in a:
                return a
            b = prove(false | {-pivot})
            if -pivot not in b:
                return b
            out = (a | b) - {pivot, -pivot}
            if out not in self.ids:
                self.ops.append(["res", self.ids[a], self.ids[b], pivot])
                self.record(out)
            return out

        result = prove(goal)
        if result != goal:
            assert result < goal
            self.ops.append(["weak", self.ids[result], ordered(goal)])
            self.record(goal)
        return goal

    def implies(self, flag, left, right, offset, premises):
        rows = []
        for p, q in product(range(2), repeat=2):
            if p ^ q == offset:
                continue
            row = forbidden([flag, left, right], [1, p, q])
            if not any(-x in row for x in row):
                rows.append(self.local(row, premises))
        return rows

    def edge(self, e, key, addr, premises):
        i, j, r = key
        self.goals[e] = self.implies(e, addr[i], addr[j], r, premises)

    def merge(self, e, key, changes):
        if key in self.pending:
            d = self.pending[key]
            h = self.gate([d, e], lambda a, b: a | b)
            self.edge(h, key, self.old, self.defs[h]+self.goals[d]+self.goals[e])
            changes.append((key, d, e, h))
            e = h
        self.pending[key] = e

    def undo(self, changes):
        for key, d, e, h in reversed(changes):
            for x in (d, e):
                self.edge(x, key, self.new, self.defs[h]+self.goals[h])

    def inputs(self):
        f = self.f
        index = {x: j for j, x in enumerate(self.old)}
        self.start = []
        self.invalid = {}
        for key, (positions, checks) in f.by_clause.items():
            i = index[positions[0][0]]
            for t in (0, 1):
                def invalid(*bits):
                    return all(b == (x < 0) for x, b in zip(f.src[key], bits))

                e = self.gate([pos[t+1] for pos in positions], invalid)
                edge = (0, i, 1-t)
                self.edge(e, edge, self.old, self.defs[self.zero]+self.defs[e]+
                          [self.rows[l] for l in checks])
                self.invalid[key, t] = e
                self.merge(e, edge, self.start)
        self.links = defaultdict(list)
        for (u, v), checks in f.links.items():
            for p, q, r in product(range(2), repeat=3):
                if not (p or q or r):
                    continue
                i, j = index[u[0]]*p, index[v[0]]*q
                edge = (min(i, j), max(i, j), r)
                e = self.gate([*u[1:], *v[1:]], lambda a, b, c, d:
                              (a ^ b, c ^ d, a ^ c) == (p, q, r))
                self.edge(e, edge, self.old, self.defs[self.zero]+self.defs[e]+
                          [self.rows[l] for l in checks])
                self.links[u, v].append(e)
                if i != j:
                    self.merge(e, edge, self.start)

    def eliminate(self):
        stages = []
        for k in reversed(range(1, len(self.old))):
            incoming = [(self.pending.pop(key), key[0], key[2])
                        for key in sorted(self.pending) if key[1] == k]
            changes, pairs = [], {}
            for (e, i, r), (d, j, s) in combinations(incoming, 2):
                h = self.gate([e, d], lambda a, b: a & b)
                key = (i, j, r ^ s)
                self.edge(h, key, self.old, self.defs[h]+self.goals[e]+self.goals[d])
                pairs[e, d] = h
                if i != j:
                    self.merge(h, key, changes)
            stages.append((incoming, changes, pairs))
        assert not self.pending
        for incoming, changes, pairs in reversed(stages):
            self.undo(changes)
            current = self.zero
            for t, (d, j, s) in enumerate(incoming):
                # If both arguments are vertex 0, avoid duplicate gate inputs.
                args = list(dict.fromkeys([d, self.new[j], current]))

                def update(*bits):
                    w = dict(zip(args, bits))
                    return w[self.new[j]] ^ s if w[d] else w[current]

                current = self.gate(args, update)
                for e, i, r in incoming[:t+1]:
                    premises = self.defs[current]
                    if e != d:
                        h = pairs[e, d]
                        premises = premises+self.goals[e]+self.defs[h]+self.goals[h]
                    self.goals[e] = self.implies(e, self.new[i], current, r, premises)
            self.new.append(current)
        self.undo(self.start)

    def recover(self):
        f = self.f
        b = dict(zip(self.old, self.new))
        values, sources = {}, []
        for key, (positions, _) in f.by_clause.items():
            premises = list(self.defs[self.zero])
            for t in (0, 1):
                e = self.invalid[key, t]
                premises += self.defs[e]+self.goals[e]
            for a, l, r in positions:
                z = self.gate([b[a], l, r], lambda t, x, y: y if t else x)
                values[a, l, r] = z
                premises += self.defs[z]
            xs = [values[p] if x > 0 else -values[p] for p, x in zip(positions, f.src[key])]
            sources.append(self.local(clause(*xs), premises))
        equal = {}
        for chain in f.occ.values():
            root = values[chain[0]]
            for u, v in zip(chain, chain[1:]):
                x, y = values[u], values[v]
                premises = self.defs[x]+self.defs[y]+self.defs[self.zero]
                for e in self.links[u, v]:
                    premises += self.defs[e]+self.goals[e]
                same = [self.local(clause(x, -y), premises), self.local(clause(-x, y), premises)]
                if x != root:
                    same += equal[x]
                equal[y] = [self.local(clause(root, -y), same), self.local(clause(-root, y), same)]
        reps = [values[f.occ[i+1][0]] for i in range(len(f.occ))]
        final = []
        for row, literals in zip(sources, f.src.values()):
            goal = clause(*(reps[abs(x)-1]*(1 if x > 0 else -1) for x in literals))
            final.append(self.local(goal, [row]+[r for v in row for r in equal.get(abs(v), [])]))
        self.ops.append(["source", reps])
        self.local(clause(), final)

    def proof(self):
        self.inputs()
        self.eliminate()
        self.recover()
        return [self.f.n, self.f.arcs, self.ops]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    folder = Path(sys.argv[1])
    folder.mkdir(parents=True, exist_ok=True)
    for n, arcs in [(2, [(0, 1)]), (3, [(0, 2), (1, 2)])]:
        writer = Writer(Lift(n, arcs))
        doc = writer.proof()
        print(n, "gates, operations, rows", len(writer.defs), len(writer.ops), len(writer.rows))
        (folder / f"data{n}.json").write_text(json.dumps(doc) + "\n")
