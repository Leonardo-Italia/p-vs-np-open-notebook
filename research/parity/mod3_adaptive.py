"""Optional depth-two, adaptive Boolean refutations on Note 18's quotient."""
from collections import Counter
from mod3 import Unknown, propagator, signed

# A tree is None for a conflict leaf or [v, if_zero, if_one] for a split.
# The separate fixed-scope affine certificate format is unchanged.
MAX_DEPTH = 2


def verify_tree(rows, tree):
    """Check all leaves under their own path; no source decoding is needed."""
    try:
        conflicts, names = propagator(rows)

        def visit(node, path, assignment):
            if node is None:
                return conflicts(path, 1 << assignment)
            if (len(path) >= MAX_DEPTH or type(node) is not list or len(node) != 3):
                return False
            v, left, right = node
            if type(v) is not int or v not in names or v in path:
                return False
            child = (*path, v)
            return visit(left, child, assignment) and visit(
                right, child, assignment | (1 << len(path))
            )

        return visit(tree, (), 0)
    except (Unknown, TypeError, ValueError, IndexError, KeyError):
        return False


def search_tree(rows):
    """Return (found, tree), allowing None to represent a valid root leaf."""
    try:
        conflicts, names = propagator(rows)
        try:
            priority = Counter(v for clause in signed(rows) for v, _ in clause)
        except Unknown:
            priority = {}
        order = sorted(names, key=lambda v: (-priority.get(v, 0), v))
        if conflicts((), 1):
            return True, None
        for g in order:
            closed = conflicts((g,), 3)
            if closed:
                return True, [g, None, None]
            sides = []
            for b in (0, 1):
                if conflicts((g,), 1 << b):
                    sides.append(None)
                    continue
                mask = (1 << b) | (1 << (b + 2))
                v = next((v for v in order if v != g and conflicts((g, v), mask)), None)
                if v is None:
                    break
                sides.append([v, None, None])
            if len(sides) == 2:
                return True, [g, *sides]
    except Unknown:
        pass
    return False, None


def extract_tree(n, weights):
    """Search from sparse bit positions or integer weights; no labels provided."""
    from mod3_weights import decode

    try:
        return search_tree(decode(n, weights))
    except Unknown:
        return False, None


def replay_tree(n, weights, tree):
    from mod3_weights import decode

    try:
        return verify_tree(decode(n, weights), tree)
    except Unknown:
        return False
