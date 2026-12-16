"""Exact residual solver parameterized by selected triples and extra incidences."""
from itertools import product

from mod3_pin_matroid_degree_two import matrix, solve_matrix


def decompose(right_count, neighbors):
    supports = [tuple(sorted(set(ns))) for ns in neighbors]
    base = matrix(right_count, [ns[:2] for ns in supports])
    extras = [(r,l) for l, ns in enumerate(supports) for r in ns[2:]]
    return supports, base, extras


def solve(right_count, neighbors, triples, q_cap=3, extra_cap=8):
    """Returns (status, witness, Boolean trials). Exact UNSAT after all trials."""
    d = len(neighbors)-right_count
    if d < 0 or d % 3 or d//3 > len(triples):
        return "UNSAT", None, 0
    supports, base, extras = decompose(right_count, neighbors)
    if d//3 > q_cap or len(extras) > extra_cap:
        return "UNKNOWN", None, 0
    trials = 0
    for bitstring in product((0,1), repeat=len(extras)):
        for (r,l), bit in zip(extras, bitstring, strict=True):
            base[r][l] = bit
        status,w = solve_matrix(right_count, supports, triples, base)
        trials += 1
        if status == "SAT":
            return "SAT", w, trials
    return "UNSAT", None, trials
