"""Optional Boolean search on Note 18's quotient; the proof format is unchanged."""
from mod3 import Unknown, propagator, verify


def refute_one_bit(rows):
    """Return a checked certificate, or None (not a satisfiability claim)."""
    try:
        conflicts, names = propagator(rows)
        for v in sorted(names):
            # For 0*v=1, both Boolean assignments falsify the equation.
            if conflicts([v], 3):
                proof = [[1, [v], [0], 1]]
                return proof if verify(rows, proof) else None
    except Unknown:
        pass
    return None


def extract_one_bit(n, weights):
    """Find a certificate using only the number of columns and the weights."""
    from mod3_weights import decode

    try:
        return refute_one_bit(decode(n, weights))
    except Unknown:
        return None
