"""Brute-force cubic and independent full-adder controls for pin decisions."""
from itertools import product
from random import Random
from mod3_pin_decide import decide, decide_weights, verify
from mod3_physical import bipartite, compiled
from mod3_pinned_checks import preplanar
from mod3_restricted_checks import direct
from mod3_restricted_weights import decode_restricted

def test():
    rng = Random(1706)
    count = dict.fromkeys(("SAT", "UNSAT", "UNKNOWN"), 0)
    for n in (3, 6, 9):
        for _ in range(1200):
            p = [rng.sample(range(n), n) for j in range(3)]
            rows = list(zip(*p))
            if any(len(set(r)) != 3 for r in rows):
                continue
            pins = tuple(((v,), rng.choice((1, 2))) for v in range(n)
                         if rng.randrange(3) == 0)
            s, proof = decide(rows, pins)
            count[s] += 1
            if s != "UNKNOWN":
                truth = any(all(sum(bits[v] for v in row) == 1 for row in rows)
                            and all(mask & (1 << bits[v]) for (v,), mask in pins)
                            for bits in product((0, 1), repeat=n))
                assert truth == (s == "SAT") and verify(rows, pins, s, proof)
    assert all(count.values())
    print("Cubic controls:", count)

    rows = [(1, 2, 4), (0, 3, 2), (3, 1, 0), (5, 0, 3), (4, 5, 1), (2, 4, 5)]
    factors = [{i: v for i, v in enumerate(m)}
               for m in ((1, 4, 5, 2, 0, 3), (2, 0, 1, 3, 4, 5), (3, 2, 0, 1, 5, 4))]
    p = bipartite(rows, factors, None)[0]
    assert len(p) == 96
    cases = [({}, 2, "UNKNOWN"), ({5: [1]}, 1, "SAT"), ({61: [0]}, 0, "UNKNOWN"),
             ({5: [0], 61: [1]}, 1, "SAT"), ({5: [1], 61: [0]}, 0, "UNSAT"),
             ({5: [1], 61: [1]}, 1, "SAT"), ({5: [0, 1]}, 0, "UNSAT")]
    for at, expected, verdict in cases:
        assert direct(p, at) == expected
        n, weights = compiled(preplanar(p, at))
        sparse = list(weights)
        result = decide_weights(n, iter(reversed(sparse)))
        # A second replay with actual integers, streamed rather than stored.
        assert result[0] == verdict
        assert decide_weights(n, ((1 << u) | (1 << v) for u, v in sparse))[0] == verdict
        rr, pins = decode_restricted(n, reversed(sparse))
        if verdict == "UNSAT" and len(at) == 2:
            steps, last = result[1]
            assert len(steps) >= 4
            assert not verify(rr, pins, verdict, ((), last))
            for i, (row, v, b) in enumerate(steps):
                assert not verify(rr, pins, verdict,
                                  (steps[:i] + ((row, v, 1-b),) + steps[i+1:], last))
            assert not verify(rr, pins, verdict, (steps, ("row", -1)))
        print(n, at, expected, verdict, result[1])
    assert decide_weights(3, (3, 6)) == ("UNKNOWN", None)

if __name__ == "__main__":
    test()
