"""Cross the actual inverse compiler, then replay YES on the original core."""
import json
import subprocess
from pathlib import Path
from mod3_pin_deficit import components, replay, solve
from mod3_pin_deficit_connected import build
from mod3_pin_matching import residual
from mod3_pin_matching_checks import physical
from mod3_restricted_weights import decode_restricted

JS = Path(__file__).with_name("mod3_pin_matroid.js").resolve()

def main():
    for expected in ("SAT", "UNSAT"):
        rows, ps = build(expected, 1)
        _, (n, weights) = physical(rows, ps)
        rows, pins = decode_restricted(n, reversed(list(weights)))
        tag, (facts, clauses) = residual(rows, pins)
        assert tag == "RESIDUAL"
        [(_, (L, R, triples, pairs))] = list(components(rows, facts, clauses))
        left = {l: i for i, l in enumerate(L)}
        edges = {r: {} for r in R}
        for v, (l, r) in pairs.items():
            if l not in left:
                l, r = r, l
            edges[r][left[l]] = v
        ordered = sorted(triples)
        inp = [len(L), [sorted(edges[r]) for r in R],
               [[left[l] for l in triples[v]] for v in ordered]]
        cmd = """
const {solve}=require(process.argv[1]);
const input=JSON.parse(require('fs').readFileSync(0,'utf8'));
let x=654321n;
function draw(p){x=(x*6364136223846793005n+1n)%(1n<<64n);return x%p;}
console.log(JSON.stringify(solve(...input,draw)));
"""
        answer = json.loads(subprocess.check_output(
            ["node", "-e", cmd, str(JS)], input=json.dumps(inp), text=True))
        if answer:
            chosen = {ordered[i] for i in answer["triples"]}
            chosen.update(edges[r][l] for r, l in zip(R, answer["pairs"], strict=True))
            z = tuple(facts.get(v, int(v in chosen)) for v in range(len(rows)))
            assert expected == "SAT" and replay(rows, pins, "SAT", z)
        else:
            assert expected == "UNSAT"
            decision, proof = solve(rows, pins)
            assert decision == "UNSAT" and replay(rows, pins, decision, proof)
        print(n, "verified SAT" if answer else "UNKNOWN; separate Hall proof of UNSAT")

if __name__ == "__main__":
    main()
