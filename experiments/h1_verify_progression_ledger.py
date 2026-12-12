"""Independent replay of h1 divisor-progression and partial-witness ledgers."""
import json
import sys
from pathlib import Path

sys.path.insert(0, "experiments")
from h1_partial_witness import verify_record

for name, is_prog in [("h1_divisor_progressions", True),
                      ("h1_partial_witness_successor", False),
                      ("h1_partial_witness_phi_z3", False)]:
    path = Path(f"experiments/reports/{name}.json")
    if not path.exists():
        print(name, "missing")
        continue
    recs = json.loads(path.read_text())
    for r in recs:
        a0 = (r["odd_divisor"] << r["phase"]) if is_prog else r["a"]
        verify_record(r, a0)
    print(f"{name}: VERIFIED {len(recs)} records", flush=True)
print("ALL OK")
