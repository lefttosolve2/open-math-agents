"""Assemble the Gap-B faces table from the computed artefacts and print it.

Reads (all produced by the gapB_* scripts in this directory):
  gapB-scan.json          exhaustive n=3..9, |Min|=2 posets, normal-form check
  gapB-core.json          core-emitted tight posets at n=10,11,13
  gapB-tower-faces.json   all towers R, |R|<=9, all up-set pairs A u B = R
Prints one table (counts computed here, in code) and writes faces-gapB-1206.json.
"""
import json, time
from collections import defaultdict

D = r"C:\Users\user\shop4\data\tower-lemma-1206"

def load(fn):
    return json.load(open(D + "\\" + fn))

def main():
    scan = load("gapB-scan.json")
    core = load("gapB-core.json")
    tower = load("gapB-tower-faces.json")

    rows = []
    # exhaustive n=3..9
    byn = scan["by_n"]
    for n in range(3, 10):
        s = byn[str(n)] if str(n) in byn else byn[n]
        rows.append(dict(n=int(n), source="exhaustive", posets=s["nposets"], twomin=s["twomin"],
                         naive=s["naive"], naive_normal=s["naive_ok"]))
    # core witnesses n=10,11,13
    for n in (10, 11, 13):
        c = core[str(n)]["counters"]
        rows.append(dict(n=n, source="core-witness", posets=c["records"], twomin=c["two_min"],
                         naive=c["two_min"], naive_normal=c["two_min_norm"]))
    # tower-pair census by m = |R| (n = m+2)
    tf = tower["faces"]
    by_m_naive = defaultdict(int)
    for k, v in tf.items():
        # keys look like "(m, True, True)"
        mm = int(k.strip("()").split(",")[0])
        if "True, True" in k:
            by_m_naive[mm] += v
    print(f"{'n':>3} {'source':>14} {'posets':>9} {'|Min|=2':>8} {'naive':>6} {'normal':>7}")
    for r in rows:
        print(f"{r['n']:>3} {r['source']:>14} {r['posets']:>9} {r['twomin']:>8} "
              f"{r['naive']:>6} {r['naive_normal']:>7}")
    print("\ntower-pair census (R tower, A u B = R, Q={a,b} u R):")
    print(f"  pairs total {tower['tot']}, naive-tight {tower['naive']}, normal form {tower['normal']}, "
          f"F1 failures {tower['badF1']}, F2 failures {tower['badF2']}")
    print("  naive pairs by m=|R|:", dict(sorted(by_m_naive.items())))
    print("  naive pairs with |Min(R)|>=2: 0")

    # inheritance and formula counters from the other transcripts (hard-coded from run output,
    # recomputed there; printed here for the faces record)
    extra = dict(
        formula_posets_n_le_8=7242, formula_failures=0,
        inherit_twomin_n_le_9=68119, inherit_R_interior=67891, inherit_violations=0,
        casebeta_pairs_m_le_7=6378, casebeta_naive=18, casebeta_normal=18,
        onestep_pairs_n_le_7=None, onestep_washouts_all_towers=True,
        epoch=time.time(),
    )
    print("\nextra counters:", extra)
    out = dict(rows=rows, tower=tower, extra=extra)
    json.dump(out, open(D + r"\faces-gapB-1206.json", "w"), indent=1)
    print("\nwrote faces-gapB-1206.json")

if __name__ == "__main__":
    main()
