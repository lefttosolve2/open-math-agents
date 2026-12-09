"""Desk 5 -- faces table for the wash-out enumeration, |P| = 2..9.

Per level:  (P,C) pairs, pairs surviving the star filter, pairs surviving the
Gamma filter, naive-tight Q produced, (W) hypotheses (P has an interior pair),
of which towers, counterexamples.  Plus the structural face of every hypothesis.

Levels 2..7 are swept here; 8 and 9 are read from the production partials.
Writes w5-faces.json and prints a markdown table.
"""
import sys, json, os
sys.path.insert(0, r"C:\Users\user\shop4\data\tower-lemma-1206")
import w5_sweep3 as S

OUT = r"C:\Users\user\shop4\data\tower-lemma-1206"
A930 = [1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28, 41, 60, 88]


def main():
    rows = {}
    inst_all = []
    for n in range(2, 8):
        st, inst = S.sweep_level(n, chunk=10 ** 9,
                                 outfile=os.path.join(OUT, "w5-sweep%d-partial.json" % n))
        rows[n] = dict(st)
        inst_all += inst
    for n in (8, 9):
        d = json.load(open(os.path.join(OUT, "w5-sweep%d-partial.json" % n)))
        rows[n] = dict(d["stat"])
        inst_all += d["inst"]
    print("| n=|P| | pairs | star | gamma | naive Q | W_hyp | towers | counter | A930(n+1) |")
    print("|---|---|---|---|---|---|---|---|---|")
    tot = dict(pairs=0, star_pass=0, gamma_pass=0, naive=0, hyp=0, hyp_tower=0, counter=0)
    for n in sorted(rows):
        r = rows[n]
        for k in tot:
            tot[k] += r.get(k, 0)
        print("| %d | %d | %d | %d | %d | %d | %d | %d | %d |"
              % (n, r["pairs"], r["star_pass"], r["gamma_pass"], r["naive"],
                 r["hyp"], r["hyp_tower"], r["counter"], A930[n + 1]))
    print("| TOTAL | %d | %d | %d | %d | %d | %d | %d | |"
          % (tot["pairs"], tot["star_pass"], tot["gamma_pass"], tot["naive"],
             tot["hyp"], tot["hyp_tower"], tot["counter"]))
    # structural face of the hypotheses
    from fractions import Fraction
    def val(s):
        a, b = s.split("/")
        return Fraction(int(a), int(b))
    struct = dict(total=len(inst_all),
                  first_block_v3=sum(1 for i in inst_all if i["types"][0] == 3),
                  min2=sum(1 for i in inst_all if i["minQ"] == 2),
                  unique_interior=sum(1 for i in inst_all if len(i["Pint"]) == 1),
                  lamP_half=sum(1 for i in inst_all if len(i["Pint"]) == 1
                                and val(i["Pint"][0]["lamP"]) == Fraction(1, 2)),
                  lamQ_in_v3_values=sum(1 for i in inst_all if len(i["Pint"]) == 1
                                        and val(i["Pint"][0]["lamQ"]) in (Fraction(1, 3), Fraction(2, 3))),
                  lamP_values=sorted({str(val(i["Pint"][0]["lamP"])) for i in inst_all
                                      if len(i["Pint"]) == 1}),
                  lamQ_values=sorted({str(val(i["Pint"][0]["lamQ"])) for i in inst_all
                                      if len(i["Pint"]) == 1}))
    print("\nSTRUCTURE OF THE HYPOTHESES:", struct)
    json.dump(dict(rows=rows, totals=tot, structure=struct, inst=inst_all),
              open(os.path.join(OUT, "w5-faces.json"), "w"))


if __name__ == "__main__":
    main()
