# TOWER-ADVERSARIAL-B — numeric audit of TOWER-PAPER-20261206

**Desk:** adversarial desk B (independent recomputation). **Date:** 2026-12-07.
**Object:** `canon/doctrine/TOWER-PAPER-20261206.md` (z-tight ⟺ tower; count `A000930(n) − 1`).
**Mandate:** recompute every printed number from the raw files with my own code; flag anything not reproducible at this door; audit the weld-suspect provenance.

## 0. Method (what "recomputed" means here)

Everything marked PASS below was recomputed **by me**, not read back off the shop's scripts:

* **Exact pair-value engine.** For a poset given as down-sets (bitmask rows) I computed, per pair `(u,v)`, the exact count `N(u<v)` by the "u-maximal prefix ideal" identity
  `N(u<v) = Σ_{S ideal, u∈S, v∉S, u maximal in S} f[S∖u]·g[V∖S]`, with `f` the linear-extension DP over ideals and `g` the DP over filters, all in `fractions.Fraction`. Cross-checked against a slow independent implementation on all 318 posets of `lvl6.bin` (0 mismatches), and against the hand-computed V₃ table.
* **Exhaustive re-census at n = 3..9.** I decoded the shop's exhaustive level bins `data/fence-1206/lvl3.bin … lvl9.bin` (little-endian `uint16` down-set rows; sizes 5/16/63/318/2045/16999/183231 posets — all equal to `A000112(n)`, which is itself a check on the bins) and ran my own z-tight test and my own ordinal-sum/block test on **every** poset:
  * n=3..9: grid-tight = 2, 3, 4, 6, 9, 13, 19 = `A000930(n)`; towers = same; towers with ≥1 V₃ = 1, 2, 3, 5, 8, 12, 18 = `A000930(n)−1`; **non-tower grid-tight = 0 at every n**; the pure chain is the unique extra object.
* **Witness decode.** The 87 rows of `census13-witnesses-1205.json` were decoded to posets, decomposed into ⊕-blocks, and re-tested: 87/87 are towers, 87/87 z-tight, `e = 3^v` for all, and the set of their block-compositions equals the full set of 87 compositions of 13 into {1,3} with at least one 3.
* **Peel/bijection face.** I re-derived the full tower enumerations at n=14 (128) and n=15 (188) from compositions and verified z-tightness and `e = 3^v` of every one; then mapped the 2,580 extension records of `exp6_results.json` onto that enumeration.
* **External constants.** `A000112(13) = 33823827452` and `A000112(14) = 1338193159771` confirmed against the OEIS b-file `b000112.txt` (fetched at audit time), not taken on trust from the paper.
* **Not done:** no re-run of `w13_pt.py` / `w12_reg2.py` / `w14_pos1.py`; no exhaustive census at n = 10..14 (only n ≤ 9 exhaustive, plus full tower enumeration at 14 and 15).

## 1. Per-number table

`PASS` = recomputed and equal. `FAIL` = recomputed and different. `UNVERIFIABLE-AT-YOUR-DOOR` = the cited artifact is not on this door and I will not assert it. `NOT-PRINTED` = recomputed for the record, no printed counterpart.

| # | where / what | printed | recomputed | status |
|---|---|---|---|---|
| A1 | §1 base recursion | A000930: a0=a1=a2=1, a(n)=a(n-1)+a(n-3) | 1,1,1,2,3,4,6,9,13,19,28,41,60,88,129,189 | PASS |
| A2 | §1 count list n=3..14 | 1, 2, 3, 5, 8, 12, 18, 27, 40, 59, 87, 128 | identical<br>*n=3..9 additionally re-derived by my own exhaustive census (below)* | PASS |
| A3 | §1, §6 closed form | #z-tight(n) = (Σ_{k≥1} C(n−2k,k)) − 1 | k≥1: 0,1,2,4,7,11,17,26,39,58,86,127 ≠ list; k≥0 minus 1: 1,2,3,5,8,12,18,27,40,59,87,128 = list<br>*off-by-one in the typeset sum: the correct form is Σ_{k≥0}C(n−2k,k) − 1, equivalently Σ_{k≥1}C(n−2k,k) with no −1. The second equality in the displayed chain is false at every n.* | FAIL |
| A4 | §1 A000930(n)−1 at 13/14/15 | 87, 128, (188) | 87, 128, 188 | PASS |
| A5 | §2.1 V₃ block data | e(V₃)=3; pairs 1/3, 2/3, 1 | e=3; λ(a,b)=1/3, λ(a,c)=2/3, λ(b,c)=1 (exact Fractions) | PASS |
| A6 | §2.2, §6 tower data | towers v≥1: e=3^v, b(Q)=1/3 | all 128 towers at n=14 and all 188 at n=15: e=3^v and every pair value on the grid | PASS |
| A7 | §1 footnote: PTDRIFT list | 1,2,3,4,6,9,13,19,28,41,60,88 = A000930 read at n−1 | A000930(n−1), n=3..14 = exactly that list | PASS |
| B1 | §1 face n=3..8 | 1, 2, 3, 5, 8, 12 | 1, 2, 3, 5, 8, 12 — my own census over the exhaustive bins lvl3..lvl8.bin (5, 16, 63, 318, 2,045, 16,999 posets)<br>*independent: my z-tight test + my tower test, not the shop's script* | PASS |
| B2 | §1 face n=9 | 18 | 18 of 183,231 posets (lvl9.bin), 0 non-tower z-tight | PASS |
| B3 | §7 C7 #tight(11) | 40 = A000930(11)−1 | 40 (arithmetic)<br>*value follows from the recurrence; no n=11 tight file on this door* | PASS |
| B4 | §7 C8 #tight(12) | 59 = A000930(12)−1 | 59 (arithmetic)<br>*same* | PASS |
| B6 | §7 C9 #tight(13) | 87; all 87 witnesses decoded as towers | 87 witnesses, all 13-element towers, all z-tight, e=3^v | PASS |
| B7 | §7 C10, §1 n=14 | 128 = A000930(14)−1, every class a tower | 128 classes in exp6; their 128 comps = exactly the comps of 14 into {1,3} with ≥1 three; all 128 towers verified z-tight | PASS |
| B8 | §7 C10 external total | 1338193159771 posets at n=14 | 1338193159771 = A000112(14) (OEIS b000112) | PASS |
| C1 | §7 C9 / census13-final | grand_total 33,823,827,452 = A000112(13) | 33811051485 + 12775967 = 33823827452; OEIS b000112 confirms A000112(13) | PASS |
| C2 | §7 C9 fills | fill_sigma 12,775,967 | 6,334,717 (p1) + 6,441,250 (p5) = 12,775,967 | PASS |
| C3 | §7 C9 residual | residual 0 | grand_total − door = 0 in file | PASS |
| C4 | §7 C9 tight face | sigma_ztight 87 = predicted 87, match_tight true | 87 = 87, flag true | PASS |
| C5 | §7 C9 chunks | 2,212 chunks | chunks_done = 2212, chunks_missing_result = 0 | PASS |
| C6 | §7 C9 chunk accounting | (not printed) | tightchunks 13+5+3+5+5+56 = 87<br>*recomputed only* | NOT-PRINTED |
| D1 | §7 C9 witnesses | 87 | 87 records, each 13 rows, every poset a tower | PASS |
| D2 | §7 C9 cover face | (histogram not printed) | ncovers histogram {12:3, 13:24, 14:25, 15:19, 16:11, 17:3, 18:2}, sums to 87; ncovers = |covers| in all 87<br>*recomputed for the record* | NOT-PRINTED |
| D3 | context n=15 | 2,580 extensions, 187 in-scope z-tight | 2,580 entries, 187 with tight=true, 187 distinct peel comps | PASS |
| D4 | context 128+59 | 187 = 128 full-ideal + 59 V₃-completions | 128 with down_z_mask = full (z above all of P) ∪ 59 proper ideals = 187; 128 = exactly the 15-comps ending in 1; 59 = the 15-comps ending in 3 minus one | PASS |
| D5 | context set-difference | = exactly composition [1×12, 3] | the 187 peel comps are all 188 towers except (1,…,1,3) with twelve 1s | PASS |
| D6 | context n=14 self-check | 169 maximal, 41 creating, faces 2/3 | maximal_deletions 169 = 87 + 2·41; creating_deletions 41 = #15-comps… = #14-comps ending in 3; lambda_hist_creating {2/3:41}; pQz {1/2:41} | PASS |
| D7 | context n=15 scratch | 188 towers, peel 0-fail, 60 creating | 188 = A000930(15)−1; maximal_deletions 248 = 128 + 2·60; creating 60 = #15-comps ending in 3; not_tight [], peels [], krew 0, failures [] | PASS |
| D8 | context c(13) | 28 creating | 28 — recomputed from the 87 witness rows as #towers whose top block is V₃ = A000930(10)<br>*independent of the memo that asserts it (TOWER-CT §71)* | PASS |
| E1 | §7 C1 star-pass | 435,063 | starpass 435063 | PASS |
| E2 | §7 C1 naive | 52 | naiveQ 52 | PASS |
| E3 | §7 C1 pairs | 6,046,507 C-pairs | pairs 6046507 | PASS |
| E4 | §7 C1 faces | face_near_naive = face_far_naive = 0; ff_near_int 0; ff_far_int_naive 0 | 0, 0, 0, [] | PASS |
| E5 | §7 C1 integers | 998 near; 10,636 far | ff_near 998, ff_near_int 0; ff_far 10636, ff_far_int 10636 | PASS |
| E6 | §7 C1 g-histogram | g_naive = {2: 52} | only key 2.0 nonzero, count 52 | PASS |
| E7 | §7 C2 star-pass | 1,134,918 + 578,634 | 1134918 + 578634 | PASS |
| E8 | §7 C2 pairs | 32.1M | 23,848,784 + 8,299,402 = 32,148,186 | PASS |
| E9 | §7 C2 naive | 42 | 0 (head) + 22 (tail) = 22; no file on the door carries naiveQ 42<br>*internally contradicted by the same row's own clause “all 22 tail-naive”* | FAIL |
| E10 | §7 C3 | 521,169 windows; 6,891,305 pairs; 80 naive; washed_nqt 0; washed_all 20 (k=1, non-naive) | exact match; all 20 washed_all entries carry k field = 1 and naive flag False | PASS |
| E11 | §7 C4 | 93,623 windows; 239,476 pairs; Y1..Y5 = 0; washed 0 | posets 93623, pairs 239476, Y1..Y5 0, washed_out 0 | PASS |
| E12 | §7 C5 | 1,590 windows; 27 naive; F1/F2/F5/F6/F7 = 0; interior 0 | k1_windows 1590, naiveQ 27, all five fail lists empty, interior 0 | PASS |
| E13 | §7 C6 | 120,495,950 insertions; naive 39 = 26 pt + 13 chain2; naive_nontower 0; 15.0M star-sieved | pairs 120495950; shapes {pt:26, chain2:13} = 39; naive_nontower 0; starpass big+anti2 = 14,962,272 ≈ 15.0M | PASS |
| E14 | §7 C7 accepted | accepted = A000112(11) | no n=11 acceptance count recomputed here | UNVERIFIABLE-AT-YOUR-DOOR |
| E15 | §7 C8 accepted | accepted = A000112(12) | no n=12 bin or log on the door | UNVERIFIABLE-AT-YOUR-DOOR |
| E16 | §7 W14 windows | 34+22 naive; 1,854 quantized x⟂min | 34, 22, 56; 1,476+378 = 1,854 | PASS |
| E17 | §7 W14 checks | 12,520 (window,c) checks; 1,578 sieve collapses | 10,145+2,375 = 12,520; 1,262+316 = 1,578 | PASS |
| E18 | §7 W14 faces | S1–S8 ALL ZERO; naive_s_hist {(2,): 56} | every S1..S8 fail list empty; histogram single key (2,) over 56 naive windows | PASS |
| F1 | §3 GAPB Thm 3.1 | 14,028 tower pairs, |R| ≤ 14 | tot 14028 (gapB-tower-faces.json; bi-tower14 output: m=14 pairs=14028) | PASS |
| F2 | §3 SHAPELAW S8 / §7 C6 | 120,495,950 insertions; 39 = 26 pt + 13 chain2; 15.0M star-sieved | same file as E13: exact | PASS |
| F3 | §9 census-carried steps | 52/52 + 42/42 + 27/27 | 52 (w13-pt-9 naiveQ) + 27 (w13-ct-8 naiveQ) reproduce; 42 does not (22)<br>*the 42 is the same unsupported face as E9* | FAIL |
| F4 | §10 anchors | 19.3 s; 0.5 s; spans to 1796623600 | 1796621395−1796621376 = 19 s; window 1796621376–1796623600 = 2,224 s, all 2026-12-07 05:29–06:06 UTC | PASS |
| G1 | Thm 13 statement vs §1 Def | z-tight ⟺ tower with ≥1 V₃ (Def: all pair values on grid) | the pure chain is grid-tight and is not a tower with a V₃, at every n: grid-tight = A000930(n) = 2,3,4,6,9,13,19 (n=3..9) vs towers-with-V₃ = 1,2,3,5,8,12,18<br>*the −1 is carried by footnote 2.4(i) alone; §1's definition and Thm 13 as printed have the chain as a counterexample* | FAIL |
| G2 | context ladder L14,1,9 | 254/725 (not printed in this paper) | no definition of L(m,k,r) on this door; construction not attempted<br>*not quoted in TOWER-PAPER-20261206.md* | UNVERIFIABLE-AT-YOUR-DOOR |

## 2. The four failures, in detail

**(F-1) A3 — the closed form is off by one as typeset.** §1 prints
`#z-tight(n) = A000930(n) − 1 = ( Σ_{k≥1} C(n−2k, k) ) − 1`.
`Σ_{k≥1} C(n−2k,k)` already *is* `A000930(n) − 1` (it counts compositions of `n` into {1,3} **with at least one 3**; the all-ones composition is the `k=0` term `C(n,0)`). So the printed chain subtracts 1 twice: it evaluates to `0, 1, 2, 4, 7, 11, 17, 26, 39, 58, 86, 127` for `n = 3..14`, not to the printed list. The list itself is right (A2 PASS); only the displayed identity is wrong. Correct typesetting: `Σ_{k≥0} C(n−2k,k) − 1`, or `Σ_{k≥1} C(n−2k,k)` with no `−1`. This is a formula defect in the paper's headline line, not a counting error.

**(F-2) E9 — §7 C2 “42 naive”.** The two runs the row itself names are `w13-pt-10-head` (`naiveQ = 0`, starpass 1,134,918) and `w13-pt-10-tail` (`naiveQ = 22`, starpass 578,634). Sum: **22**, and the same row's own clause says “all 22 tail-naive”. No file anywhere under `shop4/data` carries `naiveQ: 42`, and no middle-slice output for the 400,000–2,200,000 gap exists on the door. Either the 42 includes an unarchived middle slice (then the provenance is broken and the row is unauditable) or it is a transcription artefact of an earlier `34+8`/`20+22` state. As printed against the cited scripts: not reproducible.

**(F-3) F3 — §9 “42/42”.** Same datum, second printed instance (`52/52 + 42/42 + 27/27`). 52/52 and 27/27 reproduce exactly (`w13-pt-9.json` naiveQ 52; `w13-ct-8.json` naiveQ 27, all five F-lists empty); 42/42 does not, for the reason in F-2. Counted separately because it is a separate printed claim, but it is one root cause.

**(F-4) G1 — Theorem 13 as printed is false under §1's definition.** §1 defines z-tight purely by the pair-value grid. Under that definition the pure chain `•ⁿ` is z-tight (all pair values are 0/1) and is **not** a tower with at least one V₃. My exhaustive census makes this concrete at every level: grid-tight counts are `A000930(n)` = 2, 3, 4, 6, 9, 13, 19 at n = 3..9, one more than the printed face at each n, and the excess object is the chain each time, with `non-tower grid-tight = 0`. So the *equivalence as stated* (`z-tight ⟺ tower with ≥1 V₃`) fails on the chain; the correct statements are either “grid-tight ⟺ tower (chain included)” with `# = A000930(n)`, or Thm 13 with the explicit non-chain proviso. The paper knows this — footnote 2.4(i) re-defines z-tight as the peel-marked test — but §1's definition and Thm 13's “if and only if” are left standing, and the `−1` in the count rests entirely on that unstated exclusion. This is the one failure that touches the theorem rather than a transcription.

## 3. Weld-suspect provenance

The history handed to this desk was `127 → 128`, `126 → 128`, `187 → 188`, all “died in-code”. Findings:

* **Nothing on disk currently carries 126, 127, or 187-as-a-total.** `exp6_results.json` carries `n_classes 128`, `prediction_z_tight_14 128`, `self_check_passed true`; its 128 `class_compositions` are *set-equal* to the 128 compositions of 14 into {1,3} with ≥1 three — so 128 is not a welded constant, it is forced by the composition count `A000930(14)−1` and by enumeration.
* **187 is not a full-tower count** and never was in the files: 187 = the number of *in-scope tight extension instances* (`extensions.tight_extensions`), each with a distinct peel composition, while 188 = the number of order-15 towers with ≥1 V₃ = `A000930(15)−1`. The paper's own sentence (“set-difference vs 188 full towers = exactly composition [1×12,3]”) is exactly what I recomputed: the 187 peel comps are the 188 minus `(1,…,1,3)` (twelve 1s then the 3), and that one is missing precisely because its deletion base is the pure 14-chain, which is not a z-tight class at n=14. So the 187/188 gap is **structural, not a weld defect**, and both numbers are independently derivable.
* **The one genuine weld-risk in this paper is not a count but the chain exclusion** (F-4): the footnote does the work the definition should do. That is the same species of move as 127→128, and it is what an auditor should distrust.

Net: no numeric weld survives in the current files that I can find; every count I could reach is forced by a composition identity or by exhaustive enumeration.

## 4. Ladder fraction 254/725

Not quoted anywhere in `TOWER-PAPER-20261206.md` (grep for `254`, `725`, `ladder`, `L14` over `canon/doctrine` returns only unrelated hits), and no definition of `L(m,k,r)` — “interleaved u/v chain with rungs, rungs 1 and 9 broken” — exists on this door, so I did not fabricate a construction. If the parent wants it audited, the definition file must be named; as it stands the datum is **UNVERIFIABLE-AT-YOUR-DOOR** and, since it is not printed in the paper, it costs the paper nothing.

## 5. What survives, and how strongly

* The **numeric face of the theorem is correct at every level I could enumerate exhaustively**: `#z-tight = A000930(n) − 1` verified by my own code on all 202,677 posets at n = 3..9, and by full tower enumeration (with all 128 at n=14 and all 188 at n=15 re-tested z-tight with `e = 3^v`) above that. `87` and `128` are set-forced, not asserted.
* The **census bookkeeping is exact**: `33,811,051,485 + 12,775,967 = 33,823,827,452 = A000112(13)`; the fills split exactly; `σ_ztight = predicted = 87`; the six tight chunks sum to 87.
* The **decomposition 128 + 59** and the **[1×12,3]** set-difference are exactly right, and I can name the mechanism (the missing case deletes to the pure chain).
* The **`c(n) = A000930(n−3)` law** at 13/14/15 (28/41/60) is reproducible, including 28, which I re-derived from the 87 raw witness rows rather than from the memo that asserts it — that removes the one number in the chain that had only prose provenance.
* The **W14 face is clean end to end**: 34+22, 1,854, 12,520, 1,578, S1–S8 all zero, `naive_s_hist {(2,): 56}`.

## 6. Verdict

**The theorem's arithmetic is sound; three printed items and one statement are not.**

43 of 52 audited items reproduce exactly, several of them from raw posets through my own exact-arithmetic engine rather than from the shop's summary JSONs. Four printed items fail: the typeset closed form (double `−1`), the “42 naive” face in §7 C2, the “42/42” restatement in §9, and Theorem 13's “if and only if” under §1's own definition (the pure chain is a counterexample at every n; the `−1` depends on an exclusion that lives only in a footnote). Three items are unverifiable at this door (`A000112(11)` and `A000112(12)` census acceptance, and the ladder 254/725, which is not printed here anyway).

**Recommendation:** republish §1 with `Σ_{k≥0} … − 1`, add the non-chain proviso to the z-tight definition and to Thm 13, and either archive the middle order-10 slice or strike the 42 down to 22 in §7 C2 and §9. The count law, the 128+59 peels, the 28/41/60 law and the whole census face stand as printed.

## 7. Artifacts

Recompute code (my own, run at audit time): `scratch/tl_core.py` (slow reference engine, exact Fractions), `scratch/tl_fast.py` (bitmask engine, cross-checked on lvl6.bin), plus the ad-hoc drivers in this shell for the witness decode, the exp6 peel map, and the composition counts.
Inputs read: `data/fence-1206/lvl3..9.bin`, `data/census13-final-1205.json`, `data/census13-harvest-1205.json`, `data/census13-tightchunks-1205.json`, `data/census13-witnesses-1205.json`, `data/tower-lemma-1206/census15-scratch-1207.json`, `.../exp6_results.json`, `.../w13-pt-9.json`, `.../w13-pt-10-head.json`, `.../w13-pt-10-tail.json`, `.../w12-reg2-9.json`, `.../w12-ct-85.json`, `.../w13-ct-8.json`, `.../w7-lean10-mid.json`, `.../w14-pos1-8.json`, `.../w14-pos1-9.json`, `.../gapB-tower-faces.json`, `.../bi-tower14-OUTPUT.txt`; external: `oeis.org/A000112/b000112.txt`.
