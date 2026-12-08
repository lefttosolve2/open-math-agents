# TOWER-ADVERSARIAL-E — round-2 re-audit of the RESTATED `TOWER-PAPER-20261206`

**Desk:** adversarial desk E, round 2 (independent, 2026-12-07). **Target:** `canon/doctrine/TOWER-PAPER-20261206.md` as restated 12-07 (136 lines; status line l.5, rows C5-19581/82/83).
**Round-1 inputs read:** `TOWER-ADVERSARIAL-A-20261207.md` (6 GAPs, 9 WEAKs), `TOWER-ADVERSARIAL-B-20261207.md` (4 FAILs); desk C consulted through `PTDRIFT` ERRATA 12-07 and `w14` DISCLOSURE 12-07 (C not re-read in full at this door).
**Mandate:** (1) verify each restated line against the memo line it cites; (2) hunt overclaims the restatement introduced or left standing; (3) recompute every printed census number from the JSON files; (4) publishability verdict + FIX list.
**Method / my own machine work (no shop script was re-run for its own result):**
* `scratch/deskE_towers.py` — posets built from compositions, **linear extensions enumerated by DFS** (e = 3^v ≤ 243 throughout, so the enumeration is exhaustive, not sampled), pair precedences counted as integers, the restated §1 definition run clause by clause on **all 128 towers at n=14, all 188 at n=15, all 276 at n=16**, and on the pure chains.
* `scratch/deskE_bins.py`, `scratch/deskE_n9.py` — exhaustive re-run of the restated §1 definition over the shop's level bins `lvl3..lvl9.bin` (**all 202,677 posets, n = 3..9**), with my own `f`/`g` DP and the `u`-maximal-prefix-ideal identity `N(u<v) = Σ_{S∋u, v∉S, u max in S} f[S∖u]g[S]`.
* JSON recomputation: every number in §7 was read off the file it names and re-summed in code; **zero hand arithmetic** in this memo.
* **Doors:** `1796660700`–`1796661237` (`date -u +%s`, audit close `1796661237`). No CORPUS/ledger edits, no git, no `w13_*`/`w12_*`/`w14_*` re-runs.

---

## 0. Verdict in one line

**The status line is now honest; the body it heads is not.** The restatement fixed the definition (G3), the closed form (A3/B FAIL-1) and the 42→22 face (B FAIL-2/3) — all three verified at this door — but it retracted the unconditional claim **in the header only**, leaving the body asserting it in five places (Theorem 13's own display "unconditional", §3's "All items PROVED, all n", §6 case 3 closed with `∎` and a non-existent citation, §4's "13.1b PROVED, all n", §9's "census steps DISCHARGED"). As printed the paper is **not publishable-as-honest**; after five mechanical edits it is, as a finite-range theorem with a named residue.

---

## 1. Restated lines against the memos they cite

Legend: **C** = CONSISTENT (the memo carries exactly what the paper now says) · **NC** = NOT CARRIED (the paper asserts more than the cited line) · **X** = CONTRADICTS the memo.

| # | restated line (paper) | cited memo line (read verbatim at this door) | verdict |
|---|---|---|---|
| 1 | l.5 "finite-range form, unconditional where claimed" | `SHAPELAW` l.10 "**Status (live): PROVED-PARTIAL — named residue R2 (pair-level, general n)**"; l.171 "`(W)` = R2 exactly"; l.182 `axiom R2 : PairSieveRigidity … [= the sorry]` | **C** |
| 2 | l.5 "case 3 … is the named residue R2 … NOT proved" | `FENCE-BASECASES` l.170 "**Single gap: the crux lemma**"; l.185 "**UNPROVED:** the crux lemma, hence the all-n statement" | **C** |
| 3 | l.5 "verified to depth `\|P\| ≤ 10` / order ≤ 12" | `SHAPELAW` l.197 "zero counterexamples for all `\|P\| ≤ 10` exhaustively and all naive-tight posets of order ≤ 12" | **C** |
| 4 | l.5 "the (⇒) for chain windows (… Thm 12.11 quantization, k≥3 scope EMPTY)" | `CTDRIFT` l.58–62 Thm 12.11 "(b) `k ≤ 2`", stated for `C = P∖D ≠ ∅`; l.68 "`k ≥ 3`: no such `Q` exists" | **C** as to `k ≤ 2`; the parenthetical "`\|D\| ≥ 3` … k≥3 EMPTY" is self-cancelling prose (a `\|D\| ≥ 3` chain window *is* `k ≥ 3`, which is empty) — editorial, not a claim (see W3 below for the `C = ∅` scope gap) |
| 5 | l.5 "`D ∈ {∅, point, chain2}` modulo Lemma 13.1b … verified-at-depth" | `w14-LEMMA-PROOFS` DISCLOSURE 12-07 (iii): "13.1b reads **verified-at-depth** until the repair lands" | **C** |
| 6 | l.5 "the former status line … is retracted" | `w14` DISCLOSURE (iii) last sentence: "The status of Theorem 13 is the restated finite-range form … the '0 census-carrying steps / unconditional all n' line is retracted" | **C** |
| 7 | l.14 §1 z-tight = grid **+ at least one pair at `1/3`/`2/3`**; "matching the rig test `interior_free + has_fair`" | `FENCE` §1.1 (l.26–33) rig test: `T ≥ 3`, `3\|T`, no `3N` strictly inside `(T,2T)`, ≥1 pair at `{T,2T}`; `delib.py` l.106 `len(f['fair'])>0 and len(f['interior'])==0`; `deskF_lib.py` l.183/187 `interior_free`/`has_fair`; `LEMMA-ATTEMPT` §2 (i)–(iii) | **C** — and the two tests are *equivalent*, not merely compatible: a fair pair gives `3N ∈ {e,2e}` so `3 \| e`, and `e = 1` (the chain) cannot be fair; the machine runs in §2 are consistent at every level |
| 8 | l.16 **Theorem 13 (…; unconditional)** | l.5 of the same file: "finite-range form"; `FENCE` l.185; `SHAPELAW` l.10 | **X** (same page) |
| 9 | l.18 closed form `A000930(n) − 1 = (Σ_{k≥0} C(n−2k,k)) − 1` | `LEMMA-ATTEMPT` §2 Corollary "`#towers(n) = Σ_{k≥0} C(n−2k,k) = A000930(n)`, `#tight towers(n) = A000930(n) − 1`" | **C** — and correct at every n (A1/B FAIL-1 repaired; print below) |
| 10 | l.20 footnote: PTDRIFT numeric list is A000930 read at `n−1` | A000930(2..13) = 1,2,3,4,6,9,13,19,28,41,60,88 — recomputed, exact | **C** |
| 11 | l.30 §2.4(i) "z-tight is the grid test **rooted at the peel's marked `z`** … the 13-chain is excluded — its `z` sits interior and forms a pair involving `z`, `WITNESS-STRUCTURE §head`" | `WITNESS-STRUCTURE-1205` correction #2 (l.26): "the z_up/z_dn 'z-position census' is attribution noise … **No semantic z-local law; the rig's tight test is a GLOBAL pair test on Q**"; `FENCE` §5: "excluded because T = 1 / no incomparable pair, **not because of z**" | **X** — retracted reason, and after the l.14 FIX the definition is not `z`-rooted at all |
| 12 | l.34 §3 header "All items **PROVED, all n**" | `GAPA` l.110 "**Theorem A5 (reduction A). Assume (W) and IH.**"; `WASHOUT` l.174 "**Theorem 3.1.** *Assume Prop. 1, Prop. 2, **the Tower Theorem**, `K1`/`K2`, and A5's structural lemma*"; `WASHOUT` l.226 Thm 4.1 "**suppose `Q` is a tower**"; `R2CERT` l.58 `\|P\| ≤ 10`; `SHAPELAW` l.10 | **X** — seven items under the header are conditional or census-bounded |
| 13 | l.36 (⇐) bullet: Thm A, Prop 1, GAPB Thm 3.1, BI §2 | `LEMMA-ATTEMPT` §2/§3 (proved); `GAPB` Thm 3.1 (proved); `GAPB` l.232 "Gap B ⟺ Lemma I" (BI's `B-I` **not** proved) | **C** for Thm A/Prop 1; GAPB/BI are (⇒)-side items under the (⇐) header (desk A W9, unfixed); BI is a WEAK sub-item (desk A item 7, unfixed) |
| 14 | l.37 (⇒) spine "GAP-A/K6 → (W) … both reduced to (W)" | `GAPA` A5/K3 both `Assume (W) and IH` | **C** as a reduction; **X** against the l.34 header |
| 15 | l.37 `WASHOUT` Cor 3.2/3.3/3.4 | `WASHOUT` l.188–196 (Cor 3.2 at l.188 `(W) ⇒ B-I ⇒ Gap B`; Cor 3.3 at l.192; Cor 3.4 at l.196) | **C** — the paper's own l.5 concession ("theorem ⟺ (W) ⟺ R2") matches |
| 16 | l.39 Shape law S1–S8 "machine-sealed at `\|P\| ≤ 10`" | `SHAPELAW` l.10, l.197 | **C** as stated (the row no longer claims all-n); **X** against the header |
| 17 | l.40 R2CERT Thm 11.6 "all-n lemmas + exhaustive `\|P\| ≤ 9`, slice 10, 0 survivors" | `R2CERT` l.58–62 Thm 11.6 verbatim | **C** — this bullet was correctly narrowed by the restatement |
| 18 | l.44 §4 heading "the two counting lemmas, **PROVED**"; l.64 "Lemma 13.1b (ptMinCSingleton — **PROVED, all n**)" | `w14` DISCLOSURE (iii) "13.1b reads **verified-at-depth** until the repair lands"; paper l.5 same | **X** (same page) |
| 19 | l.74 "Lemma 13.1c (ptTailLaw — PROVED, all n)" | `w14` DISCLOSURE (ii): the §3 proof "ends on the Step-5 dichotomy plus transitivity; desk C … the counting step … is **asserted, not derived**", gap disclosed | **NC** — the label is permitted, the disclosure is not carried |
| 20 | l.85 §4 scope note on the integer form → `PTDRIFT` ERRATA 12-07 | `PTDRIFT` l.86 ERRATA 12-07 (witness; `e(C) = e(P)`, `N_P + N_C = e`, value `1/3`; "the λ-form … is the primitive statement") | **C** — exact match, including the scope of the witness (anti2 window, case 3) |
| 21 | l.96 §6 step 2 `k ≤ 2` via Thm 12.11b; `k=1` via 13.1a–c | `CTDRIFT` Thm 12.11 (b) (all n, `C ≠ ∅`); 12.12(ii) | **C**; the `C = ∅` branch of 12.11 is unmentioned (desk A W3, unfixed) — citation scope gap, not a false claim |
| 22 | l.97 §6 step 3 "Thm 11.6 (R2.anti2 **closed, all-n lemmas**) … pair-sieve dichotomy (Descent.sieve / **Thm 12.10**) … `∎`" | `R2CERT` l.58 (`\|P\| ≤ 10`); `CTDRIFT` l.50 Thm 12.10 (margin positivity for an interior `C`-pair of a chain window — no killer-pair engine); `CTDRIFT` l.103 the identical sketch says "SHAPELAW S6/S7 **census lines**" | **X** — overclaim + miscitation, and it closes the case l.5 declares open |
| 23 | l.99 corollary (count law) | follows from §1 + Thm A; recomputed | **C** *given* l.97, which is the residue |
| 24 | l.105–C1 … l.115–W14 census rows | see §3 below | **C** except C6's label (E3) |
| 25 | l.121 §8(i), l.124 §8(iv) | as #11; μ-orientation is a convention stated as a law (desk A W6, unfixed) | **X** (#11 repeat) / **W** |
| 26 | l.130 §9 "`ptMinCSingleton` (13.1b, **proved §4 — census steps DISCHARGED**)", l.132 "census-carried steps … are **DISCHARGED by the §4 proofs**" | `w14` DISCLOSURE (iii); `PTDRIFT` l.88 "**22 naive** (all `g = 2`, all T1-form)" — the 52/52 and 27/27 are machine faces, not discharged proofs | **X** (same page) |
| 27 | l.132 §9 "**axiom list EMPTY; target 0 axioms, 0 sorries**" over the list `(Insertion, GapA, GapB, Descent, CT)` | on disk `data/lean-tower-1206/Tower/` holds **only `Main.lean`, `PT.lean`** (70 + 158 lines), uncompiled; `PT.lean` l.40 still asserts the identity `3N_Q = 2N_P + N_C` which paper l.84 and `w14` l.81 declare **FALSE** (true: `N_Q = N_P + N_C`) | **NC** — "axiom list EMPTY" is stated as fact for files that are absent and unbuilt; the false bookkeeping comment survives (desk A G6, half-fixed) |
| 28 | l.136 §10 anchors `19.3 s (1796621376–1796621395)` | `1796621395 − 1796621376 = 19`; window 1796621376–1796623600 = 2,224 s | **C** (audit arithmetic) |

**Net on (1):** every line the restatement *rewrote* is now consistent with its memo (rows 1–7, 9, 10, 17, 20). Every line it did **not** rewrite is still what round 1 found (rows 8, 11, 12, 18, 19, 22, 26, 27). There is no case where the restated text invents a new *mathematical* claim; the failures are all of one kind — **the retraction did not propagate into the body**.

---

## 2. Machine audit of the restated §1 definition (the (⇐) all-n claim)

The question posed: *is the chain-exclusion clause now consistent with Thm A + Prop 1, and does any tower with `v ≥ 1` fail the new definition?*

**No tower fails; the clause is exactly the `v ≥ 1` condition.**

| run (my code) | towers tested | `e = 3^v` | grid | ≥1 pair at `1/3`/`2/3` | **pass** |
|---|---|---|---|---|---|
| n = 14 (all comps of 14 into {1,3} with ≥1 three) | 128 | 128/128 | 128/128 | 128/128 | **128/128** |
| n = 15 | **188** | 188/188 | 188/188 | 188/188 | **188/188** |
| n = 16 | 276 | 276/276 | 276/276 | 276/276 | **276/276** |
| pure chain `•ⁿ`, n = 14,15,16 | 3 | `e = 3^0 = 1` ✓ | **true** | **false** | **0/3** (correctly rejected) |

`#towers with v ≥ 1 = A000930(n) − 1` recomputed for n = 3..16: 1, 2, 3, 5, 8, 12, 18, 27, 40, **59, 87, 128, 188, 276** — identical to the paper's list at n = 3..14 and to `A000930(n) − 1`. The two typesetting of the closed form (`Σ_{k≥0} … − 1` and `Σ_{k≥1} …`) now agree term by term at every n (desk B FAIL-1 / A3 disposed).

**Exhaustive re-run of the restated definition over the level bins** (my own engine, all posets):

| n | posets | grid-tight (old §1) | **new §1 (grid + fair)** | `A000930(n)−1` | grid-but-not-fair |
|---|---|---|---|---|---|
| 3 | 5 | 2 | **1** | 1 | 1 |
| 4 | 16 | 3 | **2** | 2 | 1 |
| 5 | 63 | 4 | **3** | 3 | 1 |
| 6 | 318 | 6 | **5** | 5 | 1 |
| 7 | 2,045 | 9 | **8** | 8 | 1 |
| 8 | 16,999 | 13 | **12** | 12 | 1 |
| 9 | 183,231 | 19 | **18** | 18 | 1 |

In every row the single grid-but-not-fair object has `e = 1` and all `C(n,2)` pairs comparable (checked at n = 9: 36/36 comparable pairs) — **it is the chain**, and it is the only excess object. So desk A G3 / desk B FAIL-4 are **fixed and machine-confirmed to n = 9**, one level beyond round 1's `n = 6`. Bin gates re-checked: `lvl3..lvl11.bin` sizes reproduce `A000112(n)` exactly (5, 16, 63, 318, 2,045, 16,999, 183,231, 2,567,284, 46,749,427).

**Corollary I want on the record (editorial, not an error in a number):** with the fair clause in, the restated `z-tight` is *literally* `LEMMA-ATTEMPT` §2 conditions (i)–(iii) — grid+fair forces `3 \| e` and `e ≥ 3` and forbids an interior pair — so `z-tight ≡ global-tight` **on all posets**, not only "for towers with `v ≥ 1`" as §2.4(i) says. The FIX therefore did not just repair G3; it **erased the distinction that footnote 2.4(i) and §8(i) are built on**. Those two footnotes now describe a test that no longer exists. This is the root of finding E4 below.

---

## 3. §7 census table, every printed number recomputed (zero hand arithmetic)

| row | printed | recomputed from the named file | verdict |
|---|---|---|---|
| C1 | 435,063 star-pass | `w13-pt-9.starpass = 435063` | **PASS** |
| C1 | 52 naive | `naiveQ = 52` | **PASS** |
| C1 | 6,046,507 C-pairs | `pairs = 6046507` | **PASS** |
| C1 | `face_near_naive = face_far_naive = 0`, `ff_near_int = 0` | 0, 0, 0 | **PASS** |
| C1 | 998 near-integers, all non-interior | `ff_near = 998`, `ff_near_int = 0` | **PASS** |
| C1 | 10,636 far-integers = twins, none naive | `ff_far = ff_far_int = 10636`, `ff_far_int_naive = []` | **PASS** |
| C1 | `g_naive = {2: 52}` | only non-zero key `2.0 → 52` | **PASS** |
| C2 | 1,134,918 + 578,634 star-pass | head 1134918, tail 578634 | **PASS** |
| C2 | **22** naive (head 0 + tail 22) | head `naiveQ = 0`, tail `naiveQ = 22`; sum **22**. **No file under `shop4/data` carries `naiveQ = 42`** | **PASS** (B FAIL-2 repaired; `PTDRIFT` l.88 still prints "42 naive windows" — memo-side errata outstanding, see FIX 9) |
| C2 | 32.1M pairs | 23,848,784 + 8,299,402 = **32,148,186** | **PASS** |
| C2 | 0 faces | `face_near_naive = face_far_naive = 0` in both slices | **PASS** |
| C3 | 521,169 windows; 6,891,305 pairs; 80 naive | `windows`, `pairs`, `naiveQ` exact | **PASS** |
| C3 | `washed_nqt = 0`; `washed_all = 20` (all NON-naive, all `k = 1`) | `washed_nqt = 0`; 20 records; entry[8] = 1 in all 20, entry[9] = `False` in all 20 | **PASS** |
| C4 | 93,623 windows; 239,476 pairs; `Y1..Y5 = 0`; `washed = 0` | exact | **PASS** |
| C5 | 1,590 windows; 27 naive; `F1/F2/F5/F6/F7 = 0`; interior 0 | `k1_windows = 1590`, `naiveQ = 27`, all five lists empty, `interior = 0`. (`F3_fail`, `F4_fail` each carry 10 records — the `w14` l.81 N-form bookkeeping flags; not printed, not claimed zero) | **PASS** |
| C6 | 120,495,950 insertions; 39 = 26 pt + 13 chain2; 26/26 T1; `naive_nontower = 0`; 15.0M star-sieved | `stat.pairs = 120495950`; `shapes = {pt:26, chain2:13}`; `naive_Pinterior = 26`; `naive_nontower = 0`; `starpass_big 10,912,615 + starpass_anti2 4,049,657 = 14,962,272` | numbers **PASS**; **label fails** — this is the *mid* sweep, `SHAPELAW` §7.4: with desk-6b's head it is "combined 157,158,152 insertions", so "order-10 **complete** sweep" is wrong by 36.7 M (finding E3) |
| C7 | 40 = A000930(11)−1; accepted = A000112(11) | 40 arithmetic; `A000112(11) = 46,749,427` = rows/22 of `lvl11.bin` | **PASS** |
| C8 | 59; accepted = A000112(12); 6 logs, 46.7M parents | 59 arithmetic; `FENCE` l.117 "6 `n12-logs` sum to `parents=46 749 427`, `accepted=1 104 891 746`" | **PASS** |
| C9 | 87; 2,212 chunks + coverage repair | 87 arithmetic; `FENCE` l.118 "sum over all 2,212 chunk JSONs is 87" | **PASS** |
| C10 | 128; arXiv:2607.23926; 1,338,193,159,771 | 128 arithmetic; internal `exp6` face is desk B's; the arXiv item and the extremal-balance total are **not on this door** | **UNVERIFIABLE-AT-YOUR-DOOR** (unchanged from desk B; costs the paper nothing but the C10 row should say "external, not re-measured here") |
| W14 | 34+22 naive; 1,854; 12,520; 1,578; S1–S8 zero; `{(2,): 56}` | 34 & 22; 1,476+378 = 1,854; 10,145+2,375 = 12,520; 1,262+316 = 1,578; all eight fail lists empty; key `(2,)` with 34 + 22 count | **PASS** |
| §9 | 52/52 + 22/22 + 27/27 | 52, 22, 27 | **PASS** |
| §3 | 14,028 tower pairs | `gapB-tower-faces.tot = 14028` | **PASS** |

Every printed number in §7 reproduces; **one row label does not** (C6).

---

## 4. Remaining overclaims and dangling claims (ranked)

**NEW** = created by, or newly visible in, the 12-07 restatement (i.e. it contradicts the restated header on the same page, or no round-1 desk flagged it).

### NEW

**E1 — The theorem still calls itself "unconditional" (l.16).** `**Theorem 13 (Tower Theorem of the Rig; unconditional).**` The status line three paragraphs above retracts exactly that word and concedes case 3 is "NOT proved". A reader who quotes the theorem quotes the display, not the header. **Overclaim, one-word fix.**

**E2 — §4 and §9 still discharge 13.1b (l.44, l.64, l.130, l.132).** "the two counting lemmas, PROVED"; "Lemma 13.1b (… — PROVED, all n)"; "`ptMinCSingleton` (13.1b, proved §4 — census steps DISCHARGED)"; "The census-carried steps … are DISCHARGED by the §4 proofs". The memo the paper cites for the retraction (`w14` DISCLOSURE (iii)) says the opposite: 13.1b "reads **verified-at-depth** until the repair lands", and desk A's repair (the permutation-sum identity for `|S| = 1`) is "not executed at this desk". The 52/52 + 22/22 + 27/27 face is still doing the load. **Overclaim, same page.**

**E3 — §7 C6 mislabels the sweep volume (l.110).** 120,495,950 is the *middle* sweep (`SHAPELAW` §7.4: bases 380,000–2,567,284); the complete order-10 sweep is 157,158,152 insertions. "Complete sweep" overstates coverage by 36.7 M insertions. Desk B passed this row; at this door it is a label defect. **Overclaim (mild).**

**E4 — the `z`-rooted naming survived the definition that killed it (l.14, l.30, l.121).** The definition is now purely pair-value (`grid + fair`), which is *literally* the global test; §2.4(i) still says z-tight "is the grid test rooted at the peel's marked `z`" and still explains the chain's exclusion by "its `z` sits interior and forms a pair involving `z`" — a reason `WITNESS-STRUCTURE` correction #2 retracts and `FENCE` §5 contradicts ("excluded because `T = 1` / no incomparable pair, not because of `z`"). With the fair clause in the definition the footnote's rationale is not merely wrong, it is unnecessary. **False reason + stale definition, cited to a file that retracts it.**

**E5 — 13.1c's "PROVED, all n" does not carry its disclosure (l.74).** `w14` DISCLOSURE (ii) records a named residue in the transcribed 13.1c proof (an asserted counting step, `#{c-first} ≤ e(C)/2 − #{y-first}`), carried to depth by S6/S7 with the label standing "with the derivation gap disclosed". The paper prints the label, not the disclosure. (The §4 proof as printed takes a different route — `s ≡ 2` ⇒ position 2 — which is valid *given* 13.1b; so the honest label is "PROVED given 13.1b", which is exactly what the header says and the lemma does not.) **Label overclaim.**

### CARRIED (round 1 found them; the restatement left them)

**E6 — §3 header "All items PROVED, all n" (l.34)** is false for `GAPA` A5/K3 (`Assume (W) and IH`), `WASHOUT` Thm 3.1 (assumes **the Tower Theorem**), `WASHOUT` Thm 4.1 (assumes `Q` a tower), `GAPB`'s machine-14,028 corroboration, `SHAPELAW` (`|P| ≤ 10`), `R2CERT` (`|P| ≤ 10`). Desk A G4, unaddressed. This is the passage that makes the residue invisible.

**E7 — §6 case 3 is still closed (l.97)** with `∎`, citing `Thm 11.6` as "R2.anti2 closed, all-n lemmas" (its statement carries `|P| ≤ 10`) and "the pair-sieve dichotomy (Descent.sieve / **Thm 12.10**)". `Thm 12.10` is a margin-positivity lemma for an interior `C`-pair of a chain window (`CTDRIFT` l.50) and cannot assign a killer pair to a 2-antichain shape; `CTDRIFT` l.103's own sketch of this step says "SHAPELAW S6/S7 **census lines**". Desk A G1/G5, unaddressed — and now contradicted by the paper's own header.

**E8 — §9 "axiom list EMPTY" as fact (l.132)** for modules `Insertion, GapA, GapB, Descent, CT` that are **not on disk** in `data/lean-tower-1206/Tower/` (only `Main.lean`, `PT.lean`, uncompiled), one of which (`PT.lean` l.40) asserts the false identity `3N_Q = 2N_P + N_C`. Desk A G6, half-fixed (the "skeleton" sentence is now there; the fact-claim and the false comment are not).

### WEAK (bookkeeping, no verdict change)

- **W-a** §6 step 2 uses `k ≤ 2` from Thm 12.11, which is stated for `C ≠ ∅`; the `C = ∅` chain branch is killed by `SHAPELAW` L3(iii) + Prop 4.1, not by 12.11 (desk A W3).
- **W-b** §6 step 1 still cites "peel lemma, **Descent**"; `Prop 2` of `LEMMA-ATTEMPT` is what proves it, and `Descent` is a Lean module name, not a memo (desk A W7).
- **W-c** §3 files `GAPB` Thm 3.1 and `BI` §2 under "(⇐)" although both are (⇒)-side, and `BI`'s `B-I` is itself unproved (`GAPB` l.232 "Gap B ⟺ Lemma I") (desk A W9 + item 7).
- **W-d** §1 l.14 cites "**Def. 2.3**"; §2.3 is "Window machinery". z-tight is defined in §1/§2.2 and there is no Def. 2.3 — a dangling internal reference created by the FIX paragraph.
- **W-e** §8(iv) "μ-orientation law" remains a convention stated as a law (desk A W6).
- **W-f** the status line's chain-window parenthetical (`|D| ≥ 3` … `k≥3` EMPTY) describes an empty set as a proved case; it should read "`k ≤ 2` all n, `k = 2` equal-thirds, `k = 1` = point window".

---

## 5. FIX list that must land before publication

1. **l.16:** delete "unconditional" from Theorem 13's display and state the finite-range form *in the theorem*, not only in the header: "…if and only if…; consequently for every `Q` whose minimal-cut window is `∅`, a point, or a chain, for every `|P| ≤ 10`, and for all `n ≤ 14`; the general case is the residue R2."
2. **l.34:** replace the header with four labels — *proved unconditionally* (Thm A, Prop 1, Prop 2, Thm 12.11b, 12.12(ii), 13.1a, 13.2) / *proved conditionally on `(W)` and `IH`* (GAPA A5, K3, WASHOUT 3.1) / *proved given 13.1b* (13.1c, 13.3) / *verified to depth* (S8, R2CERT 11.6, 13.1b).
3. **l.97:** delete the `∎` and the `Thm 12.10` / "Descent.sieve" citation; write "case 3 is the residue R2 (SHAPELAW l.10, `axiom R2`), verified to `|P| ≤ 10` / order ≤ 12 — open."
4. **l.44/64/130/132:** label 13.1b "verified at depth, proof gap in step 4(d) (desk A; permutation-sum repair not executed)"; delete "census steps DISCHARGED".
5. **l.30/121:** delete the `z`-local reason; write "the chain is excluded by the definition (no pair at a third)". Delete the claim that z-tight is "rooted at the mark"; if the attribution convention is wanted, say it is a *counting* convention, not a test.
6. **l.110:** "order-10 middle sweep, 120,495,950 insertions (with desk-6b's head: 157,158,152 = 100 % of bases)".
7. **l.132:** "transcription only; not compiled; `Main.lean`/`PT.lean` present, the desk-11/12 modules not on disk; `PT.lean` l.40 carries a known-false `3N_Q` bookkeeping comment."
8. **l.14:** strike "Def. 2.3"; cite §1/§2.2. **l.74:** "PROVED given 13.1b". **W-a/W-b** as above.
9. **Memo-side (not the paper's text, but its provenance):** `PTDRIFT` l.88 still prints "42 naive windows"; it needs an ERRATA 12-07 row to 22, since the paper's C2 FIX note points there.

---

## 6. Final verdict

**Publishable-as-honest: NO — as printed.** Not because the mathematics is wrong (the surviving content is real: (⇐) all n and machine-confirmed on 128/188/276 towers; the count law correct at every n; the chain exclusion now in the definition and confirmed exhaustively to n = 9; the whole census face — I reproduce every printed §7 number — and the point-window branch modulo a disclosed gap). It fails on honesty-by-presentation: **the paper retracts its central quantifier in the header and re-asserts it throughout the body**, closing the one open case with `∎` and a citation to a lemma that cannot carry it.

With FIX 1–8 the paper becomes publishable as what it actually is: *"z-tight ⟺ tower for all `n`, for all windows `∅`/point/chain, for every `|P| ≤ 10`, and for all `n ≤ 14`; the general shape law is the named residue R2."* That is a strong finite theorem with a clean open residue, and the restated header already says so — the body is the only thing left to move.

**Publishability after named fixes: YES** (finite-range form). **Overclaims standing in the restated text: 5 new (E1–E5), 3 carried (E6–E8)**, plus 6 WEAK items and 2 dangling references (`Def. 2.3`; `Descent`).

*Artifacts: `scratch/deskE_towers.py`, `scratch/deskE_bins.py`, `scratch/deskE_n9.py` (doors 1796660700–1796661237). Inputs read: `data/fence-1206/lvl3..11.bin`; `data/tower-lemma-1206/{w13-pt-9,w13-pt-10-head,w13-pt-10-tail,w12-reg2-9,w12-ct-85,w13-ct-8,w7-lean10-mid,w14-pos1-8,w14-pos1-9,census15-scratch-1207,gapB-tower-faces}.json`; memos `TOWER-SHAPELAW`, `TOWER-WASHOUT`, `TOWER-GAPA`, `TOWER-R2CERT`, `TOWER-CTDRIFT`, `TOWER-PTDRIFT`, `TOWER-LEMMA-ATTEMPT`, `FENCE-BASECASES`, `WITNESS-STRUCTURE-1205`, `data/tower-lemma-1206/w14-LEMMA-PROOFS-20261207.md`; `data/lean-tower-1206/Tower/{PT,Main}.lean`. No CORPUS/ledger edits, no git.*