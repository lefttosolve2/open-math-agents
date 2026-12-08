# TOWER-ADVERSARIAL-A — adversarial desk A audit of `TOWER-PAPER-20261206`

**Desk:** adversarial desk A (independent, 2026-12-07). **Target:** `canon/doctrine/TOWER-PAPER-20261206.md` (138 lines, §1–§10) + the 14-memo chain + `data/tower-lemma-1206/w14-LEMMA-PROOFS-20261207.md`.
**Method:** every claim in the paper was traced to the memo step that is supposed to prove it; verdict per claim SOLID / GAP / WEAK. No claim was accepted on the strength of a census unless the paper itself restricts its quantifier to the census range. All arithmetic in this memo is machine-printed by `data/tower-lemma-1206/w14A_audit.py` (door `1796658034`, output `w14A-audit-OUTPUT.txt`); nothing is hand-computed.
**Scope of my own machine work:** A1 count law; A2 exhaustive labelled-poset census n = 3..6 under both the paper's §1 definition and the rig definition (`FENCE-BASECASES` §1.1); A3 the §4 step-4(d) inference. I did **not** re-run the shop rigs (`w13_pt.py`, `w12_*`, `w7_*`); their faces are taken as reported and cross-read against `FENCE-BASECASES`.

---

## 0. Verdict in one line

**Load-bearing hole.** The (⇐) direction is a complete proof. The (⇒) direction is a complete proof for windows `D ∈ {∅, point, chain2}` and, thanks to `Thm 12.11b`, for every chain window; it is **not proved at all** for windows containing an incomparable pair (`D` a 2-antichain or a mixed shape) — which is exactly the case that also swallows every `|Min(Q)| ≥ 3` configuration. For that case the paper cites a theorem whose statement carries `|P| ≤ 10`, and the memo that owns the case (`TOWER-SHAPELAW`) states its own status as `PROVED-PARTIAL — named residue R2` with a Lean `axiom R2`. Separately, the theorem as *printed* is false because §1's definition of z-tight omits the endpoint requirement that the rig actually computes.

---

## 1. Per-claim verdict table

Legend: **S** = SOLID (argument complete for the stated quantifier), **G** = GAP (a step is missing or invalid), **W** = WEAK (handwave, mis-citation, or machine evidence doing work a proof claims to do).

| # | paper claim (location) | traced proof step | verdict | note |
|---|---|---|---|---|
| 1 | §2.1 `V₃` has `e = 3`, pairs `1/3, 2/3, 1` | direct enumeration | **S** | three extensions, immediate |
| 2 | §1/§2.2 z-tight = "every pair value in `{0,1/3,2/3,1}`" | none (definition) | **G** | omits the rig's `T ≥ 3`, `3 \| T`, and "≥ 1 pair at `1/3`/`2/3`"; the chain passes it — see G3 |
| 3 | §2.4(i) chain "excluded … its `z` sits interior … WITNESS-STRUCTURE §head" | `WITNESS-STRUCTURE-1205.md` | **W** | that doc's correction #2 retracts the z-local reading: "the rig's tight test is a GLOBAL pair test … no semantic z-local law". Conclusion right, reason wrong |
| 4 | §3 Thm A (`e = 3^v`, all pairs on grid, tight) | `TOWER-LEMMA-ATTEMPT` §2 (l. 75–79) | **S** | ordinal-sum bijection + per-block values; my A2 confirms the block values |
| 5 | §3 Prop 1 (factor locality) | `LEMMA-ATTEMPT` §3 (l. 93–102) | **S** | `LE(Q) ≅ LE(Q₁)×LE(Q₂)`, pair order unchanged |
| 6 | §3 GAPB Thm 3.1 (two-minima normal form) | `TOWER-GAPB` §3.1–3.3 (l. 122–207) | **S** | general argument (first-block table + `ρ` enumeration + prefix-spread); the `14 028` pairs are corroboration, not the proof. One miscitation in §3.3 → W2 |
| 7 | §3 BI §2 ("fiber identities behind B-I ≡ Gap B") | `TOWER-BI` §3.2–3.4 | **W** | the identities are proved, but `B-I` itself is *not*: `GAPB` l. 232 states "Gap B ⟺ Lemma I", and §5 of GAPB is evidence, not proof. The paper's phrasing does not claim otherwise, but the block header does |
| 8 | §3 GAP-A/K6 → (W) ("both reduced to (W)") | `GAPA` Thm A5 (l. 110), Thm K3 (l. 170) | **S** as reductions | both theorems are explicitly `Assume (W) and IH`; the *reduction* is proved. The block label "PROVED, all n" is false → G4 |
| 9 | §3 WASHOUT Thm 3.1 (`(W) ⟺ every naive-tight poset is a tower`) | `WASHOUT` l. 174–186 | **S** as equivalence | but the theorem **assumes the Tower Theorem** as a hypothesis (l. 174); the paper never says so → W (presentation) |
| 10 | §3 WASHOUT Thm 4.1 ("wash-outs are exactly `V₃`-chain-bottom deletions") | `WASHOUT` l. 226–239 | **S** as conditional | hypothesis is "suppose `Q` is a tower"; it is a structure theorem about towers, not a step of the induction |
| 11 | §3 FORWARD Thm 3.4/3.5 (singleton branch, all n) | `WASHOUT-FORWARD` l. 115–137 | **S** (spot-read) | gap-enumeration `e = g·e(R)`, `t = e/μ`, `p = 1/g` package; I did not re-derive it, the statements are internally consistent with `Thm 12.11c` |
| 12 | §3 SHAPELAW S1–S8 (`D ∈ {∅,pt,chain2}`) | `SHAPELAW` §0, §3–§5 | **G** | memo's own status line (l. 10): "PROVED-PARTIAL — named residue R2"; l. 171: "(W) = R2 exactly"; Lean l. 182: `axiom R2`. Only chain windows and the anti2 corner are all-n → G1 |
| 13 | §3 R2CERT Thm 11.6 ("R2.anti2 closed, all-n lemmas") | `R2CERT` l. 58 | **G** | statement itself: `|P| ≤ 10 (exhaustive to 9, sliced at 10)`; l. 62 "census-clean `|P| ≤ 10`". Cited as all-n → G1/G4 |
| 14 | §3 CT chain 12.1–12.12 | `TOWER-CT`, `TOWER-CTDRIFT` §1–§4 | **S** | 12.8 weighted-average, 12.9 term-split, 12.11 two-point pigeonhole, 12.12(ii) `pos₁ ≡ 1` ordinal-sum argument are short complete proofs. 12.11 is stated for `C ≠ ∅` → W3 |
| 15 | §3 PTDRIFT 13.1a, 13.2, 13.3 (conditional on b/c) | `PTDRIFT` §3–§4, w14 §1, §4 | **S** given 13.1b/c | 13.1a is a clean two-line count; 13.2 is Prop 1 twice; 13.3's arithmetic is correct (`near ⇒ λ = 1/4`, `far ⇒ λ = 1/2` interior) |
| 16 | §3 header "All items PROVED, all n" | — | **G** | it is not true of items 8, 9, 10, 12, 13 → G4 |
| 17 | §4 setting `e = 2eC`, `μ = 3eC`, mean `pos₁ = 2` | `Thm 12.11c` + `12.11a` | **S** | quantization proof is complete (12.11(c): `inc₁ = μ−e ≤ e` forces `e = 2μ/3`) |
| 18 | §4 T3/T4/T5 toolkit | w14 §1 l. 26–39 | **S** | T4 is a genuine bijection count; T5 is the opening decomposition. T4's complement line is correct |
| 19 | §4 13.1a (`x`-pairs at `1/2 → 2/3, 1/3`) | w14 Step 1, l. 45–46 | **S** | `N_P ≥ eC`, `> eC ⇒ λ_Q > 2/3` off-grid, `< 1` from `N_P(m,x) ≥ 1` |
| 20 | §4 13.1b Step 1–3 | w14 l. 45–52 | **S** | `(‡m)` sieve collapse, existence of `y`, exclusion of a second x-incomparable minimum are each correct |
| 21 | §4 13.1b Step 4(a)(b) | w14 l. 55–57 | **S** | `N_P(m',x) = 0` from `(‡y)`; `(‣)` from the cone value and T4 is a valid sum-of-nonnegatives argument |
| 22 | §4 13.1b Step 4(c) ("`m'` isolated in `C∖{y}`") | w14 l. 58–59 | **G** | see G2: the `m' < c` exclusion is stated with an inequality that is false in the case it is used, and "off-grid" is asserted against a grid that contains `3eC` |
| 23 | §4 13.1b Step 4(d) ("mean `3/2` ⇒ `pos ∈ {1,2}`") | w14 l. 61 | **W** | the inference is invalid as stated (A3: a mean-`3/2` law can carry a `3`); conclusion `|S| = 1` is true by the permutation-sum identity (A3) |
| 24 | §4 13.1b Step 5 (uniform `s ≡ 2`) | w14 l. 65 | **S** | `A = ∅` because `x ⊥ y` forbids `s = 1` on `B_y`; then `Σ s = 2eC`, `s ≥ 2` ⇒ `s ≡ 2` |
| 25 | §4 13.1c (tail law) | w14 §3 l. 71–76 | **S** | `s ≡ 2`, `y·c'·…` legal, `c'` at position 2 ⇒ `c' ∈ ↑x`; transitivity |
| 26 | §4 T1-form (`P = {x⊥y} ⊕ R'`, `Q = V₃ ⊕ R'`) | w14 l. 77 | **S** | `z < C`, `z ⊥ x`, `x ⊥ y`, `x < R'`, `y < R'` |
| 27 | §5 13.3 face exclusion | `PTDRIFT` §4, w14 §4 | **S** given 13.1b | arithmetic verified above; note it is **not needed** by §6 (locality + naive-tightness already closes `k = 1`) |
| 28 | §6 (⇐) + count | Thm A + compositions | **S** except the count formula's parenthetical | `#towers = Σ_{k≥0}` ✓; §1's `(Σ_{k≥1}) − 1` is off by one → W5 |
| 29 | §6 (⇒) step 1 (`D = ∅`) | Prop 2 | **S** | cites "peel lemma, Descent" — no such memo in the chain; Prop 2 covers it → W7 |
| 30 | §6 (⇒) step 2 (`D` chain, `k ≤ 2`) | Thm 12.11b, 12.12(ii), 13.1b/c | **S** | `k = 2` ordinal sum + IH; `k = 1` T1-form + 13.2 + IH. `k ≤ 2` inherits `C ≠ ∅` → W3 |
| 31 | §6 (⇒) step 3 (`D` 2-antichain / mixed) | "Thm 11.6 + SHAPELAW S6/S7 + pair-sieve dichotomy" | **G** | the load-bearing hole, G1; the "pair-sieve dichotomy" citation is `Thm 12.10`, a CT-drift margin lemma → G5 |
| 32 | §6 corollary (count law) | step 3 | **G** | conditional on G1 |
| 33 | §7 C1–C10 census table | rig outputs | **S** as support | C7/C8/C9 values equal `A000930(n)−1` (A1); C10 is external and does not close the all-n claim |
| 34 | §8(iv) μ-orientation law | none | **W** | asserted convention, no proof; harmless but stated as a law |
| 35 | §9 Lean "axiom list EMPTY; 0 axioms, 0 sorries" | `data/lean-tower-1206/Tower/` | **G** | same paragraph says "transcription skeletons (Mathlib imports approximate; not compiled at this desk)" → G6 |

---

## 2. GAPs ranked by severity

### G1 — §6 (⇒) case 3 has no all-n argument. **Load-bearing.**

The paper's induction is: pick a minimal `z`-cut `Q = P + z`, `C = ↑z∖{z}`, `D = P∖C`; if `Q` is naive-tight then `D` must be `∅`, a point, or a 2-chain. Case `D = ∅` is Prop 2; case `D` a chain is `Thm 12.11b` (all n, `k ≤ 2`). Case 3 is everything else.

For case 3 the paper writes (l. 99): "Thm 11.6 (R2.anti2 closed, all-n lemmas) and SHAPELAW S6/S7 … The pair-sieve dichotomy (Descent.sieve / Thm 12.10 in the (BP)-domain) then assigns a killer pair to every non-tower shape — contradiction with naive-tightness." Three problems:

1. **The cited theorem is census-bounded.** `R2CERT` l. 58 states Thm 11.6 verbatim with "`|P| ≤ 10` (exhaustive to 9, sliced at 10)". It cannot be used at `n = 40`. `SHAPELAW` S8 is a 120,495,950-insertion sweep over order-10 bases; `SHAPELAW` l. 197 says exactly what it buys: "zero counterexamples for all `|P| ≤ 10` exhaustively and all naive-tight posets of order ≤ 12".
2. **The owning memo disowns the claim.** `SHAPELAW` l. 10: "**Status (live): PROVED-PARTIAL — named residue R2 (pair-level, general n)**". l. 171: "`(W)` = R2 exactly". l. 182: `axiom R2 : PairSieveRigidity -- … [= the sorry]`. `FENCE-BASECASES` l. 170–185 says it in one line: "**Single gap: the crux lemma** — a tight poset that is ordinal-sum-indecomposable has at most 3 elements (and is V₃) … **UNPROVED:** the crux lemma, hence the all-n statement."
3. **Case 3 is not a corner — it is the whole hard direction.** Every minimum of `Q` other than `z` lies in `D` (if `m ∈ C` then `z < m`, so `m` is not minimal). Minima are pairwise incomparable, so `|Min(Q)| ≥ 3` forces `D` to contain a 2-antichain, i.e. forces case 3. Hence the entire Gap A/Gap C content — which the paper lists as "PROVED, all n" via `GAPA` A5 — is, in the final induction, discharged only if case 3 is. `GAPA` A5 is a *reduction*: it assumes `(W)` (l. 110). `WASHOUT` Thm 3.1 turns `(W)` into "all naive-tight posets are towers" only by *assuming the Tower Theorem* (l. 174). So the chain closes on itself at exactly case 3: theorem ⟺ `(W)` ⟺ R2, and R2 is unproved.

What survives: naive-tight posets of order ≤ 11 exhaustively, 12 and 13 by complete census (`FENCE-BASECASES` §2.3 table), 14 by the external census, and every window with `|P| ≤ 10`. That is a strong finite theorem. It is not the printed theorem.

### G2 — §4 13.1b Step 4(c)/(d): the step that was supposed to end the census reliance is not a proof. **High.**

The paper's status paragraph (l. 5) rests on desk 14 having "proved in §4" the two lemmas that desk 13 carried by census, `ptMinCSingleton` and `ptTailLaw`. `ptTailLaw` (13.1c) is fine *given* 13.1b. 13.1b is not.

- **Step 4(c) as written is wrong in the case it is used.** The text: "If `m' < c` in the poset, `N_C(m',c) = eC` and `W(m',c) = eC − #(L[1]=m' class with c after… )` gives `2N_C + W ≥ 2eC + 1 > 2eC` — off-grid: **`m' < c` is impossible for every c.**" But if `m' < c` in the poset then `m' < c` in *every* extension, so `W(m',c) = Σ_{B_y}(s−1)·1 = eC` by the Step-5 budget, and `2N_C + W = 3eC = μ`, i.e. `λ_Q(m',c) = 1` — squarely on the grid, not off it. The inequality and the word "off-grid" contradict the grid `{0, eC, 2eC, 3eC}` that the same paragraph uses two sentences earlier. So the isolation of `m'` in `C∖{y}` has **no valid derivation in the text**, and with `m' < c` permitted the whole downstream ladder (`N_C = eC/2`, the mean-position condition, `|S| = 1`, `eC = 2`, the final `e = 3 ≠ 4` contradiction) loses its premise.
- **Step 4(d)'s stated inference is invalid.** "mean `pos = 3/2` for every `c ∈ S` requires `pos(c) ∈ {1,2}` for all `c` and all extensions." A3 prints the counterexample: a law on `{1,3}` with weights `3/4, 1/4` has mean exactly `3/2` and takes the value `3`. The *conclusion* `|S| = 1` is nonetheless true, by a different and shorter argument: in every extension the `N = |C∖{y}|` positions are a permutation of `1..N`, so `Σ_c mean(c) = N(N+1)/2`; if every `mean(c) = 3/2` then `3N/2 = N(N+1)/2`, `N = 2`, `|S| = 1` (A3 prints the identity for `N = 2..6`). A one-line repair — but the paper does not contain it, and the sentence it does contain is false.

Consequence: the claim "the census-carried steps of desk 13 are DISCHARGED by the §4 proofs" (l. 134) is not earned. The machine face (52/52 at `|P| ≤ 9`, 42/42 at the order-10 slices, 27/27 family) is still carrying 13.1b. This is a GAP, not a WEAK, because the missing piece is exactly the step that the paper's headline status depends on.

### G3 — Theorem 13 is false under §1's own definition. **High (statement-level, one-line fix).**

§1 l. 14–16 defines z-tight as "every pair value lies in the grid `{0, 1/3, 2/3, 1}`". Under that definition the `n`-chain is z-tight: all its pairs are `0` or `1`. It is a tower, but a tower with no `V₃` block, so the "if and only if" of Theorem 13 fails at every `n ≥ 1`, and the count `#z-tight(n) = A000930(n) − 1` fails by exactly one.

This is not a hypothetical: A2 (my own exhaustive census, classes not labels, `n = 3..6`) prints `grid-only classes = 2, 3, 4, 6` under §1's definition against `rig classes = 1, 2, 3, 5`, and in each case the single extra class is the complete comparability poset (`n_rel = C(n,2)`, `e = 1`, no pair at a third). So `A000930(n)` under §1's definition, `A000930(n) − 1` under the rig's.

The rig's actual test is printed in `FENCE-BASECASES` §1.1 (l. 26–33): `T ≥ 3`, `T % 3 == 0`, no `3N` strictly inside `(T, 2T)`, and **at least one** pair with `3N ∈ {T, 2T}`. §2.4(i) of the paper knows this ("the 13-chain is excluded … by the census convention") but buries the fix in a footnote and then justifies it with a z-local story that `WITNESS-STRUCTURE` correction #2 retracts. The definition must carry conditions (i) and (iii) in §1, not a footnote; until it does, the paper's central statement is false as written and the count is off by one at every `n`.

Note the theorem itself is *not* in doubt here — my A2 census reproduces `1, 2, 3, 5` for `n = 3..6`, matching `A000930(n) − 1` and matching `FENCE-BASECASES` §2.3. The defect is purely definitional, but it is the kind that a referee finds in the first paragraph.

### G4 — §3's header "All items PROVED, all n" is false for five of its items. **Medium.**

Under that header the paper lists: `GAPA` A5 and K3 (both `Assume (W) and IH`), `WASHOUT` Thm 3.1 (assumes the Tower Theorem), `WASHOUT` Thm 4.1 (assumes `Q` is a tower), `GAPB` Thm 3.1 annotated "machine 14,028 tower pairs `|R| ≤ 14`", `SHAPELAW` S8 "machine-sealed at `|P| ≤ 10`", `R2CERT` Thm 11.6 (`|P| ≤ 10`), Thm 11.7 (one named family only). Conditional theorems are fine; calling them "PROVED, all n" inside a document whose status line says "unconditional, all n, 0 axioms, 0 census-carrying steps" is the scope slip that makes G1 hard to see. The header should read: proved unconditionally / proved conditionally on `(W)` / verified to depth `d`.

### G5 — §6 step 3's "pair-sieve dichotomy (Thm 12.10)" does not exist as cited. **Medium.**

`Thm 12.10` (`TOWER-CTDRIFT` l. 50) is: if `(BP)` holds for a pair and `1/3 < λ_P < 2/3`, then `m₁ ≥ 3N_P − e ≥ 1` and `m₂ ≥ 2e − 3N_P ≥ 1`. That is a *margin positivity* statement about an interior `C`-pair of a chain window. It says nothing about assigning a killer pair to a non-tower window shape, and it has no hypothesis that could apply to a 2-antichain window (`(BP)` is a statement about the peel sequence `λ_r` of a chain window). The paper uses it as the engine of case 3; it is not one. `SHAPELAW` §5's "induction skeleton" is where that engine was supposed to be built, and it is labelled a skeleton.

### G6 — §9's "axiom list EMPTY; target 0 axioms, 0 sorries" is not a verification record. **Medium.**

The same paragraph says the files are "transcription skeletons (Mathlib imports approximate; not compiled at this desk)". An uncompiled skeleton has no axiom list to be empty. Worse, the transcription carries a false identity in a comment: `PTDRIFT` §8's Lean block (l. 121) says the face closure uses "the washout identities `3N_Q = 2N_P + N_C` from weightAvg at k=1" — that N-form is exactly the one `w14` §4 (l. 81) and the paper §4 (l. 84) declare FALSE (`N_Q = N_P + N_C` is the true identity; the factor-2 error is the `L5/F4` flag). A skeleton whose comments assert a false identity cannot support "0 axioms". The `Lean` line should read: transcription, not checked, contains at least one false bookkeeping comment.

---

## 3. WEAK items (no verdict change, listed for the fix list)

- **W1** §4 13.1b Step 4(c)'s parenthetical is self-interrupting and unreadable as written ("whenever `m' <_L c` fails for half the class"); even after G2 is repaired the sentence must be rewritten from the definitions of `W(m',c)` and `B_y`.
- **W2** `GAPB` §3.3 (l. 199) cites "the argument of Proposition 8 (tower memo)" for "the multiset `{q_w}` of a tower has consecutive gaps at most `4/3`". `LEMMA-ATTEMPT` Prop 8 (l. 234) states an *existence* result (some `r` with `(m−4)/3 < q_r < (2m−2)/3`), not a gap-spacing result. The spacing claim is plausible (block sizes 1 and 3, within-block averages spaced by `1/3`) but it is cited, not proved. Also `O_j ∈ {2,3,4}` is closed by "checked exhaustively over all compositions … no exception" — a finite check that is legitimate but is not exhibited in the memo.
- **W3** `Thm 12.11` is stated for `C = P∖D ≠ ∅`; §6 step 2 uses `k ≤ 2` without noting the `C = ∅` branch, where `Q = {z} ⊔ P` and the chain case is killed by `SHAPELAW` L3(iii) (`σ(x_j) = (j−1)/(n+1)`) plus Prop 4.1, not by 12.11. True, but the citation as written does not cover it.
- **W4** §2.4(i) and §1's footnote justify the chain's exclusion with a z-local reading that `WITNESS-STRUCTURE` correction #2 explicitly retracts ("the z-position census is attribution noise … no semantic z-local law").
- **W5** §1 l. 20 prints `A000930(n) − 1 = (Σ_{k≥1} C(n−2k,k)) − 1`. A1 prints both sides for `n = 3..14`: `Σ_{k≥1}` already equals `A000930(n) − 1` (`1,2,3,5,8,12,18,27,40,59,87,128`), so the extra `− 1` makes the display false at every `n` (`0,1,2,3,5,…,127`). §6 l. 93 has it right (`Σ_k`, `k ≥ 0`, `= A000930(n)`), so this is a display error, not a counting error.
- **W6** §8(iv) "μ-orientation law" is a convention stated as a law, with no proof and no use in the argument.
- **W7** §6 step 1 cites "peel lemma, **Descent**". There is no `TOWER-DESCENT` memo in `canon/doctrine` and none in the paper's own memo list (l. 7). Prop 2 of `LEMMA-ATTEMPT` proves the needed statement, so the citation should be Prop 2.
- **W8** §4 l. 84 correctly flags the false N-form `N_P = N_C` (`L5/F4`) but not the sibling false N-form `3N_Q = 2N_P + N_C` (`F3`), which is the one that survives into `PTDRIFT` §8's Lean text.
- **W9** §3 files `GAPB` Thm 3.1 and `BI` §2 under the "**(⇐) direction**" bullet. Both are (⇒)-side: Thm 3.1 is consumed in the two-minima branch of the induction (`R` a tower ⇒ `Q = V₃ ⊕ (R−c)`), and `B-I` is an inheritance statement about deleting the two minima. The (⇐) bullet should contain only Thm A and Prop 1, plus the count.

---

## 4. What the chain does establish (so the memo is not only negative)

1. **(⇐) is a theorem, for all n.** Thm A is a complete proof; the count of towers is the composition count; my A2 census reproduces the tower values at `n = 3..6` and `FENCE-BASECASES` §2.3 reproduces `1,2,3,5,8,12` at `n = 3..8`.
2. **`k ≥ 3` chain windows do not exist in a naive-tight residue, for all n.** `Thm 12.11b` is a two-line pigeonhole on a strictly increasing sequence in a two-point set. This is the strongest all-n result in the chain and it is genuinely proved.
3. **`k = 2` chain windows are zero-drift ordinal sums, all n.** `Thm 12.12(ii)`'s `pos₁ ≡ 1` argument is complete.
4. **`k = 1` point windows reduce to `V₃ ⊕ R'` — modulo G2.** 13.1a is complete; 13.1c is complete given 13.1b; 13.2 and 13.3 are complete given the T1-form.
5. **The face exclusion (13.3) is not needed.** §6's `k = 1` case closes with locality plus naive-tightness alone: `λ_P = λ_Q` on `R'`-pairs, so an interior `R'`-pair would be an interior `Q`-pair. The paper presents 13.3 as "the induction's terminal Diophantine branch" (l. 98); it is a consistency check on the CT-drift lane, not a load-bearing step. The dependency graph in §3/§9 overstates what the proof uses — worth fixing because it makes the audit harder than it needs to be.
6. **The finite faces are solid.** `n = 3..11` exhaustive in-code, `n = 12` (59, full parent coverage) and `n = 13` (87, coverage-repaired) by complete census, `n = 14` (128) externally; every window with `|P| ≤ 10` exhaustively. All counts equal `A000930(n) − 1` (A1).

---

## 5. Ranked fix list (if the paper is to be published)

1. **Restate the theorem at its proved quantifier**, or prove case 3. The honest options are: (a) "Theorem. For all `n`, every naive-tight poset whose minimal-cut window is `∅`, a point, or a chain of length ≤ 2 is a tower; consequently the classification holds for `n ≤ 14` and for every window with `|P| ≤ 10`; the general case is the residue R2." or (b) keep "all n" and prove R2 — which the chain has not done.
2. **Move the rig test into §1**: `T ≥ 3`, `3 | T`, no pair strictly inside `(1/3, 2/3)`, at least one pair at `1/3` or `2/3`. Delete the footnote patch. State the chain's exclusion as "no pair at a third", not as a z-position fact.
3. **Repair 13.1b Step 4**: either derive the `m' < c` exclusion correctly (the `3eC` case must be addressed, not waved off as off-grid) or replace 4(c)/(d) with the permutation-sum argument for `|S| = 1` and a correct budget for the remaining case. Until then, label 13.1b "verified at depth, not proved".
4. **Re-label §3** item by item: unconditional / conditional on `(W)` / verified to depth. Delete "0 census-carrying steps" or restrict it to the `D ∈ {∅, pt, chain2}` branch.
5. **Delete the `Thm 12.10` citation in §6 step 3** and say plainly that case 3 is open.
6. **Downgrade §9** to "transcription skeleton, not compiled"; remove the false `3N_Q` comment.
7. W2–W8 as bookkeeping.

---

## 6. Final verdict

**LOAD-BEARING HOLE** (for the paper as printed: "THEOREM — unconditional, all n, 0 axioms, 0 census-carrying steps").

- The (⇐) half, the chain-window half of (⇒), and the point-window half of (⇒) modulo G2 are real mathematics and would survive review.
- The (⇒) half for windows containing an incomparable pair is not proved, is only verified to `|P| ≤ 10` / order ≤ 12, and the file that owns it says so in its own status line (`SHAPELAW` l. 10, l. 171, l. 182) while the paper says the opposite.
- The theorem is additionally false as *stated*, independent of G1, because §1's definition does not exclude the chain (G3, machine-verified by A2 at `n = 3..6`).
- With fixes 1–6 the paper becomes **publishable with named fixes** in the finite-range form ("classification for `n ≤ 14`, all-n modulo the named residue R2, all-n for chain windows and for `n ≤ 12`"). As printed — all-n, unconditional, zero axioms — it is not publishable, and the gap is not cosmetic: it is the case that also contains every `|M| ≥ 3` configuration.

*Audit artifacts: `data/tower-lemma-1206/w14A_audit.py` (door `1796658034`), `w14A-audit-OUTPUT.txt`. No CORPUS/ledger edits, no git.*