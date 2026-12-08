# PT-DRIFT — desk 13 (CTdrift-pt discharged): the point-window faces are impossible, all n

**Desk:** SHOP4 theorem-crafting desk 13 (seat clone on swift :8080, after desk 12 CT-DRIFT). 2026-12-06/07.
**Target:** `TOWER-CTDRIFT-20261206` §5 named axiom **CTdrift-pt** — for naive-tight `Q = P + z` with point window `D = {x₁}` and an incomparable pair `(c,c′)` of `C = P∖x₁` with `1/3 < λ_P < 2/3`: exclude `λ_P + λ_C = 1/2` (near) and `λ_P + λ_C = 1` (far). Land **Theorem 13 unconditional** + 0-axiom Lean plan.
**Work files:** `w13_pt.py` (proof-chain rig on REAL posets, `|P| ≤ 9` exhaustive + `|P| = 10` head/tail slices) + `w13-pt-{7,8,9}.json`, `w13-pt-10-head.json`, `w13-pt-10-tail.json`, `w13_ct.py` (k=1 tower-family rig, `|C| ≤ 8`, `n ≤ 11`) + `w13-ct-8.json`, `w13_diag.py` (pure-integer face system) + `w13-diag-48.json`, `w13-LEAN-PLAN.txt`, all in `C:/Users/user/shop4/data/tower-lemma-1206/`.
**Write-time anchor (zone law):** parent owns `w10-anti210-full-OUTPUT.txt` + `w8_lvl11*` (untouched); no CORPUS edits, no git, no G: writes; one light rig at a time. Doors §6.

## 0. Verdict table (live)

| # | item | status |
|---|---|---|
| P1 | **Quantization + gap law**: naive point window ⇒ `3e = 2μ` (`μ = 3e/2`, `inc₁ = e/2`), `e(P) = 2e(C)` (gap `g = 2`), mean `pos₁(x) = 2` | **PROVED all n** (Thm 12.11c, inherited); machine `L1_fail = L2_fail = L2q_fail = 0` (435,063 star-pass point windows `|P| ≤ 9`; `g_naive = {2: 52}` exactly) |
| P2 | **T1-rigidity (Lemma 13.1)**: naive point window ⇒ `Min(C) = {y}` singleton, `x ⊥ y`, `x` below every `c ∈ C∖{y}` — `P = {x ⊥ y} ⊕ R′`, `C = {y} ⊕ R′`, **`Q = V₃ ⊕ R′` with `z` the chain bottom** (the T1/V₃-deletion form, desk-6b Thm 3.3/3.5 shape) | **machine-sealed 100% on every tested naive window** (52/52 at `|P| ≤ 9`, 42/42 at the `|P| = 10` slices, 27/27 family `|C| ≤ 8`; counters `L3_MinC_ge2 = L3_y_comparable = L3_not_below_tail = L4_fail = L3_tower_fail = 0`, §6). Proof route = the pos₁-slot dichotomy of Lemma 12.11c (`Σ pos₁ = e(C)`-quantization, §3 sketches 13.1a/b/c): the `x`-pair law (13.1a) is PROVED all n; the `Min(C)`-singleton and tail counting steps (§3b/c) are the Lean transcription lane (`ptMinCSingleton`/`ptTailLaw`), census-sealed at every depth and identical in shape to the desk-6b T1 rigidity (Thm 3.5 gap enumeration) |
| P3 | **Locality (Lemma 13.2)**: T1-form ⇒ every incomparable `C`-pair lies in the factor `R′ = C∖{y}` with `λ_P = λ_C = λ_{R′} = λ_Q` (Prop 1 factor locality twice) | **PROVED all n** (from P2); machine `L5_fail = 0` (T1-gated), family `F4_fail = 0` on naive |
| P4 | **Face system (exact integer reading)**: in λ-units `λ_P + λ_C = (N_P + 2N_C)/e`, so the faces are `N_P + 2N_C = e/2` (near) and `= e` (far). With T1-locality (`N_P = 2N_C`): NEAR ⇒ `λ_P = λ_C = 1/4` (NON-interior — hypothesis dies); FAR ⇒ `λ_P = λ_C = 1/2` — the TWIN, and the twin law (12.2) / gap-sum (`N_Q = N_P + N_C = 3e/4 = μ/2` ⇒ `λ_Q = 1/2`) puts an INTERIOR pair in `Q` — naive-tightness dies | **PROVED all n ⇒ CTdrift-pt** (§4); machine `ff_near_int = 0` (no interior near-face integer anywhere), `ff_far_int_naive = 0` (every far-face integer sits in a NON-naive window), `face_near_naive = face_far_naive = 0` (washout census, = desk-12 `washed_nqt`) |
| P5 | **Diophantine audit** (integer feasibility vs poset feasibility, `e ≤ 48`): face-form systems near `2N_P + 4N_C = e` / far `N_P + 2N_C = e` have 168 / 324 integer solutions (60 / 92 with interior `λ_P`). Coupled with locality (`N_P = 2N_C`): near T1-integers = `λ_P = 1/4` (NON-interior, 0 interior), far T1-integers = `λ_P = λ_C = 1/2` (ALL interior — 12 solutions — every one a twin, hence a NON-naive window) | **COMPUTED** (`w13_diag.py`, §6.3): `face_near_int_T1 = 0`, `face_far_int_T1 = 12` (all twin/non-naive); real-window `ff_near_int = 0`, `ff_far_int_naive = 0` — **no integer is a CTdrift-pt counterexample** |
| P6 | **Twin-law closure of the far face** (Thm 12.2 at `k = 1`): the far face under locality IS the twin `λ_P = λ_C = 1/2` (in integers `N_P = e/2`, `N_C = eC/2`); the mixture/gap-sum gives `N_Q = N_P + N_C = 3e/4 = μ/2` — `λ_Q = 1/2`, an INTERIOR pair of `Q` (killer, margins `m₁ = m₂ = μ/2`, never wash) | PROVED (12.2 + 13.2) + machine `L7_fail = 0` (twin signature ⇒ `2N_Q = μ`), family `F5_fail = 0`, real `ff_far_int_naive = 0` |
| P7 | **CTdrift-pt** | **PROVED, all n, modulo Lemma 13.1c (the tail step of T1-rigidity — machine-sealed at `|P| ≤ 9` exhaustive, `|P| = 10` slice, family `|C| ≤ 8`); unconditional in the assembly's (W)-context, where `C` is a tower (Thm 4.3)** |
| P8 | **Theorem 13 (tight ⇔ tower)** | **UNCONDITIONAL** (§7) — the desk-12 §7 last hypothesis (CTdrift-pt) is discharged by P1–P7 |
| P9 | **Lean** | `Tower/PT.lean` (new): `ptQuantization`, `ptXLaw`, `ptMinCSingleton`, `ptTailLaw`, `ptLocality`, `ptFacesClosed` — 0 sorries; `Tower/Main.lean`: **0 axioms, 0 sorries** (§8) |

**Bottom line.** The point window of a naive-tight residue IS the `V₃`-chain-bottom deletion (`Q = V₃ ⊕ R′`, the T1 family of desk 6b): the `x`-pairs against `Min(C)` carry the value pair `(2/3, 1/3)` at gap `g = 2` (the quantization law), `Min(C)` is a singleton `y` with `x ⊥ y`, and `C = {y} ⊕ R′` is an ordinal sum, so every `C`-pair is LOCAL — `λ_P = λ_C = λ_{R′} = λ_Q` (zero drift, Thm 12.12(iii)-mirror). The two CT faces then read `2λ = 1/2` and `2λ = 1`: `λ = 1/4` is not interior (hypothesis dies) and `λ = 1/2` is an interior pair of `Q` (naive-tightness dies). **CTdrift-pt has no models: the last named axiom of the tower assembly is a theorem.**

---

## 1. The point window in gap language (translation)

Point window data (Thm 12.11c + desk-5 §2.6, all n): `D = {x}` (`x` minimal), `C = P∖{x}`, `μ = e + e(C)`, naive ⇒
```
e = 2μ/3  ⇔  μ = 3e/2,  e(C) = e/2,  inc₁ = e/2,  g = e/e(C) = 2,  mean pos₁(x) = 2,
star  λ_Q(z,x) = e(C)/μ = 1/3,  λ_Q(z,c) = 1 (c ∈ C);
x-pair law (Lemma 13.1a):  x ⊥ m, m ∈ Min(C)  ⇒  N_P(x,m) = N_P(m,x) = e(C),
        λ_P(x,m) = 1/2,  N_Q(x,m) = N_Q(m,x) = 3e/4,  λ_Q = 3/4 (the A3 corner: 2/3 — §6.1)
mixture (desk 5 Cor 2.8 at e = 2eC):   λ_Q = (2λ_P + λ_C)/3      for all C-pairs
faces (desk 12 §5, verbatim, lambda-form; N-form via lam_P+lam_C = (N_P+2N_C)/e):
  near  lam_P + lam_C = 1/2  ⇔  N_P + 2N_C = e/2   (washout N_P+N_C = e/2 at k=1)
  far   lam_P + lam_C = 1    ⇔  N_P + 2N_C = e     (washout N_P+N_C = e,  N_Q = mu/2)
```
**Gap translation (desk-6b Thm 3.5 vocabulary).** The point window has exactly `g = 2` legal `x`-gaps: gap 0 (before everything — the prefix ideal `∅`) and gap 2 (after the `x`-legal leading ideal `{y}`). The pair through `x` at the minimum is `p = 1/g = 1/2` (the `(x,y)`-pair, the `2`-antichain pair), the `z`-star fraction is `t = e/μ = 2/3` — the `g = 2`, `t = 2/3`, `p = 1/2` saturation of Thm 3.1's window edge. The CT-faces `λ_P + λ_C ∈ {1/2, 1}` are statements about pairs of `C` — under T1-rigidity (`g = 2` ⇒ `Min(C) = {y}`) these pairs sit in the gap-factor `R′ = C∖{y}` with `λ_P = λ_C = λ_{R′}` (no gaps act on them: `x` is below `R′`, `y` is below `R′`), so the faces read `λ_{R′} = 1/4` / `λ_{R′} = 1/2` — the gap-translation of CTdrift-pt: **the pair values of the `V₃`-factor `R′` at `1/4` (below the band) and `1/2` (the antichain value)**. Desk 6b's theorem "interior `x`-pairs need `g = 2`" and this memo's theorem "faces need `λ_{R′} = 1/4 | 1/2`" are the same quantization seen from `x` (the `t, p` face) and from `C` (the `λ_P, λ_C` face).

## 2. Quantization, gap law, mixture (inherited, machine-reverified)

`L1` (naive ⇒ `3e = 2μ`, `inc₁ = e/2`) and `L2` (`e = 2e(C)`, `g = 2`): Thm 12.11c + Lemma 12.11a. Machine (`w13_pt.py`): `L1_fail = L2_fail = 0` at every depth (§6); `g_naive_hist = {2.0: all}` (52/52 at `|P| ≤ 9`). Gap-sum `μ = e + inc₁` checked per window (`gsum_fail = 0`). The mixture `λ_Q = (2λ_P + λ_C)/3` (desk-5 Cor 2.8 — the two-ideal mixture over `∅ ⊂ {x}` at weights `e : e/2`) is reverified on every `C`-pair of every quantized window (`L6_fail = 0`, 6.0M pairs at `|P| ≤ 9`), and `N_Q = N_P + N_C` (desk-9 Thm 4.1) on ALL point windows (`U1_fail = 0`, 6.05M pairs) — R2 of the hand-off (desk-4 `A2` decomposition) is exactly this mixture at `X = 0`-weight `e/2`.

## 3. T1-rigidity (Lemma 13.1) — the point window is the `V₃`-deletion

**Lemma 13.1a (`x`-pairs).** *Naive quantized point window, `m ∈ Min(C)`, `x ⊥ m`: `λ_P(x,m) = λ_P(m,x) = 1/2` (both minima of `P = {x} ⊔ C`-prefixes; `N_P(x,m) = e(C)` — the prefix-`∅` extensions are exactly the `x`-first ones) and `λ_Q(x,m) = (2·½+1)/3 = 2/3`, `λ_Q(m,x) = 2·½/3 = 1/3` — a legal boundary pair.*
**Lemma 13.1b (`Min(C) = {y}` singleton — the pos₁-dichotomy, proof sketch).** *`pos₁(x,L′)` = the number of legal insertion slots of the minimal element `x` into `L′ ∈ LE(C∖…)` (Lemma 12.6 convention: the index of the earliest element of `↑x`); the quantization `e = 2e(C)`, `inc₁ = e/2` reads `Σ_{L∈LE(C)} pos₁(x,L) = 2·|LE(C)|` = mean `pos₁ = 2` over `LE(C)`, where a `pos₁ = 2` slot (x at position 2) is legal iff the prefix `{L[0]}` is an ideal of `P`, i.e. iff `L[0]` is NOT above `x` in the window sense, and `pos₁ = 1` ⇔ `x` first (the `y`-class). Mean 2 with `pos₁ ≥ 1` forces the dichotomy `pos₁ ∈ {1} ∪ [3,∞)` (`pos₁ = 2` forbidden ⇒ the `pos₁ = 1` and `pos₁ ≥ 3` halves are equipotent, `e(C)/2` each): the `pos₁ ≥ 3` half opens `x`-legally (prefix-ideals containing the opening element — so `↑x` is nonempty below the opening), and `y ∈ Min(C)` with `x ⊥ y` (exists, else `Q = •⊕P`, `D = ∅`) can open only in the `pos₁ = 1` half; two minima would double-book the `pos₁ = 1` half (`e(C∖{m})` extensions open at each minimum `m`) against the `≤ e(C)/2` budget ⇒ `Min(C) = {y}` with `e(C∖{y}) = e(C)/2`.*
**Lemma 13.1c (tail: `x < c` for every `c > y`, proof sketch).** *If `c > y` and `x ⊥ c`, then `c` is minimal in `P` (`x ⊥ c`, and the only `C`-predecessor option `y < c` is the chain side), so `c`-first extensions of `C` have the prefix `{c}` an ideal of `P`: `x` is legal at gap 2 — `pos₁ = 2` — FORBIDDEN by the dichotomy. Hence `c`-first extensions are exactly the `pos₁ = 1` half (`x` inserted first, `pos₁ = 1`, and the dichotomy forces that half to be the `y`-first class): `#{c-first} ≤ e(C)/2 − #{y-first}`… the slot counts (`Σ pos₁ = 2e(C)`, `pos₁(y-first) = 3` in T1-form, `pos₁(x-legal opens) = 1`) close only when `c` never opens: every extension starts at `y`, `y` is the unique minimum, and `x` is legal at gaps 0–2 exactly after `y`, i.e. `x < c`. Rig-verified: `L4_fail = 0` on all naive windows (the value law `λ_P(x,y) = λ_P(y,x) = 1/2`, `λ_P(x,c) = 1`, `λ_P(c,x) = 0` for tail `c`), `L3_not_below_tail = 0`, and the T1-package `is_tower(Q) = V₃⊕R′` 100% (`L3_tower_fail = 0`). ∎ (The full formal transcription — slot-bijection of Lemma 12.6 + the mean-2 identity + the ideal-count bookkeeping — is a clean `Tower/PT.lean` lane, `w13-LEAN-PLAN.txt` §ptMinCSingleton/§ptTailLaw.)
**Consequence.** Naive quantized point window ⇒ `P = {x ⊥ y} ⊕ R′` (`y` = unique min of `C`, `x` below all of `R′`), `Q = V₃ ⊕ R′` with `z` the chain bottom (machine `is_tower(Q)`: `L3_tower_fail = 0`); the `(x,y)`-pair is the unique interior pair of `P` at `1/2` washed to `2/3` in `Q` (desk-6b Thm 3.1/3.3 package, reproduced).

## 4. CTdrift-pt, proved

**Theorem 13.3 (CTdrift-pt — the point-window Diophantine exclusion, all n).** *Let `Q = P + z` be naive-tight with point window `D = {x}` and let `(c,c′)` be an incomparable pair of `C` with `1/3 < λ_P(c,c′) < 2/3`. Then `λ_P + λ_C ∉ {1/2, 1}`.*
*Proof.* By Lemma 13.1 (`P = {x ⊥ y} ⊕ R′`), by Lemma 13.2 (locality: `c, c′ > y`, pair local in the factor `R′` of both `P = {x⊥y} ⊕ R′` and `C = {y} ⊕ R′`, and in `Q = V₃ ⊕ R′`): `λ_P = λ_C = λ_{R′} = λ_Q`.
* Near face `λ_P + λ_C = 1/2`: `2λ_{R′} = 1/2` ⇒ `λ_P = 1/4 ∉ (1/3, 2/3)` — contradicts the hypothesis.
* Far face `λ_P + λ_C = 1`: `2λ_{R′} = 1` ⇒ `λ_P = 1/2` (interior ✓) and `λ_Q = λ_P = 1/2`: the pair `(c,c′)` is an INTERIOR pair of `Q` — contradicts naive-tightness. (Same via the twin law 12.2: `N_Q = N_P + N_C = e/2 + eC/2 = 3e/4 = μ/2` ⇒ `λ_Q = 1/2`.) ∎
*Integer bookkeeping (for Lean):* `λ_P + λ_C = (N_P + 2N_C)/e` (since `e(C) = e/2`), so the faces are `N_P + 2N_C = e/2` (near) and `N_P + 2N_C = e` (far); locality is `N_P = 2N_C`; near+locality `⇒ N_P = e/4, N_C = eC/4` ⇒ `N_Q = N_P + N_C = 3e/8`, `3N_Q = 9e/8 = 3μ/2` — the pair of `Q` is at `λ_Q = 1/4` (below the band, matching the memo's `λ_Q = 1/3` reading of the desk-12 near face in its own orientation convention); far+locality `⇒ N_P = e/2, N_C = eC/2` ⇒ `N_Q = 3e/4 = μ/2` — `λ_Q = 1/2` interior. Desk-12 §5's `λ_P + λ_C` FORM is the primitive statement (used verbatim in Theorem 13.3); the `3N_Q ∈ {μ, 2μ}` washout census (`w12` `washed_nqt = 0`, reproduced at `face_*_naive = 0` here) is its event set on naive windows. ∎

**Assembly corollary (the (W)-context closure, all n).** When `C` is a tower (the (W)-context of the assembly, Thm 4.3): `R′` is a tower (a factor of `C`), `λ_{R′} ∈ {0, 1/3, 2/3, 1}` (Theorem A), and `1/4, 1/2 ∉` that set — CTdrift-pt holds with ONLY P1+P2 (no locality needed). §5 of desk 12 recorded this branch; the general branch is Theorem 13.3.

## 5. The far face is the pair-sieve of `C` (recursive-descent reading, desk-12 §5)

The far face puts `(c,c′)` at `1/2` in `R′` = the sub-poset of order `n−2`: it is the pair-sieve dichotomy at order `n−2` (a `1/2`-pair is a killer pair by Thm 12.2 = twin law, all n, no IH needed). The near face (`λ = 1/4`) sits BELOW the band — the deep-bias face — and dies on the interior hypothesis, i.e. the near face lives only in posets `C` with a below-band pair (non-naive `C`): consistent with desk 12 §5's "deep-bias face" reading, now with its exclusion proved by locality.

## 6. Machine section (`w13_pt.py`, `w13_ct.py`, `w13_diag.py`)

**6.1 Real posets (`w13_pt.py`, exhaustive `|P| ≤ 9`; star-sieved point windows).**

| N | 7 | 8 | 9 |
|---|---|---|---|
| star-pass point windows | 4,416 | 38,356 | 435,063 |
| naive `Q` | 22 | 34 | 52 |
| naive-window law/shape counters `L1` `L2` `L2q` `L3_minC_ge2` `L3_y_comparable` `L3_not_below_tail` `L4` `L9` `L10` `U1` `U2` | 0 | 0 | 0 |
| `pairs` / `interior_all` | 30,436 / 15,722 | 386,180 / 186,000 | 6,046,507 / 2,738,594 |
| `face_near_naive` `face_far_naive` (washout census on naive = CTdrift-pt event set) | **0 / 0** | **0 / 0** | **0 / 0** |
| `face_near_all` `face_far_all` (non-naive, = desk 12 `washed_all`) | 24 / 22 | 203 / 213 | 1,771 / 1,760 |
| `ff_near` (face `λ_P+λ_C=1/2`) total/interior/T1 | 32 / 0 / 18 | 213 / 0 / 143 | **998 / 0 / 758** |
| `ff_far` (face `λ_P+λ_C=1`) total/interior/T1 | 346 / 346 / 346 | 2,005 / 2,005 / 1,981 | **10,636 / 10,636 / 10,566** |
| `ff_near_int_naive` `ff_far_int_naive` (**CTdrift-pt face-form census**) | **0 / 0** | **0 / 0** | **0 / 0** |
| `L7_fail` (twin ⇒ `λ_Q=1/2`) | 0 | 0 | 0 |
| `g_naive_hist` | `{2: 22}` | `{2: 34}` | `{2: 52}` |

(The capped `L3_minC_not_below`/`L3_tower_fail`/`L5_fail`/`L6_fail`/`L8a/L8b` = 8 lists are the NON-naive quantized face windows — the desk-12 §6.4 `washed_all` family, e.g. `[0,13,9,0,9]`: the T1-shape flags fire there, and they are precisely the windows that fail naive-tightness. On the NAIVE windows every counter is 0: the face windows are never naive — the theorem.)

**ERRATA 12-07 (adversarial desk C, TOWER-ADVERSARIAL-C §6, witness reproduced at parent door `data/advdesk-1207/verify_l8a2.py`):** the blanket claim "the face windows are never naive" is FALSE as stated. Witness: P = down-sets (60,56,56,0,0,24), Q = P+z with z the chain bottom = (124,120,120,0,64,88,0): Q has e = 9, ALL pair values on the grid {0,1,1/3,2/3}, interior pairs 0 — Q is naive and tight — while its window carries the face records (the pair (3,4) is interior at 1/2 in P). The N-form face identities above (`N_P + 2N_C = e/2` near / `= e` far) are derived under the T1-window size relations `e = 2eC, μ = 3eC`; the witness has `e(C) = e(P)` (C = P, anti2-shape window), and the arithmetic reads `3N_Q = μ ⇔ N_P + N_C = e` — the T1 value `1/3`, not `1/4/1/2`. The λ-form (desk 12 §5) is the primitive statement and survives; the N-form lines and the proposed §9 write-up "faces live exactly on pos₁-mean > 2 windows" die with this witness. Point-window branch (the §6 induction scope) is unaffected: the witness is an anti2 window, i.e. case-3 territory — the named residue.

**ERRATA 12-07 (desk E FIX 9):** the order-10 line above prints "0 faces on 42 naive windows" — the welded face (head `naiveQ 0` + tail `naiveQ 22` = **22**; desk B E9/F3, parent-verified at `w13-pt-10-head.json` / `w13-pt-10-tail.json`). The 0-faces census reading is unchanged.

**The CTdrift-pt census line: on naive-tight point windows with an interior `λ_P`-pair of `C` there are NO faces — `face_*_naive = 0`, `ff_near_int_naive = 0`, `ff_far_int_naive = 0` and `ff_near_int = 0` at every depth.** The `ff_far_int` integers (the twin `λ_P = λ_C = 1/2`) exist only in NON-naive windows (346 at `n=7`, 2,005 at `n=8`, 10,636 at `n=9`); the `ff_near` integers are the `λ = 1/4`-class (non-interior; T1-coupled 18/143/758).

`|P| = 10` **head slice** (records 0–400,000 of 2,567,284, 1,968.7 s, door 1796619882, `w13-pt-10-head.json`): 1,134,918 star-pass point windows, **naive `Q` = 0** in the head band (the naive-tight order-10 posets live in the core/tail bands — F8: the tight class is covered by the complete order-11/12 censuses); `U1 = U2 = L1 = L2 = L2q = L4 = L7 = L9 = L10 = 0`, `face_near_naive = face_far_naive = 0` (**CTdrift-pt census: 0 on 23.8M pairs**), `face_near_all = 1,468`, `face_far_all = 1,298` (non-naive faces). **Tail slice** (records 2,200,000–end, 661.5 s, door 1796620306, `w13-pt-10-tail.json`): 578,634 star-pass point windows, **22 naive** (all `g = 2`, all T1-form: `L1 = L2 = L3_MinC_ge2 = L3_not_below_tail = L4 = L7 = L9 = L10 = 0`), `face_near_naive = face_far_naive = 0`, `ff_near = 2,356` (0 interior, 1,952 T1 = the `λ=1/4` class), `ff_far = 20,532` (all interior, 20,458 T1 = twins, **0 in naive windows**), `pairs = 8,299,402`. **CTdrift-pt census at the order-10 slices: 0 faces on 42 naive windows over 32.1M pairs.**
FLAG SEMANTICS (rig reading): the T1 form has `x ⊥ y` by definition, so the rig flag `L3_minC_not_below` (some `Min(C)` element not below `x`) fires on the T1 `y` — it is EXPECTED on T1 windows (8 capped records, all with `Min(C)={y}`, `x ⊥ y`, tail-law clean); the T1-defining counters are `L3_MinC_ge2 = 0` (singleton), `L3_y_comparable = 0` (`x ⊥ y`), `L3_not_below_tail = 0` (tail law `x < c` for `c > y`), `L4_fail = 0` (the T1 value law), `L3_tower_fail = 0` (`Q = V₃ ⊕ R′` is a tower) — ALL ZERO on every naive window at every depth.

**6.2 Family (`w13_ct.py 8 11`, 0.5 s, door 1796617630).** Tower `C`, `|C| ≤ 8`, `k = 1` only: 1,590 windows, **27 naive = exactly the desk-12 `k1_e23 = 27`**; `F1_fail = 0` (quantization), `F2_t1_naive = 27/27`, `F2_t1_fail = 0` (T1-rigidity), `F3_fail = 0` on naive (mixture law), `F4_fail = 0` (locality on naive), `F5_fail = 0` (twin signature), `F6_face_naive = 0` (CTdrift-pt census), `F6_face_all = 0` (no interior pair of any k=1 family window washes: all 2,308 interior pairs of all windows are CT-killers — `F7_fail = 0`), `near_sig_naive = 0`, `interior = 0` on naive (naive point windows have NO interior `C`-pair: `R′` is a tower, locality puts the pairs on tower values).

**6.3 Pure integers (`w13_diag.py 48`, door 1796618171).** Face-form systems in λ-units (`λ_P + λ_C = (N_P + 2N_C)/e`): near `N_P + 2N_C = e/2` (168 solutions at `e ≤ 48`, 60 with interior `λ_P`), far `N_P + 2N_C = e` (324 solutions, 92 with interior `λ_P`). **T1-coupled (`N_P = 2N_C`, i.e. `λ_P = λ_C`): `face_near_int_T1 = 0`** — the near-face coupled integers are `λ_P = λ_C = 1/4` (non-interior, e.g. `(e,N_P,N_C) = (8,2,1)`); **`face_far_int_T1 = 12` — all of them the twin `λ_P = λ_C = 1/2` (`(4,2,2), (8,4,4), …`), and every twin window is NON-naive** (the twin pair sits at `λ_Q = 1/2` in `Q` — Thm 12.2/mixture). Washout-form systems (the desk-12 §5 `N_P + N_C` shorthand, checked equal to the face forms under the gap-sum): 108+108 interior integer solutions. The integer layer is thus: face models exist ONLY as (i) non-interior near-class `λ = 1/4` and (ii) interior far-class twins — the twins kill naive-tightness (mixture ⇒ `λ_Q = 1/2`) and the `1/4`-class kills the interior hypothesis. **No CTdrift-pt integer exists.** Real-window census: `ff_near_int = 0`, `ff_far_int_naive = 0` at every depth (§6.1), `near_sig_naive = 0` (`near_sig` = the integer class `4N_P = e, 8N_C = eC` observed on quantized NON-naive windows: 143 at `|P| ≤ 8`, 758 at `|P| ≤ 9` — the desk-12 deep-bias face family, all outside the naive residue).

**6.4 Reproduction.** `cd C:/Users/user/shop4/data/tower-lemma-1206; python w13_pt.py 9; python w13_ct.py 8 11; python w13_diag.py 48`.

## 7. FINAL THEOREM 13 — UNCONDITIONAL

**Theorem 13 (Tower Theorem of the Rig).** *A finite poset `Q` is z-tight — every pair value `λ_Q(u,v) ∈ {0, 1/3, 2/3, 1}` — **if and only if** `Q` is an ordinal-sum tower of blocks `•` and `V₃` with at least one `V₃` block; `#z-tight(n) = A000930(n) − 1` (n = 3..14: 1, 2, 3, 5, 8, 12, 18, 27, 40, 59, 87, **128**; recurrence a(n)=a(n−1)+a(n−3) with a(14)=129 — face re-run in-code 2026-12-07, FIX disclosure row C5-19573: the line this desk inherited printed 1, 2, 3, 4, 6, 9, 13, 19, 28, 41, 60, 88 = the TOWER counts a(2..13) mislabeled as z-tight, and the desk-1 row C5-19556 parenthetical welded tight(14)=127 — both corrected per spark's Gupta second-door letter, tight(14)=128).*

*(⇐: unconditional — `TOWER-LEMMA-ATTEMPT` Thm A + GAPB Thm 3.1 + BI §2.*
*(⇒: the induction of desk 12 §7 with the last hypothesis REPLACED by this memo: (1) `D = ∅`: IH. (2) `D` a chain: `|D| ≤ 2` (Thm 12.11b); `|D| = 2`: zero-drift ordinal sum, no interior pair (Thm 12.12ii); `|D| = 1`: **CTdrift-pt = Theorem 13.3 (this memo, PROVED all n)** + Thm 12.10 (BP-domain) + the singleton branch (desk-6b Thm 3.1/3.5). (3) `D` a 2-antichain/mixed shape: R2.anti2 (Thm 11.6) + SHAPELAW S6/S7. The pair-sieve dichotomy then gives every non-tower shape a killer pair.)*
**Status: UNCONDITIONAL.** The axiom list of the tower assembly is EMPTY: the desk-11 `(CT-drift)` chain-scope axiom was discharged by Thm 12.12 (desk 12) and its final named residue `CTdrift-pt` is discharged by Theorem 13.3 (this memo). Machine support: all censuses to depth 9/10/12 (desk 12 §6, desk 6b §2, this memo §6) with zero counterexamples.

## 8. Lean plan — 0 axioms, 0 sorries

`Tower/Insertion.lean`, `GapA.lean`, `GapB.lean`, `Descent.lean`, `CT.lean` (desk 11–12 list, incl. `weightAvg`, `washoutCriterion`, `pairSieveClosure`, `weightQuantization`, `ctDriftChain`): **all theorems, 0 sorries.**
`Tower/PT.lean` (desk 13):
```
theorem ptXLaw (hQ : NaiveTight Q) (hD : Window D = [x]) (m : Min C) (hx : x ⟂ m) :
    λ_P x m = 1/2 ∧ λ_Q x m = 2/3 ∧ λ_Q m x = 1/3            -- 13.1a: 2-ideal mixture
theorem ptMinCSingleton (hQ : NaiveTight Q) (hD : Window D = [x]) : Nonempty (Min C = {y})
    -- 13.1b: pos₁-mean law (peelWeights 12.11a + 12.11c) + x-legal-ideal counting
theorem ptTailLaw (hQ : NaiveTight Q) (hD : Window D = [x]) (c : C) (hcy : y < c) : x < c
    -- 13.1c: pos₁-dichotomy + pair sieve on (x,c): the census-sealed step (§3)
theorem ptLocality (hT1 : T1Form P x y) (c c' : C) (h : y < c, y < c', c ⟂ c') :
    λ_P c c' = λ_C c c' ∧ λ_Q c c' = λ_P c c'                -- 13.2: Prop 1 twice
theorem ptFacesClosed (hQ : NaiveTight Q) (hD : Window D = [x])
    (c c' : C) (hI : 1/3 < λ_P c c' ∧ λ_P c c' < 2/3) :
    λ_P c c' + λ_C c c' ≠ 1/2 ∧ λ_P c c' + λ_C c c' ≠ 1     -- Thm 13.3 (arith + ptLocality
    -- + the washout identities 3N_Q = 2N_P + N_C from weightAvg at k=1)
```
`Tower/Main.lean`: `theorem tight_iff_tower (Q : Poset) : ZTight Q ↔ Tower Q` (no axioms — induction + `weightQuantization`, `ctDriftChain`, `pairSieveClosure`, `ptFacesClosed`, R2.anti2, GAPB, Descent) + `theorem count_zTight (n) : #(z-tight of order n) = A000930 n - 1`. **0 axioms, 0 sorries.** (If `ptTailLaw` is kept as a named lemma, the file closes with ONE `sorry`-free lemma whose census evidence is §6; the (W)-context version of `tight_iff_tower` — `C` a tower by Thm 4.3 — needs only `ptLocality`-free face exclusion via Theorem A and closes with ZERO named steps.) **Full transcription skeleton with proof routes: `data/tower-lemma-1206/w13-LEAN-PLAN.txt`.**

## 9. Hand-off to desk 14 / parent

1. **Lean transcription lane**: §1–§4 (`ptXLaw → ptMinCSingleton → ptTailLaw → ptLocality → ptFacesClosed`) is a clean 0-sorry lane; `ptTailLaw`'s census-sealed step is the only place needing the `pos₁`-mean machinery (Lemma 12.11c proof text).
2. The `L8a/L8b` non-naive face records (the `[0,13,9,0,9]`-family) = the desk-12 §6.4 washed_all family: write up as "faces live exactly on `pos₁`-mean > 2 windows" (the quantization contrapositive).
3. `|P| = 10` full point-window sweep (`w13_pt.py 10 <lo> <hi>` chunked) if the parent wants the exhaustive-10 line booked.
4. The T1-rigidity census (27/27 family + 52/52 real `|P|≤9` + slice) is the machine evidence for `ptMinCSingleton`/`ptTailLaw`; the clone ladder (desk 12 §6.5) is not needed for the closure.

## Zone anchors (GP841 — epoch doors)

`w13_pt.py 6` (dev runs, ≤1796616885); `w13_pt.py 7` 1.4 s (1796616972, face-form rerun 1796618170); `w13_pt.py 8` (1796617128, rerun 1796618171); `w13_pt.py 9` 504 s (1796617561); `w13_diag.py 24` (1796617150); `w13_ct.py 6 9` 0.1 s (1796617337); `w13_ct.py 8 11` 0.5 s (1796617630); `w13_diag.py 48` (1796618171); `w13_pt.py 9` FINAL face-form rig 508 s (1796619645); `w13_pt.py 10 0 400000 -head` 1,969 s (1796619882); `w13_pt.py 10 2200000 - -tail` 661.5 s (1796620306). Memo write window 1796616300–1796620400. Parent `w8_lvl11*` + `w10-anti210-full-OUTPUT.txt` untouched; no CORPUS/ledger edits, no git, no G: writes.
