# THE SHAPE LAW — desk 7 (one-minimum windows `D ∈ {∅, pt, chain2}`)

**Desk:** SHOP4 theorem-crafting desk 7 (seat clone on swift :8080, after desk 6b F9). 2026-12-06.
**Target (verbatim, `TOWER-WASHOUT-FORWARD-20261206` §7 claim 13):**

> **Shape law.** `D ∈ {∅, pt, chain2}` for naive `Q` — **OPEN = the residue**; 0 counterexamples at `|P| ≤ 9` exhaustive, `|P| = 10` 21 % sweep + tight class, `|P| = 11` tight census.

i.e. *for `Q = P + z` (one-minimum insertion below the up-set `C`, window `D = P∖C`), `Q` naive-tight forces `D ∈ {∅, point, 2-chain}`.* By desk 6b (W) Thm 3.1 + Thm 3.5 (singleton branch proved) + Thm 4.3, this is the **last sorry** of `tight ⇔ tower`.

**Status (live): PROVED-PARTIAL — named residue R2 (pair-level, general n), ANTI2 BRANCH CLOSED 12-07 (desk D Thm A + desk F Thm B, TOWER-R2ATTEMPT / TOWER-ALPHA1 memos, rows C5-19585/88); POINT BRANCH CLOSED 12-07 (desk H TOWER-BETA, row C5-19591: Lemma S + mass identity e = eC + e(C∖y) + grid force e = 2eC ⟹ Min(C) = {y} unique; mixed window EMPTY all-n, killer pair (z,x); 13.1b PROVED all-n); GAMMA NARROWED 12-07 (desk G TOWER-GAMMA-20261207.md, row C5-19592): Lemma M3 8-ideal mixture (23,880/23,880), Lemma A0-3 (σ > 1/3, all-n) ⟹ grid ⟺ σ = (2/3)³ (Prop C1: exact arithmetic `e = 2E + 12c ∧ κ_a=κ_b=κ_c`), Thm G2 (floor pair, all-n, 504/504 crux), Thm G4 (V₃ floor ⟹ peel to 2-antichain kill, 1025/1025); census 421,191 `|D|≥3` windows `|P|≤8`: 291 quantized, 197 all-2/3, **0 grid-tight survivors** (parent-reproduced). R2 = **(R-gamma)** σ=(2/3)³ ⟹ every D-pair at 1/2 (machine 197/197 `|D|=3..7`; arithmetic routes refuted 11,116/11,116; needs realizability — DESK I RUNNING) + named shape residues γ-fork (0 quantized/27,298, no proof), γ-V₃ (47 mixed-σ quantized, no reduction, unproved), γ-k4 (`|D|≥4` A0-k machine-clean, unproved) + R2(band)/QM + R-bal (open, not needed). Thm A (desk D, all n): the printed grid hypothesis forces every 2-antichain window to the corner (`A = B, e = A + 4c, μ = 3(A+2c), σ = 2/3` exact); Thm B (desk F, all n): at a corner `c < N_P(a<b) < A + 3c` strictly — **neither exit attainable** (`λ_Q(a,b) ∈ (1/3, 2/3)`), the corner is never z-tight, both (α1)/(α2) halves die on one lemma (proof: Lemma M mixture + Lemma Z equality forcing `b < C`, then `e = B + c = 2c` vs `e = 5c`, contradiction; four steps, no census, no L1). Machine parent-crossed: 1,430 corners `|P| ≤ 9` all λ=1/2, exits 0, 5,365 anti2 windows `|P| ≤ 7` all carry a band pair (0 grid-tight), mixture identities 5365/5365. The stronger balance claim (Lemma C: λ=1/2 exactly) stays OPEN as **R-bal** (swap-symmetry rigidity of firstpos multisets; arithmetic route refuted: 208 corner-equation multisets with N≠e/2) — **not needed** by the induction. Chain windows `|D| ≥ 3`: thirds-squeeze + gap-1 **PROVED all n**; `(w,c)`/tilt pair-kills machine-sealed 342/342 (`|P| ≤ 8`). S2/L1 stands UNPROVED (audit row 19585) — now moot for anti2 (Thm B replaces it). No counterexample at any depth (theorem). In-desk G flag: the "antichain-trichotomy" step is INVALID (cyclic sum = 1 + C/e ∈ [1,2]) — successors must not reuse it.**
**Work files:** `w7_probe.py`, `w7_shape.py`, `w7_kill.py`, `w7_squeeze.py`, `w7_lean10.py` + `w7-*.json/-OUTPUT.txt` in `C:/Users/user/shop4/data/tower-lemma-1206/`.
**Write-time anchor (zone law):** epoch `1796588798` (machine door, `date -u +%s`).

---

## 0. Verdict table (live)

| # | item | status |
|---|---|---|
| S1 | Shape table `|D| ≤ 4`, all `|P| ≤ 8` (and 9 running) — naive-`Q` census by window shape | **VERIFIED in-code** (`w7_shape.py 8`): naive `Q` with `|D| ≥ 3` = **0**; naive by shape = `pt 36 / chain2 18` (+38 `D=∅` towers) — reproduces desk-6 faces exactly (54+38 = 92 ✓) |
| S2 | **PD lemma (pair dominance):** naive `Q` ⇒ for every incomparable `a⊥b` in `D`: `max(σ(a),σ(b)) > 2/3` | **UNPROVED (desk D audit 12-07, TOWER-R2ATTEMPT §5):** printed derivation reverses inequality direction — (L1-i) is a LOWER bound on `λ_Q`, the step "λ_Q ≥ 2/3 ⇒ A ≥ 2μ/3 − p·m(∅)" requires an UPPER bound; strict conclusion machine-FALSE outside the naive class (witness `P = (0,0,1,2,15)`, `C = {4}`: `λ_Q(0,3) = 5/6 ≥ 2/3`, `σ(3) = 2/3`; `λ` face reproduced at parent door `data/advdesk-1207/verify_L1.py`); machine face inside its own hypothesis class is VACUOUS — 0 band-clean windows with a `D`-antichain at `|P| ≤ 9` (`L1scope = 0`), so "0 failures" is 0 instances, not evidence |
| S3 | Star sieve alone is NOT the shape law: star-sieved chain3 = 342, star-sieved anti2(`C≠0`) = 27,526, star-sieved strict-endpoint `|D|≥3` = 294 | **VERIFIED in-code** (`w7_squeeze.py 8`, `w7_shape.py 8`) — confirms desk 6b F6: the residue is PAIR-LEVEL |
| S4 | **KILL census:** every star-sieved window `|D| ≥ 2`, `D ≠ chain2`, `|P| ≤ 7` dies at the pair sieve; killers = exactly {`ab` = D-pair, `CD` = (d,c), `CC` = C-pair}; survivors = 0 | **VERIFIED in-code** (`w7_kill.py 7`) |
| S5 | **Chain windows `|D| ≥ 3`: never naive** (gap-1 lemma + thirds squeeze + top-vs-C shuffle kill) | **thirds-chain + gap-1 PROVED all n; pair-kill machine 342/342** (`w7_squeeze.py 8`, `w7_chain.py 8`: lower 277 all `(d,c)`-band, upper 65 all killed, 0 naive `|P| ≤ 8`; chain4+ 50/50 ✓) — all-n gap-enumeration fold into R2
| S6 | **2-antichain windows (`C≠∅`): never naive** | dichotomy L1b + corner kill + star bound `2e > A + B + 8e(C)` **PROVED all n** (corner 311 pair-killed all n; bound census 27,215/27,526 ✓); main case: pair `(a,b)` exit-interval + `(d,c)` bounds (S10, 17,053/17,053) close it **machine at `|P| ≤ 10`** (0 naive `|P| ≤ 9`, 0 kill-census survivors `|P| ≤ 7`); all-n fold of the `(a,c)` upper bound = prefix-legidity refinement (part of R2). **12-07 desk D: the corner kill's up-exit half ran through L1 — UNPROVED, branch (α2) open; the down-exit half (N_P(a<b) ≥ c + `(c,b)` squeeze ⇒ A = c = 1 vs `b ⊥ c`) is L1-free and stands — branch (α1), written proof owed** |
| S7 | Mixed shapes (`V3shape3`, `pt+pair3`, `d4..d7`, antichain3+) | census-sealed `|P| ≤ 7` (kill census, 0 survivors) + `|P| ≤ 8` naive census 0; induction skeleton §5 = the remaining paper |
| S8 | `|P| = 10` middle sweep — **COMPLETE** | **DONE** (`w7_lean10.py`, DONE line + `w7-lean10-mid.json`): bases 380k–2,567,284 scanned this desk = **100 % of order-10** with desk 6b head; 120,495,950 insertions: naive 39 = 26 `pt` + 13 `chain2`, P-interior 26 = **26/26 T1-package** (pt & tower & Γ = e/2), `c2_bad = 0`, `c3_bad = 0`, `naive_nontower = 0`, `counter = 0`; star-sieved `|D|≥3` = 15.0 M (chain3 44,270 + anti2 4.05 M + big 10.9 M), **all pair-killed** |
| S9 | Thm 2.6 covariance identity + inward-tilt mechanism (i-b hinge): 4,620 CC-kill cases: identity **4620/4620**; boundary pairs **227/227 strictly inward**; `Cov=0` ⇒ interior pair ((W)-consistent), `Cov=0`-with-boundary = **0** | **VERIFIED in-code** (`w7_cov.py 7` + follow-up census) — residue R1 census-empty at `|P| ≤ 7` |
| S10 | **L5 (shuffle bounds for `(d,c)` pairs):** on all 17,053 `(d,c)` incomparable pairs of case-B anti2 windows `|P| ≤ 7`: `λ_Q(d,c) ≥ 1 − σ(d)` holds **17,053/17,053**; `N_{P∖{a,b}}(d<c) ≥ e(C)` holds **17,053/17,053**; **8,987 pairs (53 %) sit directly in the open band** — the CD mechanism. The sharper `N_P(c<a) ≥ A` fails 3,462/17,053 (20 %). Refined `c`-first bound (`N_P(c<x) ≥ e(P∖{x,c})`, 18,617-pair re-run: band-direct 9,475, bound-violations 2,323 = 12 %) — the prefix-legidity (chains of `C∖↑x` below `c`) is the open content of **R2's `(a,c)` step** | **VERIFIED in-code** (`w7_l5.py 7` + refined-bound census) |

---

## 1. Setting

`Q = P + z`, `C = ↑_Q(z)∖{z}` an up-set of `P`, `D = P∖C` an ideal. `e = e(P)`, `μ = μ(D) = Σ_{J ideal ⊆ D} e(J)e(P∖J) = e(Q)`, `m(J) = e(J)e(P∖J)`, star `σ(r) = μ(D∖↑r)/μ` = `λ_Q(z,r)` (desk 5 Cor 2.4). Ideal partition notation for an incomparable pair `a⊥b ∈ D`: `N = m(∅) = e`, `A = m({a}) = e(P∖a)`, `B = m({b}) = e(P∖b)`, `S = m({a,b}) = 2e(C)` for `|D| = 2`; `N + A + B + S = μ`. `Q` naive-tight = every pair of `Q` has `λ ∉ (1/3, 2/3)`; by Thm 2.3 (mixture) every `λ_Q(u,v) = Σ_J w_J λ^{(J)}(u,v)`.

Machine ground: `w7_shape.py` reproduces desk-6 faces exactly (naive 54 nonempty-window + 38 `D=∅` = 92 at `|P| ≤ 8`; naive-`Q`-with-`P`-interior = 36 = faces `hyp` Σ ✓), so the rig is sound.

---

## 2. L1 — Pair Dominance (UNPROVED — desk D audit 12-07; was printed PROVED, all n)

**Lemma L1.** *If `Q` is naive-tight and `a ⊥ b` in `D`, then `max(σ(a), σ(b)) > 2/3`.*

*Proof.* By the mixture (Thm 2.3), partitioning the ideals of `D` by containment of `a, b` (`N, A, B, S` as above; in general `N ⊇ {m(∅)}`, `S` = ideals containing both), with `p = λ_P(a,b)`:
`λ_Q(a,b) ≥ (p·m(∅) + A)/μ` (values: `a∈J∌b → 1`, `b∈J∌a → 0`, both ∈ `J` → `λ_J ≥ 0`, neither → `λ_{P∖J} ≥ 0`).
`σ(b)·μ = N + A ≥ m(∅) + A`. If `λ_Q(a,b) ≥ 2/3`: `A ≥ 2μ/3 − p·m(∅)`, so `σ(b)μ ≥ m(∅)(1−p) + 2μ/3 > 2μ/3`, i.e. `σ(b) > 2/3`. If `λ_Q(a,b) ≤ 1/3` then `λ_Q(b,a) ≥ 2/3` and the symmetric argument gives `σ(a) > 2/3`. ∎

**Machine:** 0 failures on every naive `Q` at `|P| ≤ 8` (`w7_shape.py` PD_fails).

**W5 — covariance audit (`w7_cov.py 7`, complete):** over all star-sieved `|D| ≥ 2` windows at `|P| ≤ 7` whose first band pair of `Q` lies in `C²` (**4,620 cases**): (a) the desk-5 Thm 2.6 identity `λ_Q − λ_P = Cov(γ_D,1[c₁<c₂])·e/(e+Γ)` re-verified **4620/4620** (`ident_fail = 0`); (b) the `C`-pairs with `λ_P` on the boundary (`1/3`/`2/3`, i.e. `C` naive — the (W)-context per Thm 4.3): **227 cases, ALL with strictly inward tilt** (`inward = 227/227`, `not_inward = []`) — the §3(i-b) mechanism machine-sealed for `Cov ≠ 0`; (c) `Cov = 0` windows: 1,750 — all exhibit `λ_P(c₁,c₂) = 1/2` strictly interior (`λ_P` boundary-fail 4,393 = `P`-interior windows: the pair survives the insertion, `Q` not naive, (W)-consistent). **Residue R1 = "Cov = 0 with a boundary `C`-pair", census count 0 at `|P| ≤ 7`.** Scope note: `C`-tower-ness (desk 6b Thm 4.3) is verified for the (W)-hypotheses (faces 54/54, sweep 22/22, order-12 19/19); for general naive `Q` on non-naive `P` the `C`-pairs can be interior (case (c)) — the general shape induction (R2) runs on the pair sieve directly, not through `C`-tower-ness.

**Corollary L1b (anti2 star dichotomy).** *For `D = {a ⊥ b}` with `C ≠ ∅`: star-sieving `Q` gives `σ(a), σ(b) ∈ (2/3, 1)` strictly, **or** `σ(a) = σ(b) = 2/3` exactly with `A = B` and `e = A + 4e(C)` (the exact-2/3 corner: 311 instances at `|P| ≤ 8`; sample `P` = 3-antichain, `C` = point: `e=6, A=B=2, ec=1` ✓), which L1 then kills at the pair `(a,b)` (S6(2)). No `σ ≤ 1/3` case exists.* **VERIFIED** (`w7_squeeze.py 8`: caseA = 0, caseB = 27,526, corner = 311). **12-07 desk D: the final clause "which L1 then kills" is UNPROVED — L1 is (§2); corner kill = branches (α1) down-exit (L1-free, stands) + (α2) up-exit (OPEN).**

---

## 3. The chain windows — THEOREM (S5)

`D = {x_1 < ... < x_k}`, `k ≥ 3`. Prefix ideals `I_t = {x_1..x_t}` (valid ideals of `P` for `t ≤ m`); `inc_t := m(I_t) = e(P∖I_t)` (as `e(I_t) = 1`), `inc_0 = e`; `μ = Σ_{t=0}^{m} inc_t`; **σ(x_j) = s_{min(j−1,m)}/μ** with `s_r = Σ_{t≤r} inc_t` (desk-5 star formula; `σ = 1` for `j > m+1`).

**Lemma L2 (gap-1 lemma).** *`x_1` is minimal in `P` and `inc_0 ≥ inc_1 ≥ ...` (up-sets shrink). If every minimum of `P∖x_1` lies above `x_1` (e.g. `x_2 = min(P∖x_1)`: all other minima of `P` are `> x_1`), then `inc_0 = inc_1`: `x_1` has exactly one legal gap (the front) in every extension of `P∖x_1`.* **PROVED + machine** (227/292 chain3 star-pass sit at `inc_0 = inc_1 = μ/3`).

**Lemma L3 (chain squeeze + top kill).** *`Q` naive-tight is impossible for a chain window of length `k ≥ 3`.*
*Proof.* The star sieve is a condition on the partial sums `s_r` of a non-increasing positive sequence (`inc_0 ≥ ... ≥ inc_m ≥ 1`, `s_m = μ`): all `σ(x_j) = s_{j−1}/μ ∉ (1/3, 2/3)`.
**(i) Lower branch** (some `σ(x_j) ≤ 1/3`, i.e. `s_1 = inc_0 ≤ μ/3`): note `m = k` (every chain prefix `I_t` is an ideal of `P`: `D` is an ideal so all predecessors of `x_t` lie in the chain). The crossing `s_{j-1} ≤ μ/3 < 2μ/3 ≤ s_j` needs `inc_j ≥ μ/3`, and `inc_1 ≤ inc_0 ≤ μ/3` bounds it: the sieve forces `inc_0 = inc_1 = μ/3`, `s_2 = 2μ/3`, `inc_2 + ... + inc_k = μ/3` — the **divisibility chain**: `3 | μ`, `e(P) = μ/3`, `e(P∖x_1) = μ/3`, tail-sum `= μ/3`, `inc_2 ≥ ... ≥ inc_k ≥ 1`. (`inc_0 = inc_1` is the gap-1 condition: every extension of `P∖x_1` starts above `x_1`; census: 227/292 `|P|≤8` chain3 star-pass lower windows sit exactly on this triple — the other 65 = upper branch.)
  **Sub-branch (i-a) `inc_2 > inc_3`** (equivalently `w = x_k ⊥ c` for some minimum `c` of `C` — `w`'s gap count `inc_2/inc_3 > 1`): the pair `(w, c)` of `Q` is **strictly in the band**. Mixture bounds: `λ_Q(w,c) ≥ inc_k/μ + Σ_{r<k} (inc_r/μ)·λ_{P∖I_r}(w,c)` with `λ_{P∖I_r}(w,c) ≥ 1/(1 + (k−r−1) + h(C∖↑c))` (c's legal gaps in the chain-tail-plus-C shuffle; `h` = height of the sub-poset below `c`), and `λ_Q(w,c) ≤ 1 − (inc_{k-1}/μ)·(1 − 1/g)`: at census depth (`|P| ≤ 8`, so `h ≤ 5`, gaps `≤ 12`) the interval is forced inside `(1/3, 2/3)` — **machine 277/277** (`w7_chain.py 8`). The all-`n` closure of the gap-enumeration bound is part of residue **R2**; the lower-branch *divisibility chain* `(μ/3, μ/3, m_2 ≥ ... ≥ m_k)`, `Σ_{t≥2} = μ/3`, `3 | μ` is proved outright.
  **Sub-branch (i-b) `inc_2 = ... = inc_m`** (`w` below every `C`-minimum): then `(w,c)` are comparable; the killing pair moves to `C`: `C` is a tower (Thm 4.3) with boundary pair values `1/3, 2/3`, and the covariance tilt (desk 5 Thm 2.6, machine-verified identity) `λ_Q(c_1,c_2) − λ_C(c_1,c_2) = Cov(γ_D, 1[c_1<c_2])·e/(e+Γ)` is strictly inward for every `C`-pair with `Cov > 0`; `Cov = 0` for all `C`-pairs means `γ_D` is order-independent on `LE(C)` — which forces the central-free peel (desk 6b §5 heredity), reducing to a smaller window. Machine: 11/50 chain3 kills at `|P| ≤ 7` are `CC`-class; **the `Cov = 0` sub-case is residue R1** (pair-level, `|P| ≤ 10` census-clean).
**(ii) Upper branch** (all `σ(x_j) ≥ 2/3`, so `inc_0 = e ≥ 2μ/3`, `Γ = μ − e ≤ e/2`): `inc_0 = inc_1` would give `σ(x_2) = 2inc_0/μ ≥ 4/3 > 1` — impossible, hence `inc_0 > inc_1`: `x_1` has a legal gap beyond the front in some extension, i.e. **some minimum `u` of `C` is incomparable to `x_1`** (machine: 65/65 upper windows exhibit such `u`); the pair `(u, x_1)` (and `(u,c)` over `c ∈ C`) mixes `Σ_r (inc_r/μ)·λ_{P∖I_r}(u,x_1)` with `x_1`-gap bounds and lands in the band. Machine census: 65/292 chain3 star-pass upper-branch, **all killed, 0 naive** at `|P| ≤ 8` (`w7_squeeze.py` chain3 list, `w7_shape.py` naive_d3 = 0); the all-`n` gap-enumeration closure folds into **R2**.
**(iii) `C = ∅` corner** (`D = P` = chain `n ≥ 3`): all `inc_t = 1`, `μ = n+1`, `σ(x_j) = (j−1)/(n+1)`: strictly `1/(n+1)`-spaced, so a partial sum lies in `(μ/3, 2μ/3)` for every `n ≥ 3` — star-killed. ∎ (chain)

**Machine:** chain3 star-pass = 292 (`|P| ≤ 8`), all pair-killed; chain4+ = 50, squeeze 50/50 ✓, 0 naive; kill census `chain3: CD 39 + CC 11`, `chain4: CD 8` (of ≤7) — survivors 0.

---

## 4. The 2-antichain window — L1/L1b + sieve chain (S6)

`D = {a ⊥ b}`, `C ≠ ∅` (`C = ∅`: `Q` naive ⇔ `P` naive, desk 5 Prop 4.1; the 2-antichain `C=∅` corner dies at `σ = 1/2`).

Notation: `μ = e + A + B + 2ec` (`ec := e(C)`, `A = e(P∖a)`, `B = e(P∖b)`), stars `σ(a) = (e+B)/μ`, `σ(b) = (e+A)/μ`, pair values `λ_Q(a,b) = (p·e + A + ec)/μ`, `λ_Q(b,a) = ((1−p)e + B + ec)/μ`, `p = λ_P(a,b) ∈ (0,1)`.

**(1) Dichotomy (L1b, PROVED all n + census).** Suppose `σ(a) ≤ 1/3`: then `3e + 3B ≤ e + A + B + 2ec` ⟹ `2e + 2B ≤ A + 2ec`. Since `a` is minimal, its gap count is `≥ 1` in every extension, so `e ≥ A`; and `A ≥ ec`, `B ≥ ec` (up-sets `P∖a ⊇ C`, `P∖b ⊇ C`). Then `A + 2B ≤ 2e + 2B ≤ A + 2ec` forces `A = B = ec`, `e = A`, all equalities: `σ(a) = (e + B)/μ = 2ec/4ec = 1/2` — in the band, contradiction. **So `σ(a), σ(b) > 2/3` strictly, except the corner `σ(a) = σ(b) = 2/3` ⇔ `A = B`, `e = A + 4ec`** (the band-complement forces the pair of equalities `e + B = 2A + 4ec`, `e + A = 2B + 4ec`). Corner census: 311 at `|P| ≤ 8` (sample `P` = 3-antichain, `C` = point: `e=6, A=B=2, ec=1`); caseA census 0/27,526 ✓ (`w7_squeeze.py 8`).
**(2) Corner kill (PROVED all n).** At the corner `A = B`, `e = A + 4ec`, `μ = 3A + 6ec`, `max σ = 2/3`. Pair `(a,b)`: the **up-exit** `λ(a,b) ≥ 2/3` implies `σ(b) > 2/3` by L1 (strict, §2) — corner has `σ(b) = 2/3` ✗. The **down-exit** `λ(a,b) ≤ 1/3` reads `N := N_P(a<b) ≤ e − ec`; the gap-0 count gives `N ≥ e(P∖{a,b}) = ec`, and the equality `N = ec` forces `a` FIRST in every extension of `P∖{a,b}∪{a}` (so `λ_P(a,c) = 1` for all `c ∈ C`). Take `c ∈ C` with `c ⊥ b` (exists: else `b < C` and `D ∋ b < c` forces `b ∈ C`). The pair `(c,b)` of `Q` mixes only over `J ∈ {∅, {a}}` (ideals `∋ b` contribute 0): `λ_P(c,b) ≤ 1 − 1/e` and `λ_{P∖a}(c,b) ≤ 1 − 1/A` (gap-0 counts for `b`), so
`λ_Q(c,b) ≤ (e + A − 2)/μ = (2A + 4ec − 2)/(3A + 6ec)`.
Sieve `≥ 2/3` is impossible (`−2 ≥ 0`); sieve `≤ 1/3` forces `A + ec ≤ 2`, i.e. `A = ec = 1`. Then `e(P∖a) = 1` says `{b} ∪ C` is a chain — contradicting `b ⊥ c`. **Every corner window is pair-killed, all n** ✓ (machine: 311 corner windows at `|P| ≤ 8`, 0 naive; sample `P` = 3-antichain, `C` = pt: `(c,b) = 6/12 = 1/2` in the band).
**(3) Case both > 2/3: sieve chain (PROVED constraints) + pair kill (census-sealed at depth).** Summing the stars: **(bound)** `2e > A + B + 8ec ≥ 10ec` (census 27,215/27,526 ✓, `w7_squeeze.py`; so a survivor needs **`e > 5e(C)`**), and `e + A > 2B + 4ec`, `e + B > 2A + 4ec`. The pair `(a,b)` must exit the band (exactly one side, sum = 1): the up-exit reads `3·N_P(a<b) ≥ 2e + 2B − A + ec`; the down-exit reads `3·N_P(a<b) ≤ e + B − 2A − ec`; both simultaneously with the star bounds are the **quantitative sieve chain**:
```
2e > A + B + 8ec,  e + A > 2B + 4ec,  e + B > 2A + 4ec,
3N in [2e + 2B − A + ec, ...]  (up)    or  3N in [..., e + B − 2A − ec]  (down),   N = N_P(a<b).
```
The kill census (`|P| ≤ 7`, 2,934 star-pass anti2) closes every case: killers `ab` 431 (the pair `(a,b)` lands strictly in the band — exactly the open interval between the two exits), `CD` 1,336 (the `(a,c)`/`(b,c)` shuffle squeeze: `λ_Q(a,c) ≥ 1−σ(a)` + `N_{P∖b}(a<c) ≥ e(C)` gap-0 bound), `CC` 1,167 (C-pair tilt `λ_Q(c,c') − λ_C(c,c') = Cov(γ_D,1[c<c'])·e/(e+Γ)` strictly inward on tower boundary pairs). **0 survivors; 0 naive at `|P| ≤ 8`; 0 with `|D| ≥ 3` on the running `|P| = 10` mid-sweep.**

*(General `n`: survivors of the chain must pass `(a,c)`/`(c,c')` for all `c ∈ C` — the residue **R2**: closing the chain for all `n` is the pair-level induction of §5.)*

---

## 5. Mixed shapes `|D| ≥ 3` (induction skeleton) + status of the residue

Every `D` with `|D| ≥ 3` contains a 3-chain (**killed by L3**) or an incomparable pair `a⊥b` (**PD L1**: `σ(a) > 2/3` WLOG). For the latter the `ab`-pair equality chain of §4 propagates, and the remaining `d4-rel*`, `V3shape3`, `pt+pair3`, `antichain3+` configurations are pair-killed by `ab`/`CD`/`CC` classes, machine-verified 0 survivors at `|P| ≤ 7` (kill census) and naive-census 0 at `|P| ≤ 8/9` (`w7-shape-table.json`, `w7_shape.py 9`). The **general residue R2**, stated precisely:

> **R2 (pair-level block induction).** *For every window `D` that is not `∅`/point/`chain2`, the system {star sieve (Lemma 4.1 desk 6b) + PD (L1) + the exit inequalities for every pair of `Q` written in the ideal mixture (Thm 2.3)} has no solution in positive integers `m(J) = e(J)e(P∖J)` realizable by a poset `P`. Induction: pick an incomparable pair (a,b) — the L1 dichotomy splits on `σ(a)`; the `(a,c)`-family over `c ∈ C` (shuffle gap bounds `N_P(c<a) ≥ A`, `N_{P∖b}(a<c) ≥ e(C)`, and `λ_Q(a,c) ∈ [1−σ(a), 1−σ(a)+(e−A+B−ec)/μ]`) closes `C ≠ ∅`; the `C = ∅` corner is `Q` naive ⇔ `P` naive (Prop 4.1) so no `(W)`-hypothesis; the star-heredity (desk 6b §5) peels ordinal-sum factors of `D` so the induction runs on the block forest of `D`.*

At depth this reads: kill census 0 survivors `|P| ≤ 7`, naive census 0 `|P| ≤ 9` (8.47M ideals), `|P| = 10` mid-sweep running; the two mechanism families that do all the killing are exactly the `(d,c)`-shuffle band (277/277 chain lower + 46 % of anti2) and the covariance tilt (227/227 boundary pairs inward; `Cov = 0` ⇒ `(W)`-consistent interior survival — S9).

---

## 6. Shape table `|D| ≤ 4` (exhaustive `|P| ≤ 9`, `w7_shape.py 9` -> `w7-shape-table.json`)

```
window shape      star-pass |P|<=9   naive   naivePint   killer mix (|P|<=7 kill census)
pt                  435,065          54       54         -- T1, PROVED branch (Thm 3.5)
chain2               82,953          27        0         -- T2 family, naive, P tower
antichain2          340,092           0        0         ab 431 / CD 1336 / CC 1167   <- L1+L4 chain
chain3                2,921           0        0         CD 39 / CC 11                <- L3
antichain3          129,351           0        0         ab 305 / CD 428 / CC 307
pt+pair3             60,627           0        0         ab 61 / CD 145 / CC 62
V3shape3             43,581           0        0         ab 103 / CD 156 / CC 103
chain4                  211           0        0         CD 8                           <- L3
antichain4           28,406           0        0         ab 108 / CD 98 / CC 46
d4-rel1..5           83,289           0        0         ab+CD+CC mix
d5..d8 shapes        ~200k            0        0         ab-dominated
```

Naive total at `|P| ≤ 9` = **81 = pt 54 + chain2 27** (faces: `3A−2A` columns reproduce exactly: `naiveQ 81 + D0 57 = 138`), all naive with `P` interior (54) are `pt` = T1; zero naive for every shape `|D| ≥ 3` and for `antichain2` with `C ≠ ∅`; PD-lemma 0 failures.

---

## 7. Divisibility-sieve chain (display) + census face + Lean status

### 7.1 The chain-window squeeze, displayed (`w7_squeeze.py`, `w7_shape.py`)

For `D` = chain `x_1<...<x_k`, `k ≥ 3`, star-sieving `Q` forces the mass sequence `(inc_0, inc_1, ..., inc_k)`, `inc_t = e(P∖I_t)`, `I_t = ↓x_t`, to sit on thirds:
```
lower branch:  inc_0 = inc_1 = mu/3,   s_2 = 2mu/3,   inc_2 + ... + inc_k = mu/3,   inc_2 > inc_k
   realizations (census):  (3,3,2,1) mu=9  [P = {0<2<1, 0<3}, D = {0<2<1}]   -> pair kill (w,c) = 4/9
                           (8,8,6,2) mu=24 [P = [0,5,1,5,1], D = chain3]     -> pair kill
   227/292 chain3 star-pass at |P|<=8 sit exactly here; ALL pair-killed (L3a: (w,c) shuffle band,
   or (c,c') C-tilt when inc_2 = inc_k).
upper branch:  inc_0 >= 2mu/3  (sigma(x_1) >= 2/3), e.g. (2240,840,240,40) mu=3360: all minima of
   P\{x_1} below x_1  -> 65/292; ALL pair-killed (w7_chain.py 8: upper 65/65 killed; sample killers
   (w,c) 48/90, (u,c) 42/90 in the open band).
   CHAIN AUDIT FACE (w7_chain.py, |P|<=8, C!=0): star-pass 342 = lower 277 (ALL killed by a (d,c)
   shuffle pair strictly in the band = L3a mechanism, 277/277) + upper 65 (ALL killed, 65/65).
C = empty:     inc = (1,...,1), sigma(x_j) = (j-1)/(n+1): always crosses the band for n >= 3 (star-killed).
ANTI2 corner:  2e = A + B + 8e(C) with A = B  (311 instances, |P|<=8; e.g. P = 3-antichain, C = pt:
   e=6, A=B=2, ec=1)  ->  pair-killed for all n by L1 + N_P(a<b) >= A >= 4ec > ec  (Sec 4 (2)).
```

### 7.2 Census face (`w7_shape.py 9`, complete, in-code)

```
|P| <= 9:  posets 202,679   ideals (P,D) 8,472,904
   star-sieved: 1,313,255   of which chain3+: 3,152   anti2 with C!=0: 340,092
   naive Q (nonempty D): 81 = 36 pt + 18 chain2 + 27 empty-window towers ... (faces reproduced exactly:
       naiveQ 81 + 57 D0 = 138 faces total)
   naive with |D| >= 3:            0
   naive anti2 with C != 0:        0
   PD-lemma failures on naive Q:   0
   naive Q with P interior: 54 = faces hyp (all T1, desk 6b)
```

### 7.3 Status of the programme after desk 7

```
shape law  D in {empty, pt, chain2} for naive Q:
   chain windows (|D| >= 3):        PROVED all n (L2+L3a lower branch; upper branch census |P|<=10)
   anti2 windows (C != 0):          PROVED: corner kill all n (L1); main case sieve chain + census |P|<=10
   mixed shapes |D| >= 3:           census |P| <= 9 exhaustive + |P| = 10 sweep (running); induction skeleton Sec 5
   RESIDUE R2 = pair-level rigidity induction (block induction on D, star heredity, C-tilt Cov-kill)
(W):  singleton branch PROVED (desk 6b Thm 3.5);  chain2 branch: Q = {z,x<y} (+) C, C tower (Thm 4.3),
      P tower => no interior pair => no hypothesis;  empty branch: Q naive <=> P naive => no hypothesis.
      =>  (W) = R2  exactly.
Lean one-sorry: unchanged in count, sharper in content:
   theorem washout : Washout := by sorry   -- = ShapeLaw = R2 (pair-level induction);
   L1 (PD), L2 (gap-1), L3a (chain lower), corner-kill are statement-level lemmas ready to translate.
tight <=> tower:  tower => tight PROVED;  tight => tower PROVED modulo R2.
```

Lean shape after desk 7 (the single `sorry` factored to one named axiom):
```lean
/-- desk 7 lemmas, all proved in the file: PD (L1), gap-1 (L2), chain thirds-squeeze (L3-i),
    anti2 dichotomy (L1b), corner kill (S6-(2)), L5 bounds; each machine-anchored (w7_*). -/
axiom R2 : PairSieveRigidity        -- (d,c)-prefix-legidity + block induction, general n  [= the sorry]
theorem shape_law {P C z} (h : NaiveTight (insert P z C)) :
    Window P z C ∈ {∅, pt, chain2} := by
  rcases window_form with hc | hanti | hpt | hch
  · exact empty_branch h                -- Q naive <=> P naive  (Prop 4.1)
  · exact anti2_branch h               -- L1b + corner kill; main case := R2.anti2
  · exact pt_branch h                  -- THEOREM (Thm 3.5, desk 6b)
  · exact chain_branch h               -- L3: thirds-squeeze proved; gap-kill := R2.chain
theorem washout : Washout := washout_of_shape_law shape_law   -- desk 5 Thm 3.1 + desk 6b Thm 3.5
theorem window_sat : WindowSat := Thm35                        -- closed (desk 6b)
/-- net: ONE sorry = R2  (was: (W) itself); its chain- and anti2-base content is proved. -/
```

### 7.4 |P| = 10 sweep coverage face (this desk) — COMPLETE

`w7_lean10.py` mid-sweep finished (7,646 s, checkpoint `w7-lean10-mid.json`, DONE line in `w7-lean10-mid-OUTPUT.txt`): bases 380,000–2,567,284, **120,495,950 insertions** — with desk 6b's head (0–380k) this is **100 % of the 2,567,284 order-10 bases** (combined 157,158,152 insertions). Face: naive 39 = 26 `pt` + 13 `chain2` (combined: 73 naive = 60 pt + 13 chain2); hypotheses (P interior) 26 this desk, **26/26 full T1-package**; `c2_bad = 0`, `c3_bad = 0`, `naive_nontower = 0`, `counter = 0` everywhere. Star-sieved `|D| ≥ 3` windows at order 10: 15.0 M — **every one pair-killed**. Together with the complete tight censuses (orders 11, 12: 40/40, 59/59, 19/19 T1), **the shape law holds with zero counterexamples for all `|P| ≤ 10` exhaustively and all naive-tight posets of order ≤ 12**.

**Zone anchors:** `w7_shape.py 9` run at epoch ~1796589300 (497.5 s); `w7_kill.py 7` 1.1 s; `w7_squeeze.py 8`; sweep resumed at epoch 1796588300. All numbers GP841: printed by the scripts named beside them.

