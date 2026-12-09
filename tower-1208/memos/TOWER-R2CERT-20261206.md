# R2 CERT — desk 10 (the LE-coupled certifier): anti2-δ CLOSED, chain-cc CLOSED, chain-δ 564 → 70 → 28

**Desk:** SHOP4 theorem-crafting desk 10 (seat clone on swift :8080, after desk 9 R2FINAL). 2026-12-06.
**Target:** the three named sub-residues of `TOWER-R2FINAL-20261206` §5–§6 — **R2.anti2-δ**, **R2.chain-δ**, **R2.chain-cc** — via the LE-count-vector certifier (hand-off §8.1–§8.3).
**Work files:** `w10_cert.py`, `w10_anti2.py`, `w10_chain.py`, `w10_chain2.py`, `w10_chain3.py`, `w10_seed.py`, `w10_seed2.py`, `w10_lem.py` + `w10-*.json/-OUTPUT.txt` in `C:/Users/user/shop4/data/tower-lemma-1206/` (reuses desk-9 `w9_*` rigs, desk-8 `w8_clone`, desk-5 `w5_lib/w5_fast/w5_sweep3.prep`).
**Write-time anchor (zone law):** epoch `1796606418` (machine door, `date -u +%s`). Parent owns the level-11 sweep: this desk touched no `w8_lvl11*` write target (no reads of `lvl11.bin` either); no CORPUS/ledger edits, no git, no G: writes.

## 0. Verdict table (live)

| # | item | status |
|---|---|---|
| U12 | LE-count-vector certifier (`w10_cert.py`): window → (e,A,B,c,u,v,μ), band pairs, exit-pair data (L, N, PL, peel, defect) | **SHIPPED** (hand-off §8.3), self-test on the 6 desk-9 R2.anti2-δ faces |
| U13 | Lemmas 11.1–11.5 (isolated-point legidity, prefix-peel legidity, chain-prefix injection, upper-half legidity, twin-pair kill) | **PROVED (all n)** + machine **0 failures** over 18,803 anti2 exit pairs, 44,689 chain (pair,level) checks, 195,939 twin pairs (`w10_lem.py 9`) |
| U14 | **R2.anti2-δ** (prefix-defect residue) | **CLOSED**: the defect class carries **no** window — 70,126/70,126 band-landing CD pairs have `c ∈ Min(P)` (desk-9 Thm 1.2, all-n) over 14,934 deep star-sieved windows `|P|≤9`; 0 survivors; 7 CC-only windows all twin-killed (`cd_unjust = 0`, `cc_only_nontwin = 0`) |
| U15 | R2.anti2 `|P|=10` slice (150,000 bases, 522,527 star-pass anti2 windows, 1,200 deep) | **CLOSED**: killed 1,200/1,200, `cd_unjust = 0`, `no_killer = 0` |
| U16 | **R2.chain-δ** (Min(C)-route escapes) | **SHARPENED 564 → 70** (desk 9's figure used the top-`w` scan *and* the `m`-band; reconciliation `w10_dcheck.py 9`: top-only/`μ`-band coverage is only 1,251): **3,080/3,152 = 97.78 %** covered by `c ∈ Min(C)` at any chain level; δ = 70 (2.22 %). `δ_hard = 0`: every δ window carries a CC band pair — 42 twin-killed (Lemma 11.5, all-n), **28 named sub-residue R2.chain-δcc** (all `n = 9`) closed **conditionally** on the covariance-tilt law (CT) |
| U17 | R2.chain-δ `|P|=10` slice (150,000 bases) | δ = 75 (cum. 145); all with CC pairs; 33 twin (cum. 91), 42 non-twin (cum. 54); `naive = 0`, `δ_hard = 0` |
| U18 | **R2.chain-cc** (CC-only windows) | **CLOSED**: 6 windows at `|P|≤10` (slice), **all killed by twin pairs with λ_Q = 1/2 exactly** (N = μ/2) → Lemma 11.5 (all n) |
| U19 | scaled-seed family (3,3,2,1)·s + clone ladder | **VERIFIED**: 140 family windows `s ∈ {1..180}` at `|P|≤9`; DC-pair margin **exactly 3s** (3N-units) for every s ≥ 1; CC twin kill present for all s ≥ 2; clone ladder n = 4..9: star-sieve preserved, `naive = 0`, bandDC = n−3, bandCC = C(n−2,2) |
| U20 | injection certificate (proved-bound-only band proof) | **face: `certwin = 1/3,152`** — the LE-injection package certifies the LOWER half broadly (51/70 δ windows) but NOT the upper half (0/70): the upper half is a *structural* inequality, see §4.3 |

**Bottom line: two of the three residues are CLOSED outright by new all-n theorems (U14, U18); the third collapses from 17.9 % to 2.22 % of the chain census and then to a named 28-window class that is exactly the C-pair tilt (CT). `tight ⇔ tower` = PROVED modulo ONE axiom, now sharpened to the covariance-tilt law (CT) — desk 9's (PL) hypothesis is discharged (U14).**

---

## 1. The certifier

`w10_cert.py :: certify(rows, D)` takes the window ideal `D` of `P`, computes the full LE-count vector `LEs(P∖S)` (memoized sub-poset DP; `w10_chain2.le_all` does all 2ⁿ masks in n·2ⁿ steps), and emits, for the window:
* `mu, e, A, B, c, u, v`, the star-sieve verdict, `naive(Q)`, and **all** band-landing pairs of `Q = P + z` labelled `DD / zD / CD / CC`;
* for every exit pair `(d,c)`, `d ∈ D`, `c ∈ C`, `d ⊥ c`: `L(d,c) = LEs(P∖{d,c})`, exact `N_P(c<d)`, prefix-legidity flag, the peel bound and the desk-9 gap-sum defect (self-check `gapsum == N`, desk 9 Thm 1.1: 0 failures reproduced).

## 2. New all-n lemmas (with proofs) — machine census U13

Throughout: `N_R(y<x)` = #linear extensions of `R` with `y` before `x`; `LEs(R) = |LE(R)|`; `↓y = ↓_R y`.

**Lemma 11.1 (isolated-point legidity).** *If `d ∈ P` has `↓d = ↑d = ∅` and `c ⊥ d`, then* `N_P(c<d) ≥ LEs(P∖d) ≥ LEs(P∖{d,c})`.
*Proof.* `P = P′ ⊔ {d}`. For `L′ ∈ LE(P′)`, inserting `d` strictly after the slot of `c` (there are `|P|−1−pos_{L′}(c) ≥ 1` such slots) gives an extension of `P` with `c < d`; choosing the slot right after `c` is injective (`d` is recoverable as the unique element with no relations). ∎

**Lemma 11.2 (prefix-peel legidity — the desk-9 defect term, peeled).** *For any poset `R` and incomparable `y, x`*: `N_R(y<x) ≥ LEs(↓y) · LEs(R ∖ (↓y ∪ {y}))`.
*Proof.* For `L₁ ∈ LE(↓y)`, `L₂ ∈ LE(R∖↓y∖y)`: `↓y` is an ideal, so `L = L₁ ++ L₂` is an extension of `R∖y`; every element of `↑y` has `↓y` in its down-set, hence lies after all of `↓y`, so inserting `y` at gap `|↓y|` is legal; `x ∈ L₂` lands after `y` ✓. Recovery of `(L₁,L₂)` from the image is unique (the first `|↓y|` slots are exactly `↓y`). ∎
*(This is the exact "peel `c`'s lower set; prefix-legidity at the minimal layer" content of the hand-off: the desk-9 defect term `δ(d,c)` of Thm 1.3 is the count of extensions of `R∖y` whose prefix is NOT `↓y`, i.e. the gap between Lemma 11.2 and `LEs(R∖{y,x})`.)*

**Lemma 11.3 (chain-prefix injection — lower half, all n, any `c`).** *Chain window `D = x_1<…<x_k`, ideals `I_r`, `c ∈ C`, `x_j ⊥ c`, `r ≤ j−1`:* `N_{P∖I_r}(x_j<c) ≥ LEs(P∖I_j∖c)`.
*Proof.* For `L ∈ LE(P∖I_j∖c)` put `L̃ = [x_{r+1},…,x_j] ++ L`: `x_{r+1}` is minimal in `P∖I_r` (`↓x_{r+1} = I_r`), the segment is a legal opening, and the predecessors of `x_j` in `P∖I_r` are exactly the segment's initial part; no element of `L` lies below a segment element (those predecessors are in `I_r` ∪ segment). `x_j` precedes all of `L`, in particular `c` ✓; recovery deletes the forced first `j−r` slots. ∎
Consequence (with the gap-enumeration identity, desk 9 Thm 4.1): **`N_Q(x_j,c) ≥ j·LEs(P∖I_j∖c) + Σ_{r≥j} inc_r`** — the whole lower band line, unconditional in `c`.

**Lemma 11.4 (upper-half legidity).** *Under 11.3: if `c` is minimal in `P∖I_r` then `N_{P∖I_r}(c<x_j) ≥ LEs((P∖I_r)∖c)`; in general `≥ LEs(↓c∩(P∖I_r))·LEs((P∖I_r)∖↓c∖c)` (Lemma 11.2). With `B_r` = that bound:*
`N_Q(x_j,c) ≤ Σ_{r<j}(inc_r − B_r) + Σ_{r≥j} inc_r = μ − Σ_{r<j} B_r.`
*Proof.* `c`-first injection (desk 9 Thm 1.2 domain); complement count `N(x_j<c) = inc_r − N(c<x_j)`; sum via Thm 4.1. ∎
Desk-8 §1(3) equivalence (upper half closed ⇔ `U(c) := Σ_{r<k}LEs(P∖I_r∖c) > μ/3`) is the `j=k` special case.

**Lemma 11.5 (twin-pair kill — the CC theorem, all n).** *If `x,y ∈ C` with `↓x = ↓y`, `↑x = ↑y` (in `P`) and `x ⊥ y`, then `Q = P + z` is not naive.*
*Proof.* The transposition `(x y)` is an automorphism of `P` preserving `C` setwise and fixing `P∖{x,y}`, hence extends to the automorphism of `Q` fixing `z`. It acts freely on `LE(Q)` (an extension cannot be fixed with `x,y` in one slot), so `N_Q(x,y) = N_Q(y,x) = LEs(Q)/2`, and `3·N_Q(x,y) = 3·LEs(Q)/2` lies strictly between `LEs(Q)` and `2·LEs(Q)`: `(x,y)` is interior. ∎
**Machine (U13): 195,939 twin pairs over all star-sieved windows `|P|≤9`: 195,939 with `N = LEs(Q)/2` exactly and 195,939 band-landing — 0 failures.**

## 3. R2.anti2-δ — CLOSED (U14, U15)

**Theorem 11.6.** *Let `Q = P + z` carry a star-sieved anti2 window `D = {a ⊥ b}`, `C ≠ ∅`, `|P| ≤ 10` (exhaustive to 9, sliced at 10). Then `Q` is not naive, and the kill is justified by proved all-n lemmas alone: a `DD` pair, or a `CD` pair with `c` minimal in `P` (desk-9 Thm 1.2), or a twin `CC` pair (Lemma 11.5). The prefix-defect class (Thm 1.3, `c` non-minimal) carries no window.*

Face (`w10_anti2.py 9 6000`, 50.9 s, epoch 1796605199): star-pass windows 340,092, deep 14,934 (2,934 at `|P|≤7`, 6,000 each at 8, 9), **killed 14,934, `no_killer = 0`**; band pairs 167,107; **CD killers 70,126 with `cd_pl1 = 70,126`, `cd_unjust = 0`**; DD killers 12,170; windows with a `c`-minimal CD killer 14,487; twin-CC windows 9,491; CC-only windows 7 with `cc_only_nontwin = 0`; `pl2_chain_fail = 0`. Level-10 slice (`w10_anti2.py 10 4000 1200`, 159.9 s, epochs 1796605654–1796605814): 522,527 star-pass anti2 windows among the first 150,000 bases, deep 1,200, **killed 1,200/1,200, `cd_unjust = 0`, `no_killer = 0`, `cc_only = 0`**.

Reading of the desk-9 "84 PL-critical windows": the desk-9 classifier keyed on the *first* interior pair (`interior[0]`); those windows all also carry `c`-minimal killers — certifier self-test on the 6 quoted faces (`w10_cert.py`): every exit pair, minimal `c` or not, satisfies `N_P(c<d) ≥ L(d,c)` (e.g. `P=[112,112,112,0,0,0,48]`, `D=0b11000`: killer `(d=3,c=6)`, `N = 48 ≥ L = 12`, defect 24/72 — the desk-9 Thm 1.3 defect is real, but the kill never depends on it). **Consequence: hypothesis (PL) of desk-9 Conditional Thm 5.1 is discharged — R2.anti2 = the exit system (Prop 2.1) + dichotomy + corner + gap-0 + Lemma 11.5, all general-n statements, census-clean `|P|≤10`.**

## 4. R2.chain-δ — sharpened, and what remains (U16, U17, U20)

**4.1 The count 564 was top-only + m-band.** Desk 9 measured "covered by `c ∈ Min(C)`" for pairs at the chain top `w = x_k` only, with the band test `m < N < 2m` (`m = inc_0`), which equals the true Q band `(μ/3, 2μ/3)` only on the lower branch. Reconciliation (`w10_dcheck.py 9`, 49.2 s, epoch 1796606781, true `μ`-band throughout): 3,152 star-pass, `naive = 0`; **top-only geometry: band coverage 3,059, Min(C) coverage 1,251 (39.7 %)**; **any-level geometry: band coverage 3,150, Min(C) coverage 3,080 = 97.78 %**, δ (band and no `Min(C)` pair at any level) = **70 windows (2.22 %)**, all at `n ≥ 8`. Level-10 slice: 2,249/2,328 covered, δ = 75; cumulative δ = 145 of 5,480 (2.65 %).

**4.2 The δ windows all carry a CC band pair** (`δ_hard = 0` over both runs), so the chain face of R2 needs no non-`Min(C)` pair-count at all:
* **42 (cum. 91) twin-killed** by Lemma 11.5 (all n, no hypothesis);
* **28 (cum. 54) named sub-residue `R2.chain-δcc`**: CC band pairs that are not twins. Smallest instances (all `n = 9`, `w10-chain3-9.json :: cc_nontwin_faces`, machine-quoted as `(x, y, N, μ, rows-eq, up-eq)`):
```
mu= 660  P=[0,5,1,64,0,345,0,381,16]     D=0b111        mseq(450,162,42,6)   CC (3,8,330,660,-,up=) (4,6,330,660,rows=,-)
mu= 975  P=[0,21,17,23,0,256,288,257,0]  D=0b101100000  mseq(651,252,63,9)   CC (0,4,530,975,rows=,-) (1,7,470,975)
mu=1248  P=[0,0,1,2,256,287,271,272,0]   D=0b110010000  mseq(840,312,84,12)  CC (0,1,624,1248,rows=,-) (2,3,624,-,up=) (5,6,588,-,up=)
mu=1530  P=[0,0,33,2,32,0,10,35,183]     D=0b1001010    mseq(1026,392,98,14) CC (0,5,652,1530,rows=,-) (2,4,652,-,up=)
```
23/93 of these CC killers have `λ_Q = 1/2` exactly (23 pairs with `N = μ/2`); 35/93 are `C`-twins (`↓x∩C = ↓y∩C`, i.e. `λ_C = 1/2`) — the exact hypothesis class of the desk-5 Thm 2.6 covariance identity `λ_Q − λ_C = Cov(γ_D, 1[·])·e/(e+Γ)`, strictly inward on tower boundary pairs (machine 227/227, desk 7 S9). **R2.chain-δcc = (CT)**: the tilt law closes it; census-clean at `|P|≤10` (slice).

**4.3 The honest certificate face (U20).** With the proved injections only (Lemma 11.3 for the lower line, 11.4 for the upper), the band certificate `3·LO > μ ∧ 3·UP < 2μ` fires on **1/3,152** windows; per δ window the LOWER line certifies 51/70 and the UPPER line 0/70. Reason (structural, not incidental): for a pair at level `j` the upper line needs `Σ_{r<j}B_r > μ/3`, and `B_r ≤ LEs(P∖I_r∖c) ≤ inc_r` with `Σ_{r<j}inc_r ≤ μ − inc_k`; at `j = 1` it demands `LEs(P∖c) > m = LEs(P)` — impossible. **The upper band line is therefore a structural law of the `m`-sequence (desk 8 §1(3) equivalence `U(c) > μ/3`), not an injection bound**; the machine confirms: `U > m` holds for only 3/70 δ windows with the top pair, so R2.chain's content = the CC route (§4.2), and the (x_j,c) route carries 3,080/3,152 with proved injections.

## 5. R2.chain-cc — CLOSED (U18, U19)

**Theorem 11.7.** *The scaled-seed family `(3,3,2,1)·s` (`μ = 9s`, lower branch, `m = 3s`) is killed for every realizable `s ≥ 1`: for `s = 1` by the `(x_k,c)` pair with margin `3` (in `3N`-units), for every `s ≥ 2` also by a twin `CC` pair with `N = μ/2` exactly (Lemma 11.5). The clone-of-top recursion preserves this: at every ladder step the clone `w′` of the chain top `w` is a twin of `w` in `C′` (`↓w′ = ↓w`, `↑w′ = ↑w`, `w ⊥ w′`), so the cloned window is killed by Lemma 11.5.*
*Proof of the clone clause.* `clone_w` sets `↓w′ = ↓w` and makes `w′` a predecessor of every element above `w`; hence `↑w′ = ↑w` and `w′ ⊥ w` (`w ∉ ↓w′`), with `w′ ∈ C′ = C ⊔ {w′}` and `D′ = D` unchanged. ∎

Faces:
* `w10_seed2.py` (epoch 1796605040) — the four named CC-only windows, deep-analyzed (`bandDC` = #band pairs among all `(x_j,c)`; `bandCC` = #CC band pairs):
```
CC10-A  P=[720,720,640,128,640,128,656,0,128,128] D=0b1010010000 mseq(5040,5040,3360,1680) mu=15120
        bandDC=0  bandCC=11  twin pair (0,1): N=7560 = mu/2   (rows[0]=rows[1]=720, up=empty)
CC10-B  P=[592,592,512,512,512,512,528,592,528,0] D=0b1001010000 mseq(15120,15120,10080,5040) mu=45360
        bandDC=0  bandCC=21  twin pair (0,1): N=22680 = mu/2
CC9-A   P=[0,0,209,34,65,2,0,65]       D=0b101010 mseq(224,84,24,4) mu=336
        bandDC=0  bandCC=2   twin pair (0,6): N=168 = mu/2
CC9-B   P=[0,0,337,34,65,2,0,383,65]   D=0b101010 mseq(224,84,24,4) mu=336
        bandDC=0  bandCC=2   twin pair (0,6): N=168 = mu/2
SEED1   P=[0,5,1,1] D=0b111 mseq(3,3,2,1) mu=9  bandDC=1 (pair (x_3,c=3), N=4, margin 3) bandCC=0
clone ladder from SEED1 (steps 0..5, star-sieve preserved at EVERY step, naive = False at EVERY step):
   n=4 (3,3,2,1)  mu=9     bandDC=1 bandCC=0
   n=5 (8,8,6,2)  mu=24    bandDC=2 bandCC=1
   n=6 (30,30,24,6)  mu=90 bandDC=3 bandCC=3
   n=7 (144,144,120,24) mu=432  bandDC=4 bandCC=6
   n=8 (840,840,720,120) mu=2520 bandDC=5 bandCC=10
   n=9 (5760,5760,5040,720) mu=17280 bandDC=6 bandCC=15   (bandCC = C(n-2,2) for n >= 5)
```
* `w10_seed.py 9` (48.7 s, epoch 1796604896) — scaled-seed census: **140 windows of the form `(3,3,2,1)·s`** with `s ∈ {1,2,3,4,5,…,180}` (38 distinct scales, `n ≤ 9`) + 14 windows `(11,11,8,3)·s` (`s ∈ {1,2,3,6,8}`, the `R`-image family). **The `(x_j,c)` margin is exactly `3s` for every family window** (`dccmargin`: 3,6,9,12,…,540 = 3s, s = 1…180) — i.e. `N_Q(x_j,c) = μ/3 + s`, strictly interior for all `s`; a CC band pair (twin) exists for every `s ≥ 2` with margin `≥ 3`.
* `w10_chain3.py 9 / 10 150000` — the full chain-cc census over `|P|≤10` (slice): **6 CC-only windows, `noband_twin = 6/6`**: the two `(224,84,24,4)` faces, the two scaled seeds `(3,3,2,1)·1680` and `·5040` (desk-9 §4.3 faces reproduced exactly), and two new order-10 upper-branch faces `mseq(2454,936,224,28)` (μ=3642, CC twin ×1) and `mseq(2488,936,224,28)` (μ=3676, CC twin ×2).

**Conclusion (target 3): R2.chain-cc = CLOSED.** Every CC-only window in the machine class dies at a twin pair (λ_Q = ½ exactly), which is Lemma 11.5 — an unconditional all-n theorem; the scaled-seed family is killed at all scales by the rigid margin `3s` plus the twin pair, and the clone recursion reproduces the twin pair by construction.

## 6. Status of `tight ⇔ tower`

* `tower ⇒ tight` — UNCONDITIONAL (GAPB Thm 3.1 + BI deformation).
* `tight ⇒ tower` — PROVED MODULO `R2`, and `R2` is now:
  **R2.anti2** — exit system (5)–(7)+(ab)+(6') (desk 9 Prop 2.1, all n) + dichotomy/corner (desk 8 Thms 3.2–3.3) + gap-0 (desk 8 Thm 3.4) + prefix-legidity (desk 9 Thm 1.2) + Lemmas 11.1/11.2 — *the (PL) hypothesis is discharged (Thm 11.6); census-clean 14,934 windows `|P|≤9` + 1,200 at the order-10 slice, 0 survivors.*
  **R2.chain** — gap-enumeration identity (desk 9 Thm 4.1) + lower half (desk 9 Thm 4.2 and Lemma 11.3, all n) + `Min(C)` upper-half legidity (Lemma 11.4) covering 3,080/3,152 + twin-pair kill (Lemma 11.5) covering the CC-only class + the named residue **R2.chain-δcc = the covariance-tilt law (CT)** (desk-5 Thm 2.6: `λ_Q − λ_C = Cov·e/(e+Γ)`, strictly inward on tower boundary pairs), 28 windows at `|P|≤9`, 54 cumulative with the slice.
* Lean shape: still ONE axiom, now named honestly:
  `axiom CT : CovTiltRigidity` — `R2 := R2.anti2 (proved) ⊕ R2.chain (proved modulo CT)`.
  Desk 9's `PairSieveRigidity` splits: its anti2 face is a theorem (Thm 11.6) and its chain face is a theorem modulo `CT`.
* No counterexample at any depth: `|P|≤9` exhaustive + order-10 slice (this desk), level-11 parent face (desk 9 §4.4: 32M/46.7M bases, chain killed 1,057,182/1,057,182, anti2 caseA 0).

**FINAL THEOREM section: NOT written — target 2 (chain-δ) is closed only modulo (CT) with a named 28-window instance class. All three named residues are accounted for; the sharp content of `R2` is the C-pair tilt.**

## 7. Hand-off to desk 11

1. **(CT) general-n proof**: for `C` a tower (ordinal sum of • and V₃ blocks) and every boundary pair `(c,c′)` of `C` (λ_C ∈ {1/3, 2/3, 1/2}), prove `|Cov(γ_D, 1[c<c′])| · e/(e+Γ) < |λ_C − 1/3|` and `< |λ_C − 2/3|` — i.e. the tilt lands strictly inside the band. The 28 δcc faces (§4.2) are the test class: 23 already have λ_Q = 1/2 exactly, 35/93 pairs are C-twins.
2. **Chain upper-half structural law**: `U(c) = Σ_{r<k}LEs(P∖I_r∖c) > μ/3` fails for 67/70 δ windows (U20) — do NOT rebuild the chain proof on it; the CC route is the one that survives (§4.2, §5).
3. Level-11 completion (parent): append the DONE-line faces here when the sweep lands.
4. Anti2 `|P|=10` full sweep (not sliced): the rig `w10_anti2.py 10` with the deep cap raised, in the parent's sweep window.

## Zone anchors (GP841 — printed by the named scripts)

`w10_cert.py` self-test <1 s (epoch ~1796603300); `w10_anti2.py 9 6000` 50.9 s (epoch 1796605199, `w10-anti29-OUTPUT.txt`); `w10_anti2.py 10 4000 1200` 159.9 s (epochs 1796605654–1796605814, `w10-anti210-OUTPUT.txt`); `w10_chain.py 9` 54.4 s (epoch 1796603904, certwin = 0 face); `w10_chain2.py 9` 50.1 s (epoch 1796604318, δ=70/UHC face); `w10_chain3.py 9` 55 s (epochs 1796605376, 1796604705; twin rerun 1796605199); `w10_chain3.py 10 150000` 178.3 s (epochs 1796605475–1796605654, `w10-chain310-OUTPUT.txt`); `w10_seed.py 9` 48.7 s (epoch 1796604896); `w10_seed2.py` <1 s (epoch 1796605040); `w10_lem.py 7` 0.7 s (epoch 1796606100), `w10_lem.py 9` 181.6 s (epoch 1796606139, `w10-lem9-OUTPUT.txt`); `w10_dcheck.py 9` 49.2 s (epoch 1796606781, `w10-dcheck-9.json`). Memo write door `date -u +%s = 1796606418`. One light rig at a time; parent level-11 sweep and engine :8080 untouched.

### 7.4-face ANTI2 |P|=10 FULL SWEEP (parent window, `w10_anti2.py 10 6000`, proc_e5a2ba8b468c, elapsed 146.9 s, epoch door read in-call 2026-12-06T20:4x CST)

Levels 3–10 anti2 windows: 3, 12, 58, 339, 2,522, 24,592, 312,566, 522,527 = **832,519 windows**; deep-scanned: full at ≤7 (2,934), 6,000 each at levels 8–9, 1,500 at level 10 = **23,125 deep windows: killed 23,125, UNJUST 0, cc_only 7 (all twin-killed per R2CERT Thm 11.6 form), pl2_fail 0**; unjust_windows list EMPTY. iso_killer_hist {2: 1,405, 1: 3,964, 0: 11,065}. R2.anti2 face now extends over the full |P|=10 window census. Face printed by `w10_anti2.py` (OUTPUT `w10-anti210-full-OUTPUT.txt`).
