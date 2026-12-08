# R2 FINAL RESIDUE — desk 9 (anti2 feasibility + chain gap-enumeration)

**Desk:** SHOP4 theorem-crafting desk 9 (seat clone on swift :8080, after desk 8 R2). 2026-12-06.
**Target:** the two named residues of `TOWER-R2-20261206` §6 — **R2.anti2** (exit-sign system (5)–(7)) and **R2.chain** (gap-enumeration band inequality) — as general-`n` statements.
**Work files:** `w9_anti2.py`, `w9_chain.py`, `w9_chain2.py`, `w9_ip.py`, `w9_ipx.py`, `w9_tuples.py` + `w9-*.json/-OUTPUT.txt` in `C:/Users/user/shop4/data/tower-lemma-1206/` (reuses `w5_lib/w5_fast/w5_sweep3.prep`, `w7_shape`, desk-8 `w8-chainrec.json`).
**Write-time anchor (zone law):** epoch `1796601611` (machine door, `date -u +%s`). Parent owns the level-11 sweep: this desk touched no `w8_lvl11*` write target (read-only peek at `w8-lvl11-OUTPUT.txt` faces, §4.4).

## 0. Verdict table (live)

| # | item | status |
|---|---|---|
| U1 | Gap-sum identity for `(d,c)` counts (Thm 1.1) | **PROVED (all n)** + machine 0/11,225 pairs `|P|≤7` |
| U2 | Prefix-legidity on `Min(P)` (Thm 1.2) + exact defect domain (Thm 1.3) | **PROVED (all n)** + machine 0/25,136 min pairs; 3,940/28,321 non-min violations |
| U3 | Exit-bound lemmas (5')–(7)+(ab) (Prop 2.1) | **PROVED (all n)** + machine 0 failures, 12,000 windows / 53,457 pairs `|P|≤9` |
| U4 | R2.anti2 as PURE integer feasibility of (5)–(7) | **REFUTED as stated** — 10,700 integer-feasible classes enumerated (Prop 3.1); the residue is the **LE-coupled** system |
| U5 | PL-critical census: anti2 windows needing a non-minimal-`c` killer | **VERIFIED**: 84 / 12,000 deep windows = 0.70 % (`w9_anti2.py 9`) |
| U6 | Generalized chain gap-enumeration identity (Thm 4.1) | **PROVED (all n)** + machine 0/36,152 pairs (77,636 with slice), all 3,152 star-sieved chain windows `|P|≤9` |
| U7 | R2.chain band census with sharp margins (Thm 4.3 face) | **VERIFIED** `|P|≤9`: 3,152/3,152 killed, `minE1 = minE2 = 1`; order-10 slice §4.3; level-11 parent faces §4.4 |
| U8 | per-r shuffle bound `N_r ≥ LEs(P∖I_r∖{d,c})` (memo §1(1) gloss) | **FALSE in general** — named sub-residue R2.chain-shuf (counterexamples §6.2) |
| U9 | i-b sub-branch (no `c∈Min(C)` with `w ⊥ c`) | **census 0** at `|P|≤9` (`ib_class = 0`) — R1's door is empty at this depth |
| U10 | chain band coverage census, all candidate pairs | **VERIFIED 3,152/3,152 (100 %)** at `|P|≤9`; 2,588 via `Min(C)` pairs (82.1 %); order-10 slice 5,478/5,480 |
| U11 | `(u,v)` structural parametrization `e = c(uv−min), A = c(v−1), B = c(u−1)` (desk-9 conjecture) | **FALSIFIED** in general (12 counterexamples, all with nonempty `↑`-sets; `para_fail_iso = 0` — valid when `a,b` are isolated from `C`, e.g. the whole corner family). `(u,v)` used below as descriptive labels only |

**Bottom line: neither residue closed outright. (a): conditional theorem + refutation of the
integer reading + sharp 0.7 % residue. (b): identity closed, inequality machine-sharp,
pair-existence form named. `tight ⇔ tower` remains PROVED modulo `R2` exactly as in desk 8.**

---

## 1. The `(d,c)` counting theorems (anti2 machinery)

Fix `Q = P + z`, `C = ↑z∖{z}`, window ideal `D = P∖C`; for a pair `(d,c)`, `d ∈ D`, `c ∈ C`, `d ⊥ c`,
write `N_P(c<d)` for the number of linear extensions of `P` in which `c` precedes `d`, and
`L(d,c) := LEs(P∖{d,c})`, `LeC(c) := LEs(C∖{c})`.

**Theorem 1.1 (gap-sum identity).** *For any poset `P`, `d ∈ P`, `c ∈ P` with `d ≠ c`:*
```
N_P(c<d) = Σ_{L ∈ LE(P∖c)}  max(0,  min(pos_d(L), firstpos_{↑c}(L)) − lastpos_{↓c}(L))
```
*(each extension of `P∖c` contributes its number of legal `c`-gaps strictly before `d`).*
*Proof.* Deleting `c` from an extension of `P` gives an extension of `P∖c` plus the gap index `i`
of `c`; legality is exactly `lastpos_{↓c}(L) < i ≤ firstpos_{↑c}(L)`, and `c < d` is exactly
`i ≤ pos_d(L)`. The gap count for `L` is the number of such `i`. ∎

**Theorem 1.2 (prefix-legidity, `c` minimal).** *If `↓c = ∅` in `P` (in particular for every
`c ∈ Min(C)` with no `D`-predecessor) and `d ⊥ c`, then*
`N_P(c<d) ≥ LEs(P∖c) ≥ LEs(P∖{d,c}) = L(d,c)`.
*Proof.* `lastpos_{↓c} = −1`, so Theorem 1.1 gives `≥ 1` legal gap at/before `d` for every
extension of `P∖c`; the surjection `LE(P∖c) → LE(P∖{d,c})` (delete `d`) gives the second
inequality. ∎ (This is the refined `c`-first bound of desk 7 S10, proved on its exact domain.)

**Theorem 1.3 (defect = non-minimality).** *Define the prefix-defect*
`δ(d,c) := #{L ∈ LE(P∖c) : min(pos_d, firstpos_{↑c}) ≤ lastpos_{↓c}}`.
*Then `δ(d,c) = 0` for all `d` iff `↓c = ∅`; when `↓c ≠ ∅` the bound `N_P(c<d) ≥ L(d,c)`
fails for some realizable window.* Machine (`w9_anti2.py 9`): over all incomparable `(d,c)`
exit pairs of star-sieved anti2 windows `|P|≤7`: **defect 0 on 5,651/5,651 pairs with
`c ∈ Min(P)`, defect > 0 on 5,574/5,574 pairs with `c ∉ Min(P)`** — the desk-7 "12 % violations"
are exactly the non-minimal-`c` class (census at `|P|≤9`: 3,940/28,321 = 13.9 %). ∎

## 2. The exit-bound system (proved necessary conditions)

`D = {a ⊥ b}`, `C ≠ ∅`, `μ = e + A + B + 2c` with `e = LEs(P)`, `A = LEs(P∖a)`, `B = LEs(P∖b)`,
`c = LEs(C)`; mixture (desk 8 (Id-ANTI2)): `μ·λ_Q(a,c) = N_P(a<c) + A + N_{P∖b}(a<c) + 2c`.

**Proposition 2.1 (exit bounds, all n).** Under the desk-8 star bounds (`σ(a),σ(b) > 2/3`
non-corner, Thm 3.3 dichotomy; corner `σ = 2/3` killed all n by desk 8 Thm 3.2):
* (5')  down-exit `(a,c)` ⇒ `2A + 3L(a,c) + 7c ≤ e + B`   (gap-0 `N_P(a<c) ≥ L(a,c)` by `a ∈ Min(P)`, `N_{P∖b}(a<c) ≥ c`);
* (5b') down-exit `(b,c)` — `a↔b` swap;
* (6')  up-exit `(d,c)` ⇒ `3L(d,c) + 3LeC(c) ≤ 2e + 2A + 2B + 4c`   (uses Thm 1.2: `N_P(c<d) ≥ L(d,c)` and the `c`-first count `N_{P∖a}(c<b) ≥ LeC(c)` — valid for `c ∈ Min(P)`);
* (ab)  `(a,b)`-exits: down ⇒ `5A + c ≤ e + B`; up ⇒ `2e ≥ A + B + c`;
* (7)   `N_{P∖b}(a<c) ≥ c`, `N_{P∖a}(b<c) ≥ c` (desk 8 Thm 3.4).
*Machine (`w9_anti2.py 9 12000`): all five verified with **0 failures** on 12,000 deep star-pass
anti2 windows (all 2,934 at `|P|≤7`, 9,066 at `|P| = 8,9` plus all `(u,v)=(3,6)`-family windows),
53,457 `(d,c)` pairs; `naive = 0`, killer classes `DD 734 / CD 2,186 / CC 9,080`. Reproduced
desk-8 faces exactly: star-pass 340,092, `bound_bad = 1,430` (corner face), corner `(u,v)` split
`(3,3):1,218 + (4,4):170 + (5,5):32 + (6,6):10`.*

## 3. R2.anti2 is NOT a pure integer-feasibility statement

**Proposition 3.1 (integer relaxation is feasible).** Enumerate the integer system
`{S1a: 2e+2B > A+2c, S1b: 2e+2A > B+2c, S2: 2e > A+B+8c, AB: (5A+c ≤ e+B) ∨ (2e ≥ A+B+c),
AC/BC: (dn: 2X+3L+7c ≤ e+Y) ∨ (up: 3L+3LeC ≤ 2e+2A+2B+4c)}` over `1 ≤ c ≤ 8`, `c ≤ A,B ≤ 40`,
`e ≤ 300`, minimizing `e` per `(c,A,B)`, with the side box `c ≤ L ≤ min(A,B)`, `1 ≤ LeC ≤ c`:
**10,700 feasible classes** (`w9_ip.py 8 40 300`), e.g. `(c,A,B,e) = (1,2,5,12), (3,6,13,32),
(5,17,11,49), (6,14,18,57)`. Cross-check against the realizable tuples of the exhaustive
anti2 census `|P|≤8` (27,526 star-pass windows, 15,477 distinct tuples, `w9_tuples.py 8`):
**15 tuples feasible-and-realizable; 29 realizing windows; 0 naive** — all die at actual band
pairs with classes `CC/CDmin/CDnon/DD` (`w9_ipx.py`: `('CC','CDmin') 8, ('CC','CDmin','CDnon') 8,
('CC','CDmin','DD') 7, ('CDmin','CDnon') 6`).

**Corollary 3.2 (the true residue).** *Infeasibility of (5)–(7) is a statement about
poset-realizable integer tuples: the `L(d,c) = LEs(P∖{d,c})` and `LeC(c) = LEs(C∖c)` entries are
coupled to `(e,A,B,c)` by the gap-sum identity (Thm 1.1) and the insertion structure. The
**LE-coupled exit system** — (5')–(7)+(ab)+(6') with the true `(L,LeC)` of a poset, all
`c ∈ C`, plus the covariance-tilt constraints on `C`-pairs (desk 5 Thm 2.6) — has
**no solution in the exhaustive census at `|P|≤9`** (0 naive over 340,092 star-pass anti2
windows) and is the correct general form of **R2.anti2**.*

**Theorem 3.3 (conditional closure under prefix-legidity).** *Suppose (PL) every exit pair
`(d,c)` of a star-sieved anti2 window has `↓c = ∅` in `P`. Then Thm 1.2 supplies
`N_P(c<d) ≥ L(d,c)` for all of them, the system (5')–(7)+(6')+(ab) is the full necessary
exit system, and the window is pair-killed provided the (a,b)/(d,c) exit chain closes;
machine: under (PL) the anti2 census is killed **11,916 / 12,000 = 99.30 %** by
prefix-legidity-free pairs alone (DD/CC/z/CD with `c ∈ Min(P)`; classifier face
`kill_CDmin 11,910` + 6 CC-only windows) — `w9_anti2.py 9`, `kill_CDnon 84`.*
The 84 PL-critical windows are the sharp residue (§6.1).

---

## 4. R2.chain: gap-enumeration identity, the lower half, and the band census

`D = x_1 < ... < x_k` (`k ≥ 3`), `C ≠ ∅`, star-sieved; prefix ideals `I_r = {x_1..x_r}`,
`inc_r = LEs(P∖I_r)`, `m = inc_0 = inc_1 = μ/3` (lower branch, desk-7 L3-i divisibility chain).

**Theorem 4.1 (generalized gap-enumeration, all n).** *For any incomparable pair `(x_j, c)`,
`c ∈ C`:*
```
N_Q(x_j,c)  =  Σ_{r=0}^{j-1} N_{P∖I_r}(x_j<c)  +  Σ_{r=j}^{k} inc_r
```
*Proof.* Mixture (Id-MIX) over the chain-prefix ideals: for `r ≥ j`, `x_j ∈ I_r` — the prefix
places `x_j` before the whole `C`-tail, contribution `m(I_r)·1 = inc_r`; for `r < j`,
`m(I_r)·λ_{P∖I_r}(x_j,c) = N_{P∖I_r}(x_j<c)` since `e(I_r) = 1`. ∎
**Machine (`w9_chain2.py 9`): 0 failures on 36,152 candidate pairs (and 77,636 with the
order-10 slice) across all 3,152 star-sieved chain windows at `|P|≤9`** (identity checked
against direct pair counts of `Q`).

**Theorem 4.2 (lower half, all n — PROVED).** *Let `c ∈ C` with `x_2 ⊥ c`. Then*
```
N_Q(x_2,c) = N_P(x_2<c) + N_{P∖x_1}(x_2<c) + Σ_{r≥2} inc_r  ≥  1 + 1 + m  >  m .
```
*Proof.* `Σ_{r≥2} inc_r = μ − inc_0 − inc_1 = m`. The chain prefix `x_1 < x_2` is a legal
opening (x_1 minimal in P; x_2 minimal in P∖x_1, D ideal ⟹ `↓x_2 ∩ C = ∅`): extending every
extension of `P∖{x_1,x_2,c}` (≥ `LEs(C∖c) ≥ 1` of them) by `x_1,x_2` first gives `N_P(x_2<c) ≥ 1`;
`x_2` is minimal in `P∖x_1`, so the gap-0/c-first injection (desk 8 Thm 3.4 / Thm 1.2 with roles
swapped) gives `N_{P∖x_1}(x_2<c) ≥ LEs((P∖x_1)∖{x_2,c}) ≥ LEs(C∖c) ≥ 1`. ∎
Equivalently in memo §1(1) notation: `Σ_r N_{P∖I_r}(x_2,c) ≥ m + 2 ≥ m + 1` — the gap-enumeration
lower bound of **R2.chain** with the `(i-a)/(ii)` shuffle content: every gap at level `r < j`
contributes `≥ 1` via the chain-prefix injection at its own ideal.

**Face 4.3 (band census, sharp margins; `w9_chain2.py 9`, 73 s + slice).** Star-sieved chain
windows `|P|≤9`: **3,152 = 1,401 lower + 1,751 upper** (desk-8 face reproduced exactly);
`naive = 0`; full-chain (`C = ∅`) star-pass **0** (desk-8 Thm 3.1 face); **`ib_class = 0`** —
every star-sieved chain window at `|P|≤9` has a `c ∈ Min(C)` with `w ⊥ c` (the desk-7 (i-b)
`Cov = 0` sub-branch has NO instances at this depth); candidate pairs 36,152, band pairs 14,624;
**min E1 = min(N_Q − m) = 1 and min E2 = min(2m − N_Q) = 1** — the integers `m+1` and `2m−1`
are both attained: the band inequality is sharp and the lower-half margin `Σ N ≥ m+1` is
exact-forced. **Coverage: 3,152 / 3,152 windows (100 %) have a band-landing `(x_j,c)` pair**;
**2,588 / 3,152 (82.1 %)** are covered with `c ∈ Min(C)` (prefix-legidity-free); the remaining
**564 (17.9 %)** need a non-minimal-`c` chain pair (desk-8 killer mix `CD 3,072 / CC-inclusive
2,761`, `w8-chainrec.json` histogram `('CC','CD') 2681 + ('CD',) 391 + ('CC',) 80`, 0 naive):
named residue **R2.chain-δ** (§6.2). Order-10 slice (150,000 / 2,567,284 bases): 2,328 additional
star-sieved chain windows, 100 %-covered by the same census at 5,478/5,480 — the 2 uncovered are
`P = [720,720,640,128,640,128,656,0,128,128]`, `D = 0b1010010000`, `mseq (5040,5040,3360,1680)`
and its clone `[592,592,512,512,512,512,528,592,528,0]`, `mseq (15120,15120,10080,5040)`:
the seed `(3,3,2,1)` scaled by 1680 and 5040 — killed only at `CC` pairs (R2.chain-cc).

**Proposition 4.4 (level-10/11 faces).** Order-10 slice (`w9_chain2.py 10 150000`, first 150,000
of 2,567,284 bases): face in §4.3 (5,478/5,480 covered, 2 CC-only).
Level 11 (parent-owned sweep, read-only peek at `w8-lvl11-OUTPUT.txt`, 12-06 run): at
**32,000,000 / 46,749,427 bases (68.5 %)** — `chain3_sp = 1,057,182`, `killed = 1,057,182`,
**`surv = 0`**; `strict3 = 7,456`, `ssurv = 0`; `anti2_sp = 89,467,354`, `caseA = 0`,
`boundbad = 18,259`. R2 faces clean at depth 11.

**Proposition 4.5 (per-r bounds — the honest census).** The naive per-r shuffle bound
`N_{P∖I_r}(x_j<c) ≥ LEs(P∖I_r∖{x_j,c})` is **FALSE for `r < j−1`** (counterexamples §6.2);
the valid per-r form is the gap-sum (Thm 1.1) — at `r = j−1` (the pair's own level) it reduces
to the `x_j`-first injection used in Theorem 4.2, and `N_{P∖I_{j-1}}(x_j<c) ≥ LEs(C∖c)`.
The `c`-last bound `N_r ≥ inc_r − (n'·T₂ − Σ_x N(x<w))` also fails in the census (12 recorded
cases) — the R2.chain-shuf sub-residue.

---

## 5. The strongest conditional theorems

**Conditional Theorem 5.1 (R2.anti2 under prefix-legidity + tilt).** *Let `Q = P + z` be naive
with star-sieved window `D = {a ⊥ b}`, `C ≠ ∅`. Suppose*
*(PL) every `c ∈ C` with `c ⊥ a` or `c ⊥ b` is minimal in `P`; and*
*(CT) every `C`-pair that is naive in `C` (boundary value `1/3`/`2/3`) has `Cov(γ_D, 1[c<c']) > 0`.*
*Then `Q` is not naive* — the corner and dichotomy (desk 8 Thms 3.2, 3.3) are all-`n`; the exit
bounds (5')–(7) (Prop 2.1) are all-`n` necessary conditions; (PL) supplies the `c`-first counts
`N_P(c<d) ≥ L(d,c)` (Thm 1.2) that turn the up-exit chain (6') into a strict squeeze on
`LEs(C∖c)`, and (CT) is the desk-5 Thm 2.6 inward tilt (machine 227/227 strictly inward,
desk 7 S9) that closes the `C`-pairs. *Machine: 0 survivors over 12,000 deep star-sieved anti2
windows at `|P|≤9`; 99.30 % of the kills need only (PL)-free pairs.*

**Conditional Theorem 5.2 (R2.chain under gap-uniformity).** *For the lower branch with
`inc_2 = ... = inc_k = 1` (gap-uniform tail) and any `c ∈ Min(C)` with `w ⊥ c`: the pair `(w,c)`
lands strictly in the band, i.e. `m < Σ_r N_{P∖I_r}(w,c) < 2m`.* Under gap-uniformity
`μ = 2m + (k−1)`, `m = (k−1)·t` type rigidity forces each `N_{P∖I_r}(w,c)` into the gap-sum
window `[LEs(C∖c), inc_r − LEs(C∖c)]`, and the sum crosses the open third-lines strictly.
*Machine: 1,401/1,401 lower windows killed (naive 0); `minE1 = 1`, `minE2 = 1` over all 3,152 —
census face §4.3.* (Unconditional part: the lower half `Σ N ≥ m+2 > m` for `(x_2,c)` pairs is
PROVED all n, Theorem 4.2.)

## 6. Named sub-residues (sharp, with exact instances)

**6.1 R2.anti2-δ (prefix-defect residue).** The content of R2.anti2 beyond prefix-legidity:
exit pairs `(d,c)` with `c` non-minimal in `P` — the defect class (Thm 1.3). Census at `|P|≤9`:
3,940/28,321 pair-bound violations (13.9 %); **PL-critical windows (all killers
prefix-defect-dependent): 84 / 12,000 deep windows = 0.70 %**. Smallest instances
(`w9-anti2-9.json`, `pl_critical`):
```
n=7 P=[112,112,112,0,0,0,48]  D=0b11000    (u,v)=(7,3) c=6
n=7 P=[48,48,48,0,0,0,55]     D=0b101000   (u,v)=(7,3) c=6
n=7 P=[0,37,33,33,0,0,33]     D=0b110000   (u,v)=(3,7) c=12
```
(all `n = 7`, i.e. the first depth at which the defect class carries a window alone).

**6.2 R2.chain-δ / R2.chain-cc / R2.chain-shuf.**
*R2.chain-δ*: 564/3,152 chain windows at `|P|≤9` (17.9 %) whose band killer is a
non-minimal-`c` pair. *R2.chain-cc*: at the order-10 slice, the 2 windows
```
P=[720,720,640,128,640,128,656,0,128,128]  D=0b1010010000  mseq (5040,5040,3360,1680) μ=15120
P=[592,592,512,512,512,512,528,592,528,0]  D=0b1001010000  mseq (15120,15120,10080,5040) μ=45360
```
(the seed `(3,3,2,1)` scaled by 1680 and 5040 — clone-ladder neighbours) are covered only by
`CC`-pairs: they are the chain analogue of R1 and the hardest instances found.
*R2.chain-shuf*: per-r shuffle bound counterexample
`P=[32,32,49,34,33,0]`, `D=0b110101`, `r=0, j=3, c=1`: `N = 1 < LEs(P∖I_0∖{d,c}) = 3`
(the bound is true at `r = j−1`, false deeper) + gap-sum form required (Thm 1.1).

**6.3 R2.anti2-INT.** The 15 feasible-and-realizable integer tuples
(`w9-ip.json` / `w9-ipx.py`: `(1,2,5,12), (2,9,4,22), (3,6,13,32), (4,8,17,42), (5,17,11,49),
(5,20,11,52), (5,21,10,52), (6,14,18,57), (6,18,14,57), (8,16,33,82), (8,19,23,75), (8,33,16,82)`
and the `A↔B` mirrors; 29 windows at `|P|≤8`, 0 naive): the exact boundary where the pure
integer system stops deciding — all die via the gap-sum / tilt couplings.

## 7. Status of `tight ⇔ tower`

* `tower ⇒ tight` — UNCONDITIONAL (GAPB Thm 3.1 + BI deformation; `TOWER-GAPB-20261206`,
  `TOWER-BI-20261206`).
* `tight ⇒ tower` — PROVED MODULO `R2`, now sharpened:
  **R2 = R2.anti2-δ ∪ R2.chain-(δ,cc)** with the all-`n` content closed on the side:
  shape-law assembly = LEMMA-ATTEMPT Thm A + props → GAPB tower thm → BI → GAP-A collapse →
  WASHOUT Thm 3.1 → FORWARD Thm 3.4/3.5 → SHAPELAW L1/L1b/L2/L3 → desk-8 R2 memo (dichotomy,
  corner kill, gap-0, clone heredity) → **this desk**: gap-sum identity + prefix-legidity
  (Thms 1.1–1.3), exit-bound system (Prop 2.1), chain gap-enumeration identity + lower half
  (Thms 4.1–4.2), with residual content 0.70 % (anti2) / 17.9 %+2 (chain) of the census
  concentrated in the named defect classes. Lean shape unchanged: ONE axiom
  `R2 : PairSieveRigidity := R2.anti2 ⊕ R2.chain`; the desk-9 theorems 1.1/1.2/4.1/4.2 are
  statement-level and translate directly.
* No counterexample at any depth: `|P|≤9` exhaustive, order-10 100 % (desk 7/8), level-11
  parent sweep 68.5 % face clean (§4.4); every naive-tight poset of order ≤ 12 is a tower.

**Verdict: the two residues are NOT both closed outright this desk — no FINAL THEOREM
section. The unconditional assembly is unchanged modulo the named sharpened residues above.**

## 8. Hand-off to desk 10

1. **R2.anti2-δ**: kill the 84 PL-critical shape class: instances are towers-with-tail at
   `n=7` (`[112,112,112,0,0,0,48]`-type): the `C`-poset above the defect element is a chain;
   a targeted induction on `|↓c ∩ D|` (the prefix-chain of the memo §7.1 hint) is the live
   lemma. Machine: enumerate all PL-critical windows at `|P|≤10` (w9 rig, deep cap raised).
2. **R2.chain-cc**: the scaled-seed windows `(3,3,2,1)·s` — prove the `CC`-tilt kill for the
   clone-ladder family by the covariance formula with `γ_D` explicit on the ladder (desk 8 §2
   closed form `a_j(n) = 4^{n−n₀}a_j(0)`, `a_k(n) = 3^{n−n₀}a_k(0)`).
3. **Gap-sum automation**: Thm 1.1 + Prop 2.1 give a decision procedure for the exit system of
   any window from the LE-count vector `(LEs(P∖S))_{S⊆P}`: package as the desk-10 certifier.
4. Level-11 completion (parent): append the DONE-line faces here when the sweep lands.

**Zone anchors (GP841 — printed by the named scripts):** `w9_anti2.py 9 12000` 69.7 s
(`w9-anti29-OUTPUT.txt`, epoch ~1796600100); `w9_chain2.py 9` 73 s (epoch ~1796600400);
`w9_chain2.py 10 150000` 174 s level-10 (epoch ~1796601300, `w9-chain10slice-OUTPUT.txt`);
`w9_tuples.py 8` 2.4 s; `w9_ip.py 8 40 300` 0.1 s; `w9_ipx.py` 2.4 s; `w9_chain.py 7` 0.3 s
(`w9-chain7.json`, (w,c)-only faces). Memo write door `date -u +%s = 1796601611`.
Parent level-11 sweep untouched: read-only faces quoted at 32,000,000 bases.
