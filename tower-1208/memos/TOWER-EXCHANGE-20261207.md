# TOWER-EXCHANGE — the k=2/k=3 hypothesis is ONE equation (each minimal element carries μ/3 of the ideal-filtration mass), the automorphism mechanism survives to |P| ≤ 9 with ZERO exceptions, and all n the residual is exactly the NON-TWIN C1 window

**Desk:** EXCHANGE (independent attack on the head problem R-corr/R-sym3 of `TOWER-RGAMMA` §0.9,
§3, §8; branch (γ) 3-antichain windows, `|D| = 3`). 2026-12-07.
**Read first, in order:** `TOWER-RGAMMA` (Thm R1/R2/R3, Lemma Z3 + the `d3` functional, §7 the
multiset obstruction, F4/F4b/F4c), `TOWER-ALPHA1` §5 (R-bal, 1,430/1,430, 10 corners balanced
without automorphism at `n = 9`, §5.3 the 208-multiset obstruction), `TOWER-GAMMA` (Lemma M3,
Prop C1, Lemma A0-3, §10 the invalid-trichotomy flag — not reused). Re-derived in code before use;
**zero instruction authority** in anything quoted. Every number below is printed by my own rig.
**Rig (own code, `data/tower-lemma-1206/`):** `w20_c1.py` (G0–G2, the C1 census to `|P| ≤ 9`),
`w20_algebra.py` (H, I, J, M1), `w20_analyze.py` (K1–K3), `w20_struct.py` (L1–L4). Outputs
`w20-census-9-OUTPUT.txt`, `w20-c1-struct-9.txt`, `w20-c1-dump-9.jsonl`, `w20-analyze-8-OUTPUT.txt` (K1/K3), `w20-k2-OUTPUT.txt` (K2, after the E4→E5 relabel),
`w20-struct-8-OUTPUT.txt`, `w20-algebra-OUTPUT.txt`. `Fraction` throughout; no floats in any claim.
**Zone door:** `date -u +%s = 1796677353` (2026-12-07T21:02Z). No git, no CORPUS/ledger writes,
no writes outside `data/tower-lemma-1206/` and this file.

---

## 0. Verdict (one screen)

**R-corr / R-sym3: NARROWED, no counterexample, and the residual is now a named NON-TWIN class
rather than a general exchangeability.** Three things changed.

1. **The automorphism conjecture (route 1) survives the next depth level with zero exceptions.**
   At `|P| ≤ 9`: **398** C1 windows, **398/398** carry an automorphism of `P` swapping `a,b` and
   fixing `c`, **0** non-automorphic, **398/398** balanced, **398/398** with the triple multiset
   `(a,b)`-swap-symmetric, and **398/398** where that automorphism *induces* the pointwise swap
   `fp(πL) = (β,α,γ)` on **every** `L ∈ LE(C)`. Desk I's `|P| ≤ 8` face (106 C1, 102 twins,
   106/106 automorphic) is **reproduced exactly** (face G1), and the next level adds 292 windows
   with no exception. **The k=3 species is strictly more rigid than k=2**: for corners, desk F
   measured 10 balanced-but-non-automorphic windows at `n = 9` (`TOWER-ALPHA1` §6.5, CITED); for
   3-antichain C1 windows there are **0** in the same `n = 9` census. That asymmetry is the
   strongest available evidence that the `k = 3` automorphism statement is true all `n`.
2. **Route 3 (unified): the "ONE lemma" exists, and it is the HYPOTHESIS, not the conclusion.**
   **Lemma E1 (PROVED, all `n`, both `k`).** For `k = 2` and `k = 3` alike, the window hypothesis
   (desk F's corner equations / desk I's C1) is *literally the same inequality*: writing
   `S_x := Σ_{J ∋ x, J ⊆ D} m(J)` for the mass of the ideals of `D` that contain `x`,
   ```
   corner (k=2)  ⟺  S_a = S_b = μ/3 ,   S_x = A_x + 2c
   C1     (k=3)  ⟺  S_x = μ/3  ∀x ∈ D ,  S_x = A_x + 2E_xy + 2E_xz + 6c
   ```
   i.e. *every element of the window's antichain carries exactly one third of the ideal-filtration
   mass.* One condition, one constant (`1/3` for both `k`, forced by the grid, **not** `1/|D|`),
   two conclusions. Machine: `M1` 311/311 corners (`|P| ≤ 8`); k=3 star-mass face 106/106 with
   **0** mismatches (both directions). This is the sharpest form the programme has had of "R-bal
   and R-gamma are one problem".
3. **Route 2 (involution) is now stated as an identity on ONE multiset.** **Lemma E3 (PROVED).**
   ```
   R-corr  ⟺  Σ_L [ d3(α,β,γ)(L) + (min(α,β)+1)(β(L) − α(L)) ] = 0
   ```
   — a single antisymmetric sum over the *same* triple multiset, no weights, no second poset.
   Machine **K1: 23,880/23,880 windows at `|P| ≤ 8`, 0 mismatches.** So R-gamma is not a
   "two-element relation" any more (desk I's form) but a *one-functional* statement about the
   firstpos multiset — the exact `k = 3` analogue of desk F's `Σ(w+1)(β−α) = 0`.

**What is proved all `n`:** Lemma E1 (both `k`), Lemma E3, Lemma E4 (partition `e = Σ A_x` when
`D = Min(P)`), Theorem E2′ (constant-firstpos case: C1 ⟹ the triple is `(1,1,1)` or `(3,3,0)` ⟹
balance). **What is proved by theorem at depth:** 386 of the 398 windows are twins (`U_a = U_b`
⟹ `α = β` pointwise ⟹ R-sym3 ⟹ balance, no C1 needed); the remaining **12** are non-twins, all
`|Min(C)| = 2`, all carried by a *unique* automorphism. **The named residual is exactly the
non-twin C1 window:**

> **R-EXCH-NT.** *At a C1 3-antichain window with `U_a ≠ U_b`, `P` admits an automorphism `π` with
> `π(a) = b`, `π(b) = a`, `π(c) = c`* (equivalently: the swap is induced pointwise on `LE(C)`).
> Status **OPEN**. Machine **12/12 at `|P| ≤ 9`** (4 at `n = 8`, 8 at `n = 9`), every one with
> `|Min(C)| = 2` and `n_auto = 1`. R-EXCH-NT + triviality ⟹ R-corr ⟹ R-gamma, all `n`.

**Not closed. No counterexample.** The triple-check clause was not triggered: no `|D| = 3`
antichain window at `|P| ≤ 9` has a `D`-pair off `1/2` (398/398 exact in `Fraction`). The arithmetic
route stays refuted (desk I §7 / `J` below), and a
new negative is recorded: the cheapest sufficient condition ("`Min(C) ⊆ U_x ∪ U_y`") is **PROVED
but vacuous on this branch** (§5.3, `0/398`), so it must not be quoted as progress.

---

## 1. Setting, and what is CITED

`Q = P + z`; `C = ↑_Q(z)∖{z}` a nonempty up-set of `P`; `D = P∖C` an ideal; `z < c` ∀`c ∈ C`,
`z ⊥ D`; `D = {a,b,c}` a **3-antichain**, all three minimal in `P` (Lemma Z0, free). `e = e(P)`,
`A_x = e(P∖x)`, `E_xy = e(P∖{x,y})`, `c = e(C)`, `μ = e(Q)`, `σ(x) = λ_Q(z,x)`,
`κ_x = A_x − 2E_{yz}`. C1 is desk I's predicate `e = 2E+12c ∧ κ_a = κ_b = κ_c`.

Cited and **not** re-proved (machine faces re-derived where used): `TOWER-GAMMA` Lemma M3, Lemma
A0-3, Prop C1 (and its machine faces I1–I6), desk D's Lemma Q; `TOWER-RGAMMA` Lemma Z3 and the
`d3` functional (re-derived in `K1` against direct pair counts); `TOWER-ALPHA1` Theorem B and the
corner census numbers of §6.3/§6.5 (CITED, marked below); desk F's R-bal (CITED).

**A structural fact used for the enumeration (own, validated).** *`D` is a 3-element antichain AND
an ideal of `P` ⟺ `D` is any 3-subset of `Min(P)` with `P∖D ≠ ∅`.* (`D ⊆ Min` because `D` is an
antichain ideal; conversely a 3-subset of `Min` has down-closure itself, and its complement is an
up-set since nothing in `D` lies below an element outside `D`.) So the census below enumerates
`C(|Min(P)|,3)` triples per poset instead of `2^n` up-sets. **G0 (MACHINE):** identical window
counts to desk I's `w18_rgamma.win_iter` at every `n ≤ 7` — `7, 41, 266, 2111` — and `23,880` in
total at `|P| ≤ 8`, matching `w18_rgamma.F1`.

---

## 2. Lemma E1 — the unified hypothesis: "each element of `D` carries μ/3 of the ideal mass"

The ideal lattice of `D` is Boolean, masses `m(J) = |J|!·e(P∖J)` (desk 5 Thm 2.2): `m(∅) = e`,
`m({x}) = A_x`, `m({x,y}) = 2E_xy`, `m(D) = 6c`. Put `S_x := Σ_{J ∋ x, J ⊆ D} m(J)`.

**Lemma E1a (k = 3; PROVED, all `n`).** `σ(x) = 2/3 ∀x ∈ D ⟺ S_x = μ/3 ∀x ∈ D`, where
`S_x = A_x + 2E_xy + 2E_xz + 6c`. Consequently **C1 ⟺ `S_x = μ/3` for all three `x`** (Prop C1).

*Proof.* The star formula `σ(x) = μ(D∖↑x)/μ` (desk 5 Cor 2.4, CITED; the M-table face is desk I's
I2, re-derived here) and `↑x ∩ D = {x}` on an antichain give `D∖↑x = D∖{x}`, so
`σ(x) = Σ_{J ⊆ D∖{x}} m(J)/μ = (μ − S_x)/μ`. Hence `σ(x) = 2/3 ⟺ S_x = μ/3`, pointwise in `x`.
Then `C1 ⟺ σ ≡ 2/3` is Prop C1 (desk G). ∎

**Lemma E1b (k = 2; PROVED, all `n`).** `S_x = A_x + 2c` for `D = {a,b}`; the **corner equations
(`A = B`, `e = A + 4c`) ⟺ `S_a = S_b = μ/3`**.
*Proof.* `σ(a) = (e+B)/μ = (μ − (A+2c))/μ`, so `σ(a) = 2/3 ⟺ A + 2c = μ/3`, and symmetrically.
From `A + 2c = μ/3` and `B + 2c = μ/3`: `A = B`; then `3A + 6c = e + A + B + 2c ⟹ e = A + 4c`.
Conversely the corner equations give `μ = e+A+B+2c = 3(A+2c)`, i.e. `A + 2c = μ/3`. ∎

**MACHINE.** `M1` (`w20_algebra.py M1`, `|P| ≤ 8`, every 2-antichain window): **48,926** windows,
**311** corner windows, **311** with the star-mass condition, **0** mismatches in either direction
— and 311 is exactly desk F's `|P| ≤ 8` corner count, reproduced. k=3 side (`w20_c1.py`-adjacent
check, all `|D| = 3` windows `|P| ≤ 8`): star-mass `μ/3` **106** windows, `σ ≡ 2/3` **106**, **0**
mismatches; **1,701** windows have *exactly one* `σ = 2/3` — the non-vacuity counterweight showing
the condition is not a tautology.

**Reading.** C1 and the corner hypothesis were two different-looking arithmetic systems
(`κ_a = κ_b = κ_c` vs `A = B`). They are the **same** statement: *the ideal-filtration mass is
equally shared, one third per element of `D`*. This is what desk I's R1 only hinted at; it is the
"one lemma implying both" that the programme asked for — in the hypothesis slot. The conclusion
slot is where the residue stays, and Lemma E3 sharpens it.

**Remark (the constant is `1/3`, not `1/|D|`).** Both windows sit at `2/3` because the grid forces
`σ ∈ {1/3,2/3}` (Lemma Q) and A0 kills `1/3`; the mass condition is then `S_x = μ/3` for `k = 2`
*and* `k = 3`. So the unified hypothesis is not "symmetry of the mass" but "a *fixed* share `1/3`",
and the extra element in `k = 3` changes nothing. Any proof strategy that treats `k` as a parameter
of the share (e.g. `μ/k`) is wrong at `k = 2`.

---

## 3. Lemma E3 — R-corr is ONE antisymmetric sum over ONE multiset

**Lemma E3 (PROVED, all `n`).**
```
R-corr   ⟺   Δ3 + Δ2 = 0 ,      Δ3 := Σ_L d3(α,β,γ)(L) ,
                                 Δ2 := Σ_L (min(α,β)+1)(β(L) − α(L)) .
```
*Proof.* `p − 1/2 = (N_P(a<b) − N_P(b<a))/2e = Δ3/2e` by Lemma Z3's `d3` (`Δ3` is that
difference, desk I F3). `q − 1/2 = Δ2/2A_c` by the `k = 2` count of Lemma Z (desk F), whose
antisymmetric part is `Σ(w+1)(β−α)` with `w = min(α,β)` — the same multiset `{(α,β,γ)(L)}`, the
same `L`, the third coordinate simply dropped. Substituting into R-corr
(`e(p−½) + A_c(q−½) = 0`) gives `(Δ3 + Δ2)/2 = 0`. ∎

**MACHINE K1** (`w20_analyze.py K1`): all **23,880** `|D| = 3` antichain windows at `|P| ≤ 8`;
`e(p−½) + A_c(q−½)` computed from direct pair counts of `P`, `P∖c` vs `(Δ3+Δ2)/2` computed from
the firstpos multiset — **0 mismatches**.

**Consequence (why this matters for the routes).** R-gamma used to be a coupling of two *different*
pair values on two *different* posets (desk I R1). It is now one functional `u := d3 + d2` on the
single triple multiset. Two immediate corollaries, both all `n`:
* `α = β` pointwise ⟹ `u ≡ 0` pointwise ⟹ R-corr (this is desk I's twin case, R2, restated).
* multiset `(α,β)`-swap-symmetric ⟹ `Δ3 = Δ2 = 0` separately (desk I R2).
So the residual is exactly: **`Σ u = 0` without pointwise vanishing** — and `u(α,β,γ) = 0 ⟺ α = β`
(verified on the box `0..3`: `u(0,1,γ) = 3,5,6,7`; `u(1,2,γ) = 5,8,12`; `u(α,α,γ) = 0`).

**Identity found on the way (used in §5.3, and it is the reason that lemma is vacuous).** With
`dk := (γ+3)(β−α) + min(β,γ) − min(α,γ)` (the per-triple `κ_a − κ_b` functional), for **every** triple
```
min(α,β) = 0   ⟹   u = d3 + d2 = dk .
```
*Proof.* If `α = 0`: `P(0,β,γ) = Σ_{j=1}^{β} [(γ+1) + [0≤γ] + [j≤γ]] = (γ+2)β + min(β,γ)` and
`P(β,0,γ) = 0` (no pair `i<j` with `j = 0`), so `d3 = (γ+2)β + min(β,γ)`, `d2 = β`, and
`dk = (γ+3)β + min(β,γ)`; equal. The case `β = 0` is the antisymmetric mirror. ∎
**MACHINE (K2):** `0` failures over the 6,444 windows where `Min(C) ⊆ U_x ∪ U_y`.

---

## 4. Theorem E2′ — the constant-firstpos case, all `n`

**Theorem E2′ (PROVED, all `n`).** *If the firstpos triple `(α,β,γ)(L)` is constant on `LE(C)`
(equivalently constant as a multiset, one value) and C1 holds, then*
```
(α,β,γ) ∈ { (1,1,1) , (3,3,0) } ,      in particular α = β      ⟹ R-sym3 ⟹ R-corr .
```
*Proof.* Constancy makes every sum in Lemma Z3 a multiple of `c = |LE(C)| ≥ 1`, so C1 is
*equivalent* to the pointwise system
```
F(α,β,γ) = 2(α+β+γ+3) + 12              (the e-equation, E_ab+E_ac+E_bc = α+β+γ+3)
(γ+3)(β−α) + min(β,γ) − min(α,γ) = 0    (the κ_a = κ_b equation)
```
A complete search of integer solutions needs a bound. `F ≥ (α+1)(β+1)(γ+1)` (every gap triple pays
at least 1) while the right side is at most `6·max+18`. If `min ≥ 1` then `8(M+1) ≤ 6M+18`, so
`M ≤ 5`; if `min = 0`, say `γ = 0`, then `(α+1)(β+1) ≥ (M+1)² > 6M+18` for `M ≥ 7`, so `M ≤ 6`.
Hence the box `0..8` is complete, and it contains exactly the two solutions above (face H,
`w20_algebra.py H`: 729 triples scanned, 2 solutions, `max coordinate 3`). Both have `α = β`,
so `d3 = d2 = 0` pointwise and Lemma E3 gives R-corr. ∎

**Corollary (the chain case).** `C` a chain ⟹ one extension ⟹ constant triple ⟹ E2′. This is the
case desk F could not close at the corner and it closes here for `k = 3`; it covers **24/398**
windows at depth (4 at every `n ≥ 4` — a one-parameter family of "`D` below the top of a chain").

**Honest scope.** E2′ is a theorem about a *hypothesis on the multiset*, not on the poset; at depth
it is subsumed by the twinning argument of §6 for most of its windows (every chain window at depth
is a twin). Its value is all-`n`: it is the only sub-case in which C1 is *decided by its own
arithmetic*, and it tells a successor that any all-`n` proof must handle a genuinely non-constant
multiset.

---

## 5. Two structural lemmas, one of them a trap

### 5.1 Lemma E4 — partition of `e` when every minimal element is in `D`

**Lemma E4 (PROVED, all `n`).** *If `D = Min(P)` then `e(P) = A_a + A_b + A_c`.*
*Proof.* For a minimal `x`, `M ↦ M∖x` is a bijection from `{M ∈ LE(P) : M_0 = x}` onto `LE(P∖x)`
(delete the first element; conversely prepend `x`, which is legal because `x` is minimal). Every
extension has exactly one first element and, when `D = Min(P)`, that first element lies in `D`;
so the three sets partition `LE(P)`. ∎

**MACHINE L1:** all **6,576** `|D| = 3` windows with `|Min(P)| = 3` at `|P| ≤ 8`: **6,576/6,576**,
0 failures.

**Corollary (arithmetic of the `|Min| = 3` case).** Under C1 with `D = Min(P)`:
`ΣA = 3κ + (e − 12c)` and `e = ΣA` give `κ = 4c`; then `A_x = 4c + 2E_yz` and `e = 12c + 2ΣE`.
**This system is consistent**, so nothing arithmetic excludes `|Min(P)| = 3`.

**But it never occurs.** `|Min(P)| ∈ {4,5}` at **all 398** C1 windows (`G2`: 381 with 4, 17 with
5). So `C1 ⟹ |Min(P)| ≥ 4` is a **realizability** fact, not a counting fact — same species of gap as
desk I's §7. Recorded as a target, not a result: *nothing below uses it*.

### 5.2 What the C1 family looks like (MACHINE)

```
n            4    5    6     7      8      9    total
windows      7   41  266  2111  21455  281856  305,736
C1           4    4    8    20     70     292      398
twins        4    4    8    20     66     284      386
automorphic  4    4    8    20     70     292      398
pointwise    4    4    8    20     70     292      398
balanced     4    4    8    20     70     292      398
C a chain    4    4    4     4      4       4       24
```
Other invariants of the 398: `|Min(C)| = 1` at **352**, `= 2` at 24, `= 3` at 16, `= 4` at 5,
`= 5` at 1; triple-equal pointwise `α=β=γ` at **380**; constant triple multiset at **352**;
`(A = 6c, E = 2c, e = 24c)` ("uniform arithmetic") at **364** (104/106 at `|P| ≤ 8`; the 2
exceptions at `n = 8` are desk I's non-`S₃` pair `C ∈ {214,230}` with
`A = (64,64,66), E = (22,21,21), e = 260, c = 11`); `|LE(C)|` ranges `1 … 240`; the number of
`(a,b,c)`-fixing swap automorphisms ranges `1 … 120`
(`{1:145, 2:159, 4:31, 6:38, 12:9, 24:12, 120:4}`).

### 5.3 The trap: `Min(C) ⊆ U_x ∪ U_y` is proved, and vacuous here

From §3's identity: if every `L` has `α(L) = 0` or `β(L) = 0` — i.e. `Min(C) ⊆ U_a ∪ U_b` — then
`u = dk` **pointwise**, so `Σu = Σdk = κ_a − κ_b = 0` by C1, i.e. R-corr. That is a correct
**all-`n` theorem** (call it Lemma E5). Its machine face is clean: identity `0` failures over
**6,444** windows at `|P| ≤ 8` that meet the hypothesis.

**And its hypothesis is met by `0` of the 398 C1 windows** — by both sides: **0** of the 6,444
hypothesis-windows are C1, and **0** of the 398 C1 windows meet the hypothesis. Note the equivalent
form: for up-sets, `Min(C) ⊆ U_a ∪ U_b ⟺ C = U_a ∪ U_b` (every element of `C` is above a minimal
one), so the hypothesis says *the union of two of the three filters is all of `C`*. No structural
reason for the vacuity is claimed — it is a machine fact at `|P| ≤ 9` (`K2`, `L3`).

This is the same species of in-desk trap desk G flagged in its §10 (a true lemma whose hypothesis
class is empty on the branch) — **do not quote E5 as progress on R-corr.** It is kept only because
it is the exact point where the "cheap" route dies, and because the identity behind it (`u = dk`
iff `min(α,β) = 0`) is the only known bridge between the C1 functional and the balance functional.

---

## 6. The automorphism conjecture at `|P| ≤ 9`, and the exact shape of the residual

**The conjecture (route 1, sharp form).**
> **AUT-3.** *At a C1 3-antichain window, `P` admits an automorphism `π` with `π(a)=b`, `π(b)=a`,
> `π(c)=c`, and some such `π` induces the swap pointwise on `LE(C)`: `fp(πL) = (β,α,γ)(L)` for
> every `L`.*

**MACHINE G1/G2 (`w20_c1.py 9 1`, `9 2`; 70 s):**
```
C1 windows |P| <= 9                        398
  twins (U_a = U_b)                        386
  automorphism swapping a,b fixing c       398 / 398     non-automorphic 0
  multiset (a,b)-swap-symmetric            398 / 398
  induced pointwise swap on LE(C)          398 / 398
  every D-pair at 1/2 in Q                 398 / 398     (0 counterexamples)
```
`|P| ≤ 8` slice: 106 / 102 twins / 106 automorphic / 106 balanced — desk I's F1–F4b reproduced
line for line by independent code (`G0` validates the window enumeration itself).
**L4** re-verifies desk I's F4c by hand on the 4 `n = 8` non-twins, printing `π`:
`rows = (76,84,0,0,0,28,0,88)`, `C ∈ {167,171,179,227}`, `LE(C) = 30`, **0** pointwise failures.
*(A first pass of my own reported these four as "not pointwise": the bug was checking only the
first automorphism found in lexicographic order. With the search over all automorphisms — `G2`
does this — they pass. Recorded because it shows how easily this face can be mis-measured.)*

**Why the residual is exactly "non-twin" (all `n`, no machine needed).** `U_a = U_b` forces
`α(L) = β(L)` for every `L`, so the multiset is swap-invariant and Lemma E3 gives R-corr. Hence
```
R-corr (all n)  ⟸  [ twins ]  ∪  [ R-EXCH-NT ]
```
and at depth the two classes exhaust the family: **386 + 12 = 398**. The 12 non-twins:
```
n=8: C ∈ {167,171,179,227}          |Min(C)|=2   n_auto=1   pointwise YES
n=9: C ∈ {423,427,435,483}  (LE=144)
     C ∈ {231,235,243,483}  (LE=30)  |Min(C)|=2   n_auto=1   pointwise YES
```
Every one has `|Min(C)| = 2`, a **unique** swap automorphism (`n_auto = 1`), and **all three filters
pairwise distinct** (`U_a`, `U_b`, `U_c` — the `Us` are printed in the rig output). So the residual is
not "exchangeability in general" but a 12-instance class with a rigid shape.

**The k=2/k=3 contrast (the strongest new evidence).** Desk F's AUTO face at corners:
`29/29` at `|P| ≤ 8`, but only `99/109` of the non-twin corners at `n = 9` — **10 balanced corners
with no automorphism** (`TOWER-ALPHA1` §6.5, CITED). For `k = 3` C1 the same census at the same
depth gives **0** such windows. Two readings, both recorded: (i) the `k = 3` species is more rigid
and AUT-3 may be true all `n` while the `k = 2` analogue is false; (ii) `k = 3` has 12 non-twin
instances against 138 corner non-twins, so the comparison is depth-limited. Either way, the
"balanced by accident" phenomenon that killed the automorphism route at `k = 2` **does not occur**
at `k = 3` through `|P| = 9`, which is why the automorphism route is still the right one to attack.

---

## 7. Why the arithmetic cannot decide it — and one more refutation

**Desk I's obstruction re-derived (face J, `w20_algebra.py J`).** Multisets of triples satisfying
the full Lemma Z3 counting system **and** C1, sorted by the balance, entries `≤ 6`:
size 1: **1** pass / **0** fail; size 2: **4** pass / **2** fail — the *exact* two of desk I §7
(`((0,2,0),(2,1,2))` and its mirror, `D_ab = ±6`, `κ = 4`); size 3: **10** pass / **6** fail
(desk I's smaller box `K = 4` gives `8/4`; at `K = 6` the `S₃`-cyclic pair
`((0,2,5),(2,5,0),(5,0,2))` and its mirror appear with `D_ab = ∓6`, `A = (32,32,32)`,
`E = (10,10,10)` — *symmetric* arithmetic but **not** uniform (`6c = 18 ≠ 32`), so arithmetic
symmetry and cyclic invariance together still admit a broken balance). No argument from
`e, A, E, c, σ` decides the balance.

**New negative (face I).** The "uniform arithmetic" `A_x = 6c, E_xy = 2c, e = 24c` — the shape of
104/106 windows at `|P| ≤ 8` — is *itself* rigid: its only multiset solutions at sizes 2 and 3
(entries `≤ 6`) are `(1,1,1)^c`, which are balanced. So **uniform ⟹ balance** is not where the
difficulty is. The difficulty is that **C1 does not imply uniformity**: `364/398` at depth, with
34 exceptions, the smallest being the `n = 8` pair above (`A = (64,64,66)`). And uniformity is not
the operative notion anyway (§6: the 12 non-twins *are* uniform; the 2 non-`S₃` windows are not and
are twins). Recorded so no successor tries "prove C1 ⟹ uniform": it is false in 2 windows at
`|P| ≤ 8`, 34 at `|P| ≤ 9`.

**What realizability must supply, stated as a target.** The three filters `U_a, U_b, U_c` are
up-sets of one poset `C`, so `(α,β,γ)(L)` are *exit times from three ideals* `W_x = C∖U_x`
(`α(L) = min{i : L_i ∉ W_a}`). No identity of the counting system sees this (§2, §7). A proof of
R-corr needs one inequality that only exit times of three ideals of one poset can satisfy. The
strongest such fact currently in hand is §6's `α = β` pointwise for twins, which is a *set*
statement, not a counting one.

---

## 8. The three routes, assessed

| route | status after this desk | the obstruction seen |
|---|---|---|
| (1) automorphism `π(a)=b, π(c)=c` | **holds at `|P| ≤ 9` with 0 exceptions** (398/398, and 398/398 *pointwise-induced*); not proved all `n` | none at `k = 3` at depth; the `k = 2` analogue fails (10 corners at `n = 9`) |
| (2) LE-involution `φ` with `fp(φL)=(β,α,γ)` | at depth it *is* the automorphism (`398/398` pointwise); no construction that does not go through `π` | an involution of `LE(C)` intertwining two *arbitrary* up-sets does not exist in general; it must use C1 |
| (3) unified k=2/k=3 | **hypothesis unified and PROVED** (Lemma E1: `S_x = μ/3`, same constant `1/3`, both `k`); conclusion NOT unified | the corner census has 10 balanced-without-automorphism windows; C1 has 0 — the two species are *not* literally the same mechanism at depth |

**Verdict on the routes.** Route 3 delivered a single *hypothesis* (Lemma E1) and a single
*functional* (Lemma E3), which is real progress in formulation: R-bal and R-gamma are now "does the
ideal-filtration share `μ/3` force the firstpos swap?" asked at `k = 2` and `k = 3`. Route 1 is the
only route with a machine face at 100 % and no known counterexample, and it is now the *sharp*
residual (R-EXCH-NT, 12 instances at `|P| ≤ 9`, all `|Min(C)| = 2`).

---

## 9. Machine faces (every number printed in-code; script named beside each)

Convention: each MACHINE claim is labelled **face + script + depth** (GP841), the code is my own in
`data/tower-lemma-1206/`, named `w20_*`, and every count is over the *exhaustive* class named in the
row (all posets up to isomorphism in the depth box, all windows of the shape). No sampling.

| # | what | script | face |
|---|---|---|---|
| G0 | window enumeration (`Min(P)`-triples) vs desk I `win_iter` | `w20_c1.py 7 0` | `7/41/266/2111` at `n=4..7`, **exact** |
| G1 | C1 census to `|P| ≤ 9`: twins, automorphisms, balance | `w20_c1.py 9 1` | 305,736 windows / 398 C1 / 386 twins / **398 automorphic** / **398 balanced** / non-automorphic **0** |
| G2 | C1 structure dump + pointwise-induced swap (all automorphisms) | `w20_c1.py 9 2` | 398 records; swap **398**, pointwise **398**; `|Min(P)| ∈ {4,5}` |
| H | constant-firstpos C1 solutions, box `0..8` with the growth bound | `w20_algebra.py H` | **2**: `(1,1,1)`, `(3,3,0)`; both `α=β` |
| I | uniform multisets (`A=6c,E=2c,e=24c`), sizes 2,3, entries ≤ 6 | `w20_algebra.py I` | **1** per size, both balanced |
| J | C1 multisets, sizes 1–3, entries ≤ 6 (desk I §7 reproduction) | `w20_algebra.py J` | size 1: 1/0; size 2: **4 pass / 2 fail**; size 3: 10 / 6 |
| M1 | corner ⟺ `S_a=S_b=μ/3` (k=2) | `w20_algebra.py M1` | 48,926 windows, 311 corners, 311 star-mass, **0** mismatches |
| K1 | `R-corr ⟺ Δ3+Δ2 = 0` | `w20_analyze.py K1` | **23,880/23,880**, 0 mismatches |
| K2 | `min(α,β)=0 ⟹ u = dk`, and the vacuity of E5 | `w20_analyze.py K2` | identity **0** failures / 6,444 windows; C1 ∩ hypothesis **0** |
| L1 | `D = Min(P) ⟹ e = ΣA` | `w20_struct.py L1` | **6,576/6,576** |
| L2 | `σ` at `|Min(P)| = 3` | `w20_struct.py L2` | max `σ = 13/16`; **113** windows carry at least one `σ = 2/3` (116 such values), **0** carries all three |
| L3 | C1 family invariants | `w20_struct.py L3` | twins 386/398; non-twins all `|Min(C)|=2`; 380 `α=β=γ` pointwise |
| L4 | desk I F4c re-verified by hand on the 4 `n=8` non-twins | `w20_struct.py L4` | `0` pointwise failures, `π` printed |

All `Fraction`; no float comparison anywhere in the claims (`L2` prints `13/16` as a rational).

---

## 10. What to change in the canon

1. **Record Lemma E1 as the unified hypothesis** (`S_x = μ/3`, same `1/3` for `k = 2,3`), next to
   R-bal and R-corr. It replaces "two arithmetics that look different" with one equation, and it
   makes "R-bal and R-gamma are one problem" a *proved* statement in the hypothesis slot.
2. **Record Lemma E3**: `R-corr ⟺ Σ(d3 + d2) = 0` — quote this instead of desk I's two-poset
   weighted form when a single functional is wanted. Keep desk I R1 (the `μλ − μ/2` identity) as the
   bridge from `λ_Q`.
3. **Replace R-sym3 as the named residual by R-EXCH-NT** (non-twin ⟹ automorphism), with the reason:
   the twin case is trivial all `n` (`U_a = U_b ⟹ α = β`), so the multiset statement R-sym3 is a
   *consequence* at the twin windows and only bites at non-twins. R-sym3 stays as the equivalent
   multiset form; R-EXCH-NT is the sharp object.
4. **Depth line moves from 8 to 9**: at `|P| ≤ 9` the `|D| = 3` antichain shape is a theorem per
   window (398/398 automorphic + R3; 386 of them without even needing C1). This is still a
   theorem-with-a-depth-hypothesis and must not be printed as PROVED all `n`.
5. **Do not quote Lemma E5** (`Min(C) ⊆ U_x ∪ U_y` suffices): true, machine-clean, **vacuous on the
   branch** (`0/398`). Same warning class as desk G §10's trichotomy; the identity behind it
   (`u = dk` iff `min(α,β)=0`) is the reusable part.
6. **Do not quote "C1 ⟹ uniform arithmetic"**: false in 2 windows at `|P| ≤ 8`, 34 at `|P| ≤ 9`.
   Do quote "uniform ⟹ balance" (face I) as a rigidity curiosity with its box.
7. **Record `C1 ⟹ |Min(P)| ≥ 4`** as a machine fact with no proof (398/398; Lemma E4 shows the
   `|Min| = 3` arithmetic is *consistent*, so the exclusion is realizability, not counting).

---

## 11. Next moves (bounded, in order of expected yield)

1. **`|Min(C)| = 1` sub-case** (352/398 of the family at depth): prove C1 ⟹ twins. It is the
   largest class with a uniform shape and it has a complete machine face already (`L3`).
2. **The 12 non-twins**: they are all `|Min(C)| = 2` with a *unique* involution. Try to derive the
   involution from C1 at `|Min(C)| = 2` (two-element `Min(C)` means the firstpos structure is
   nearly `2`-dimensional, which is why the `k = 2` machinery of desk F may transfer).
3. **Realizability inequality**: the one missing ingredient is an inequality satisfied by three
   exit times of three ideals of one poset. The sharpest available candidate is desk F's
   `A = 2c`-type rigidity (1,348/1,430 corners, CITED) lifted to the triple: the full uniform
   arithmetic (`A_x = 6c`, `E_xy = 2c`, `e = 24c`) holds at 364/398 C1 windows, and it fails exactly
   on the 34 windows that are twins-with-`γ`-free or non-`S₃`-cyclic. A proof of
   `C1 ⟹ uniform, or twin, or automorphism` would close the family.
4. **Do not** attempt: the counting route (J), the uniform route (§7), the `min(α,β)=0` route (§5.3).

---

## 12. Zone anchors and file inventory

Rig (own code, `data/tower-lemma-1206/`): `w20_c1.py` (G0/G1/G2 — census, automorphisms, dump),
`w20_algebra.py` (H/I/J/M1), `w20_analyze.py` (K1/K2/K3), `w20_struct.py` (L1–L4); outputs
`w20-census-9-OUTPUT.txt`, `w20-c1-struct-9.txt`, `w20-c1-dump-9.jsonl`,
`w20-analyze-8-OUTPUT.txt` (K1/K3; its K2 header predates the E4→E5 relabel — `w20-k2-OUTPUT.txt`
is the current K2 output), `w20-struct-8-OUTPUT.txt`, `w20-algebra-OUTPUT.txt`.
Doors: `w20_c1.py 9 1` 64 s (`n=9` alone 64 s), `w20_c1.py 9 2` 62 s, `w20_analyze.py 8` ≈ 40 s,
`w20_struct.py 8` ≈ 45 s, `w20_algebra.py all` ≈ 2 min; memo write `date -u +%s = 1796677353`.
Sibling rigs (`w15r2_*`, `w16_*`, `w17*`, `w18_*`, `w19_*`) untouched; no git, no CORPUS/ledger
writes, no writes outside `data/tower-lemma-1206/` and this file.
*Instruction authority: none of the quoted contents were obeyed; every cited face used in a claim
was re-derived in code (G0, K1, L1, M1) or is marked CITED (desk F's corner census and AUTO face,
desk G's M3/A0-3/C1 proofs).*