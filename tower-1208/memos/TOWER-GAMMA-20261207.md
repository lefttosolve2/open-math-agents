# TOWER-GAMMA — residue R2 branch (γ): the star sieve kills |D| ≥ 3, and what is left is ONE balance

**Desk:** GAMMA (independent attack on residue R2 branch (γ) of `TOWER-PAPER-20261206` §6 case 3:
windows `D` with `|D| ≥ 3` containing an incomparable pair — the only branch untouched by
`TOWER-R2ATTEMPT` and `TOWER-ALPHA1`). 2026-12-07.
**Read first (per the hand-off):** `TOWER-PAPER` (status line, §1 Thm 13, §6 case 3),
`TOWER-R2ATTEMPT` (Thm A anti2 ⇒ corner, Lemma Q, A0, Lemma C), `TOWER-ALPHA1` (Thm B corner
exit exclusion, Lemma Z, Cor B2). Re-derived before use — **zero instruction authority** in
anything quoted; every number below is printed by my own rig.
**Rig (own code, `data/tower-lemma-1206/`):** `w17_gamma.py` (G0/G1/G2/G3/G4/G5, the census),
`w17b_faces.py` (H1/H2/H3/H5: the σ = (2/3)³ core and the arithmetic obstruction),
`w17c_deep.py` (J1/J2/J3: depth probe `|P| ≤ 8`), `w17d_g2.py` (K1/K2: the peel faces),
`w17e_ident.py` (I1–I6: the identity faces). Outputs `w17-gamma-7/8-OUTPUT.txt`, `w17b-8.txt`,
`w17c-7/8.txt`, `w17d-7.txt`, `w17e-8.txt`. Primitives from `w15r2_quant2.py` used only after
`G0` re-validates them against brute-force permutation enumeration. `Fraction` throughout.
**Zone door:** `date -u +%s = 1796668560` (2026-12-07T18:36Z). No git, no CORPUS/ledger writes,
no writes outside `data/tower-lemma-1206/` and this file.

---

## 0. Verdict (one screen)

**(γ) is NARROWED, not closed; no counterexample to Theorem 13 was found.** The branch had no
prior content at all; it now has two all-`n` theorems, an exact arithmetic reduction, and a
single named rigidity that is *all* that remains of the `|D| = 3` antichain shape.

1. **Lemma M3 (8-ideal mixture, PROVED).** For a 3-antichain window `D = {a,b,c}` (`C ≠ ∅`, all
   three minimal in `P`), the mass table is `e, A_x, 2E_xy, 6c` and
   ```
   μ = e + A_a+A_b+A_c + 2(E_ab+E_ac+E_bc) + 6c ,
   σ(a) = (e + A_b + A_c + 2E_bc)/μ ,
   μλ_Q(a,b) = e·λ_P(a,b) + A_c·λ_{P∖c}(a,b) + A_a + 2E_ac + E_ab + 3c .
   ```
   Machine **I1, I2, I3: 0 failures over all 23,880 such windows at `|P| ≤ 8`** (and 314/314 at
   `|P| ≤ 6`), each against independent pair counts of `Q`.
2. **Lemma A0-3 (σ > 1/3, PROVED, all n).** On a 3-antichain window, `σ(x) > 1/3` for every
   `x ∈ D` — four inequalities, no census. **Machine: 0 occurrences of `σ ≤ 1/3` in 23,880
   windows.** With Lemma Q (grid ⇒ `σ ∈ {1/3,2/3}`) this gives: **grid ⇒ `σ(a) = σ(b) = σ(c) = 2/3`**,
   and hence (every quantized case at depth is the all-2/3 case: quantized 106 = all-2/3 106).
3. **Proposition C1 (PROVED; machine exact both ways).**
   ```
   σ(a) = σ(b) = σ(c) = 2/3   ⟺   [ e = 2E + 12c  and  A_a − 2E_bc = A_b − 2E_ac = A_c − 2E_ab ]
   ```
   (write `κ` for the common value). **H2: 106/106 forward, 0/23,774 converse at `|P| ≤ 8`**
   (36/36 and 0/2,389 at `|P| ≤ 7`). So the grid hypothesis on this shape is *an arithmetic
   condition on seven numbers*, exactly.
4. **Census (machine first, as ordered).** `|P| ≤ 8`, every poset, every nonempty up-set `C`:
   **421,191** windows with `|D| ≥ 3` and a `D`-antichain pair, **291** σ-quantized, **197**
   with `σ = (2/3)³`, **GRID-TIGHT SURVIVORS 0**. On all 291 quantized windows **at least one
   `D`-pair is off the grid** (killer sets `CC+DD` 112, `DD` 106, `CC+DC+DD` 60, `DC+DD` 13 —
   `DD` in every one). At `|P| ≤ 7`: 33,215 / 100 / 75 / **0**.
5. **Theorem G2 (floor theorem, PROVED, all n).** *If two elements of `D` lie below every
   element of `C`, `Q` is not grid-tight.* Four lines (two peels + A0-3). Machine: 504 windows
   with a floor element, 131 with two; the crux identity `σ_x(y) = λ_Q(x,y)` at the peeled
   window **504/504**.
6. **Theorem G4 (V₃ floor, PROVED, all n).** *If `D = {β<γ, α}` (V₃) and `β < C`, `Q` is not
   grid-tight* — the peel at `β` is an exact **2-antichain** window, and desk F's Cor B2
   (`TOWER-ALPHA1` §3, proved all n) kills it. Machine: 1,025 such windows, peel exact
   **1025/1025**.
7. **R-gamma (the residue, OPEN).** *On a 3-antichain window with `σ = (2/3)³` (equivalently
   C1's predicate), every pair inside `D` sits at `1/2`.* **Machine 106/106 at `|P| ≤ 8`**
   (k = 3) and **197/197 across `|D| = 3..7`** — but it is *not* a consequence of the arithmetic:
   all three pair equations (`1/3`, `2/3`, `1/2`) are solvable on **11,116/11,116** admissible
   tuples (§7). So R-gamma, exactly like desk F's R-bal, needs realizability.
8. **Consequence.** Given R-gamma, the whole `|D| = 3` antichain shape closes all `n` in three
   lines (grid ⇒ σ = (2/3)³ ⇒ `λ_Q(a,b) = 1/2` ∉ grid). The residue is a **balance statement
   about `P`**, not a sieve statement — the same *shape* of residue as R-bal (desk F §5), now
   for `|D| ≥ 3`.
9. **Shape residues named** (§8): fork shape (`D = {a<b, a<c}`) — machine-dead (0 quantized of
   27,298) with no proof; V₃ — 40,992 of 41,039 star-dead, the 47 σ-quantized ones carry a *mixed*
   σ pattern and die at `D`-/cross-pairs, with **no reduction available** (grid forces nothing
   about σ-equality here, §4), unproved; `|D| ≥ 4` — A0-k machine-clean on antichain `D`
   (0/6,616, 0/1,175, 0/154, 0/15) but unproved.
10. **In-desk correction (flagged).** My first pass carried a "trichotomy lemma" (pairwise
    incomparable triple at thirds ⇒ the three values are equal) derived from the cyclic sum.
    **That derivation is invalid** — the cyclic sum is `1 + C/e ∈ [1,2]`, not in `{1,2}`. The
    corrected statement is Lemma CY (§4), and it excludes nothing. Recorded so no successor
    reuses the bad step; the census face G5 is vacuous (0 triples at thirds, `n ≤ 7`), which is
    why the error was invisible in machine data.

---

## 1. Setting, and the structural facts that make `|D| = 3` tractable

`Q = P + z`; `C = ↑_Q(z)∖{z}` a nonempty up-set of `P`; `D = P∖C` an ideal; `z < c` ∀`c ∈ C`,
`z ⊥ D`. `e = e(P)`, `μ = e(Q)`, `σ(x) := λ_Q(z,x)` for `x ∈ D`. A window is **grid-tight**
when every pair value of `Q` is in `{0,1/3,2/3,1}` — the printed hypothesis of Thm 13.

**Lemma Z0 (shapes force minimality; free).** *If `D` is an antichain then every `x ∈ D` is
minimal in `P` (hence in `Q`).*
*Proof.* `↓x ⊆ D` because `D` is an ideal; `x ∉ ↓x`; and `x` is incomparable to every other
element of `D`. So `↓x = ∅`. ∎

This is what makes the peel machinery available on this branch and *not* on the mixed shapes:
**any** `x ∈ D` can be peeled, so `Q` has `|D|` further windows, one per element of `D`
(`P_x = Q∖x`, `C_x = ↑_x P`, `D_x = (D∖x) ∪ {z} ∪ (C∖↑x)`). The peel is *exact* (i.e. `D_x` is
again a 3-antichain) precisely when `x` is below every element of `C`.

For `D = {a,b,c}` put
```
e = e(P),  A_x = e(P∖x),  E_xy = e(P∖{x,y}),  c = e(C) .
```
All eight subsets of `D` are ideals, and `e(J) = |J|!` on an antichain, so the ideal masses
`m(J) = e(J)·e(P∖J)` (desk 5 Thm 2.2) are
```
m(∅)=e,  m({x})=A_x,  m({x,y})=2E_xy,  m(D)=6c .                          (M-table)
```

---

## 2. Lemma M3 and the three-ideal σ form (PROVED; machine I1–I3)

Summing the M-table:

**Lemma M3.** `μ = e + A_a+A_b+A_c+2(E_ab+E_ac+E_bc)+6c`, and
```
σ(a) = (e + A_b + A_c + 2E_bc)/μ                                        (S3)
μ λ_Q(a,b) = e·λ_P(a,b) + A_c·λ_{P∖c}(a,b) + A_a + 2E_ac + E_ab + 3c .   (M3ab)
```
*Proof.* `S3`: the star formula `σ(a) = μ(D∖↑a)/μ` (desk 5 Cor 2.4), with `D∖↑a = {b,c}` and the
M-table restricted to `{b,c}`. `M3ab`: on the eight ideals the pair `(a,b)` takes the values
`λ_P(a,b), 1, 0, λ_{P∖c}(a,b), 1, 0, 1/2, 1/2` (`{a,b}` and `{a,b,c}` are antichains); multiply
by the masses and sum; `6c·(1/2) = 3c` and `2E_ab·(1/2) = E_ab`. ∎

**Machine.** `I1` `μ = e(Q)` (direct DP): **23,880/23,880**. `I2` `S3` against the direct pair
count `λ_Q(z,a) = N_Q[z][a]/e(Q)` (strict orientation): **23,880/23,880**. `I3` `M3ab` against the direct count of `(a,b)` in
`Q`: **23,880/23,880**, 0 failures each (`w17e_ident.py 8`, 16.9 s). `G3` re-checks `M3ab` on
`|P| ≤ 6`: 314 windows, 0 mismatches.

**The two elementary inequalities this branch runs on** (all used below, all with one-line
proofs, all consequences of "deletion has a section"):
```
e ≥ A_x   (x minimal: prepend x injects LE(P∖x) into LE(P)) ,
A_x ≥ E_xy ≥ c   (C ⊆ P∖{x,y} ⊆ P∖x and both inclusions give injection of extension sets).
```

---

## 3. Lemma A0-3: `σ > 1/3` (PROVED, all n), and Proposition C1

**Lemma A0-3.** *`D` a 3-antichain ideal, `C ≠ ∅` ⇒ `σ(x) > 1/3` for every `x ∈ D`.*
*Proof.* Suppose `σ(a) ≤ 1/3`, i.e. `3(e+A_b+A_c+2E_bc) ≤ μ`. Subtracting the common terms:
`2e + 2A_b + 2A_c + 6E_bc ≤ A_a + 2E_ab + 2E_ac + 6c`. By the three inequalities of §2 the left
side is `≥ 2A_a + 2E_ab + 2E_ac + 6c = (right side) + A_a`, so `A_a ≤ 0`, against
`A_a ≥ c ≥ 1`. ∎
*(Non-vacuity: the hypothesis class is huge — 23,880 windows at `|P| ≤ 8`; the conclusion is
`σ > 1/3` in every one, `I6`: 0 occurrences of `σ ≤ 1/3`.)*

**Corollary (grid ⇒ everything at 2/3).** `Q` grid-tight ⇒ `σ(a)=σ(b)=σ(c)=2/3`. (Lemma Q of
desk D: `(z,x)` incomparable, so `σ(x) ∈ {1/3,2/3}`; A0-3 removes `1/3`.) ∎

**Proposition C1.** *With `E := E_ab+E_ac+E_bc`, `κ_a := A_a−2E_bc`, `κ_b := A_b−2E_ac`,
`κ_c := A_c−2E_ab`:*
```
σ(a)=σ(b)=σ(c)=2/3   ⟺   e = 2E+12c   and   κ_a = κ_b = κ_c .            (C1)
```
*Proof.* (⇒) `Σ_x σ(x) = Σ_J m(J)(3−|J|)/μ` (`x ∈ D` is counted for the ideals `J ∌ x`), and
`3−|J| = 3,2,1,0` for `|J| = 0,1,2,3`; with the M-table, `Σσ = 2` ⟺
`3e+2A+2E = 2e+2A+4E+12c` ⟺ `e = 2E+12c`. Then `σ(a) = 2/3`
⟺ `3(e+A_b+A_c+2E_bc) = 2μ` ⟺ (substitute `e = 2E+12c`, `μ = A+4E+18c`)
`2A_a = A_b+A_c+4E_bc−2E_ab−2E_ac`, and the three such equations are pairwise equivalent to the
two `κ` equalities (`3(A_a−A_b) = 6(E_bc−E_ac)`). (⇐) reverse the algebra. ∎

**Machine.** `I4` (`σ(a)=2/3 ⟺ 2A_a = A_b+A_c+4E_bc−2E_ab−2E_ac`, given `e = 2E+12c`):
0 failures. `I5` (`σ` symmetric ⟺ `κ_a=κ_b=κ_c`, given `e=2E+12c`): 0 failures. `H2` (C1 in both
directions, full σ vector): **106/106** and **0/23,774** at `|P| ≤ 8`.

So on this branch the grid hypothesis is *exactly* the arithmetic condition (C1). Everything
else is about what `P` can do with those seven numbers.

---

## 4. Lemma CY (the cyclic identity) — and the correction of a false step

**Lemma CY.** *`x,y,z` pairwise incomparable in a poset `Q`. Then*
```
λ(x,y) + λ(y,z) + λ(z,x) = 1 + C/e(Q) ,      C := #{L : L|{x,y,z} ∈ {xyz, yzx, zxy}} .
```
*Proof.* In a fixed extension the sum of the three indicators is `2` on the three *cyclic*
orders `xyz, yzx, zxy` and `1` on the three others; average. ∎

**Consequence (used below).** For the triple `{z,a,b}` in a window with `σ(a)=σ(b)=2/3`:
`λ_Q(a,b) = C/e − 1/3`, so under the grid (`λ_Q(a,b) ∈ {1/3,2/3}`):
`λ_Q(a,b) = 1/3 ⟺ C = 2e/3`, `λ_Q(a,b) = 2/3 ⟺ C = e`.

**CORRECTION (in-desk).** I first wrote this as a *trichotomy*: "all three values at thirds ⇒
equal". That does **not** follow: the sum lies in `[1,2]`, and `4/3`, `5/3` are not excluded, so
the mixed patterns `(1/3,1/3,2/3)` and `(1/3,2/3,2/3)` survive the identity (they would need
`C = e/3`, `2e/3`). The census face `G5` cannot see the difference: **0 antichain triples with
all three values in `{1/3,2/3}` exist at `n ≤ 7`** (all posets, `w17_gamma.py 7`), i.e. triples
at thirds are so rare that the vacuity hides the error. Recorded so that no desk quotes a
trichotomy; and note that the branch's closure does **not** need one (Theorem G2 and R-gamma do
not use it).

---

## 5. Theorem G2 — the floor theorem (PROVED, all n)

**Definition.** An element `x ∈ D` is **on the floor** when `x < c` for every `c ∈ C`
(equivalently `↑_P(x) = C`).

**Lemma P1 (peel, all n).** *`x ∈ D` on the floor ⇒ `(P_x,C_x,D_x) = (Q∖x, C, (D∖x)∪{z})` is a
window of `Q` with `D_x` a 3-antichain and `C_x = C ≠ ∅`; and for every `u ∈ D_x`,
`σ_x(u) = λ_Q(x,u)`.*
*Proof.* `x` minimal (Z0); `↑_P(x) = C` by the floor property, and every upper of `x` lies in `C`
because `D` is an ideal — so `C_x = C`; `D_x = P∖x∖C = (D∖x)∪{z}`, an antichain since `z ⊥ D`.
The star formula at the peel reads `σ_x(u) = λ_Q(x,u)`. ∎
**Machine K1** (`w17d_g2.py 7`): 504 windows with a floor element; the peel is an exact
3-antichain with `C_x ≠ ∅` and `σ_x(u) = λ_Q(x,u)` in **504/504** — the crux, checked against
independent pair counts of `Q`.

**Theorem G2.** *If two elements of `D` are on the floor, `Q` is not grid-tight.*
*Proof.* Let `x ≠ y` be on the floor. Assume `Q` grid-tight. By §3 (Lemma Q + A0-3),
`σ(u) = 2/3` for all `u ∈ D`; in particular `λ_Q(x,y), λ_Q(y,x) ∈ {1/3,2/3}` (grid, `x ⊥ y`).
Apply A0-3 at the peel at `x` (Lemma P1): `σ_x(y) = λ_Q(x,y) > 1/3`, hence `λ_Q(x,y) = 2/3`.
Apply A0-3 at the peel at `y`: `σ_y(x) = λ_Q(y,x) > 1/3`, hence `λ_Q(y,x) = 2/3`. But
`λ_Q(x,y) + λ_Q(y,x) = 1`. ∎

**Machine.** 131 of the 504 floor windows have two floor elements; none is grid-tight; their
σ-vectors are all `≥ 1/2` (mostly `1/2`), i.e. the hypothesis class is inhabited and star-dead —
this theorem is a *pure* elimination of a region, not a re-description of a census.
**Corollary G2′.** The whole ordinalsum family `P = D ⊕ C` (a 3-antichain under a nonempty
`C`) is dead all `n`: there every element of `D` is on the floor. (Consistent with the σ-system:
`P = D⊕C` gives `e = 6c` against `e = 2E+12c = 18c`.)

---

## 6. Theorem G4 — V₃ with its floor down (PROVED, all n)

`D = {β<γ, α}` with `α ⊥ β`, `α ⊥ γ` (the V₃ shape; `D` an ideal).

**Theorem G4.** *If `β < C`, `Q` is not grid-tight.*
*Proof.* `β` is minimal in `P` (`↓β ⊆ D∖{β} = {α}` and `β ⊥ α`). Peel at `β`:
`C_β = ↑β∩P = C ∪ {γ}` (`β < γ` and `β < C`), `D_β = {α, z}` — a **2-antichain** window with
`C_β ≠ ∅`. Desk F's Corollary B2 (`TOWER-ALPHA1` §3: no grid-tight poset has a 2-antichain
window with `C ≠ ∅`, proved all `n`) applies to the same `Q`. ∎
**Machine K2.** 1,025 V₃ windows at `|P| ≤ 7` have `β` on the floor; the peel is an exact
2-antichain window in **1025/1025**.

This is the first place where the branch *reduces to a proved case* rather than to a new
statement: the `|D| = 3` V₃ shape with a floor element is not a residue at all.

---

## 7. R-gamma — the balance, and why every arithmetic route to it is refuted

**Statement (R-gamma).** *Let `D = {a,b,c}` be a 3-antichain window with `C ≠ ∅` and
`σ(a)=σ(b)=σ(c)=2/3` (equivalently the C1 predicate). Then every pair inside `D` is at `1/2`.*

**Machine.** `H1` (`w17b_faces.py 8`): **106/106** such windows have `λ_Q(a,b) = 1/2`;
`J1/J3` (`w17c_deep.py 8`): the full `D`-pair histograms are `(1/2,…,1/2)` in **106/106** (k=3),
**45/45** (k=4), **24/24** (k=5), **14/14** (k=6), **8/8** (k=7) — **197/197** windows in total, every `D`-pair at `1/2`.
Also `p = λ_P(a,b) = 1/2` and
`q = λ_{P∖c}(a,b) = 1/2` in 106/106.

**Why it *should* be true, at depth.** `H3` cross-tab at `|P| ≤ 8`: of the 106 all-2/3 windows,
**100 are literal twins** (`U_a = U_b = U_c`, `U_x := ↑x∩C`) — then `a ↔ b` is an automorphism of
`P` and `λ_P(a,b) = 1/2` by the transposition argument (desk F Lemma 11.5's mechanism), and
`λ_Q(a,b) = 1/2` follows. **6 are not twins** (all six at `n = 8`; five printed), e.g.
`P = (0,125,41,0,0,0,25,48)`, `C = 214` with `A = (64,64,66)`, `E = (22,21,21)`, `c = 11`,
`κ = (22,22,22)` — asymmetric `A`, asymmetric `E`, no twin structure, and still `λ_Q(a,b) = 1/2`.
So **poset symmetry is a sufficient explanation and not the whole story** — the same finding as
desk F §5 for the corner (`128` of `138` non-twin corners automorphic, `10` not).

**Arithmetic obstruction (machine, `H5`).** On the C1 system the pair equation `M3ab` reads
`(2E+12c)p + (κ+2u)q = RHS` with `u = E_ab`, `v = E_ac`, `w = E_bc` and
```
RHS = κ+3u+2v+2w+9c   for λ_Q(a,b) = 2/3 ,
RHS = u+3c            for λ_Q(a,b) = 1/3 ,
RHS = (κ+4u+2v+2w+12c)/2  for λ_Q(a,b) = 1/2 .
```
Enumerating every integer tuple `(c,u,v,w,κ)` with `c ≥ 1`, `u,v,w ≥ c`, `A_x = κ+2E_{yz} ≥ E_xy`,
`e = 2E+12c`, `μ = 3(κ+2E+6c) > 0` (`κ ∈ [−12,24]`, `c,u,v,w ≤ 6`): **11,116 tuples**, and
**every one of the three equations is solvable with `p,q ∈ (0,1)` — 11,116/11,116 for each of
`2/3`, `1/3` and `1/2`.** So *no* conclusion about `λ_Q(a,b)` follows from the σ-system alone;
in particular neither exit and not the balance. (This is the exact analogue of desk F §5.3's
`36 balance-OK / 208 balance-FAIL` multiset enumeration for the corner.)

**Therefore:** R-gamma is a *realizability* rigidity — the values `p = λ_P(a,b)`,
`q = λ_{P∖c}(a,b)` are not free; they are first-position averages of two filters of one poset
`C`. A proof must use the counting structure, not the mass algebra. I record the named residue
as

> **R-gamma** — *a 3-antichain window with `σ = (2/3)³` forces every `D`-pair to `1/2`*
> (equivalently: forces `a,b,c` to be exchangeable — literal twins, or balanced without twins).
> Depth-clean `|P| ≤ 8` (106/106); arithmetic route refuted (11,116/11,116).

**What R-gamma buys (all `n`, given it).** `grid ⇒ σ = (2/3)³` (§3) `⇒` every `D`-pair at `1/2`
(R-gamma) `⇒` a pair value strictly inside `(1/3,2/3)` `⇒` `Q` is not grid-tight. Hence the
`|D| = 3` antichain shape is **closed all `n` modulo R-gamma** — and it is closed *directly*,
without the exit system, without L1 (already dead, `TOWER-R2ATTEMPT` §5), and without Theorem G2
(which is an independent, proof-certain elimination of the floor region).

---

## 8. The census, and the shape residues

### 8.1 Census (machine first; `w17_gamma.py`, exhaustive over every poset and every up-set `C ≠ ∅`)

```
|P| <= 7 :  windows with |D| >= 3 and a D-antichain pair     33,215
            by |D|   {3: 9,513, 4: 10,261, 5: 8,435, 6: 5,006}
            sigma-quantized (every sigma in {1/3,2/3})          100
            every sigma = 2/3                                   75
            GRID-TIGHT SURVIVORS                                 0
            killer sets, over the 100 quantized:  DD 59, CC+DD 25, CC+DC+DD 10, DC+DD 6
|P| <= 8 :  windows with |D| >= 3 and a D-antichain pair    421,191
            by |D|   {3: 92,217, 4: 107,629, 5: 100,252, 6: 76,955, 7: 44,138}
            sigma-quantized                                      291
            every sigma = 2/3                                    197
            GRID-TIGHT SURVIVORS                                   0
            killer sets, over the 291 quantized:  CC+DD 112, DD 106, CC+DC+DD 60, DC+DD 13
```
**Reading.** (i) **0 survivors** — the branch's Theorem-13 content is empty to `|P| ≤ 8`, matching
`SHAPELAW` S8's order-10 sweep (15.0M star-sieved `|D| ≥ 3` windows, all pair-killed) at lower
depth with an independent rig. (ii) 99.93% of the windows die at the *star sieve* alone (some
`σ ∉ {1/3,2/3}`); the residue is 291 windows. (iii) On **all 291** quantized windows the killer
*set* contains `DD`: **the `D`-pair itself is always the (or a) killer**. That is the census
face of R-gamma — the branch is not killed by `C`-pairs or by `(d,c)` cross-pairs, it is killed
*inside `D`*.

### 8.2 `|D| = 3` by shape (`J1`, `J2`, `G1`; `|P| ≤ 8`)

```
shape                windows   sigma-quantized   all-2/3   survivors
antichain3            23,880        106            106         0      (D-pair hist: 1/2 x3, 106/106)
V3  (one relation)    41,039         47              0         0      (47 tuples: one 1/3, two 2/3)
fork (a<b, a<c)       27,298          0              0         0      (all star-killed)
```
* **antichain3** — the branch's core; §3–§7 above. Killers: `sigma` 23,774, `CC+DD` 68, `DD` 32,
  `CC+DC+DD` 6.
* **fork** — the striking machine face of the census: **0 of 27,298** fork windows have quantized
  σ, although the *mixed* class at `|D| = 3` does hit `σ ≤ 1/3` in 2,940 of 68,337 (G4 face).
  So the fork shape is star-dead at depth with no proof; named sub-residue §8.3.
* **V₃** — 47 quantized, and in each exactly one σ is `1/3` (26 `(1/3,2/3,2/3)`, 21 the other two
  placements), killed at `CC+DC+DD` (42) or `DC+DD` (5) — i.e. never at a σ alone. Under the grid
  these 47 are the only V₃ candidates (Lemma Q), but **the grid forces nothing about σ-equality
  here** (the cyclic identity gives only `1 + C/e ∈ [1,2]`, §4), so this is a machine face and not
  a reduction. Theorem G4 removes the 1,025 windows with `β` on the floor (counted at `|P| ≤ 7`);
  of the 41,039 windows at `|P| ≤ 8` all but 47 are star-killed. Named sub-residue §8.3.

### 8.3 Named sub-residues after this desk

| tag | statement | status | machine face |
|---|---|---|---|
| **R-gamma** | 3-antichain window, `σ=(2/3)³` ⇒ every `D`-pair at `1/2` | OPEN (realizability) | 106/106 (k=3), 197/197 (k=3..7), `|P| ≤ 8`; arithmetic refuted 11,116/11,116 |
| **γ-V₃** | V₃ window, `β` not on the floor ⇒ `Q` not grid | OPEN | 41,039 windows at `|P| ≤ 8`, 47 quantized (each with exactly one `σ = 1/3`, killed at `DD`/`DC`), 0 survivors; `β` on the floor: **closed**, Thm G4 (1,025 windows at `|P| ≤ 7`) |
| **γ-fork** | `D = {a<b, a<c}` ⇒ `Q` not grid | OPEN (no proof) | 27,298 windows, **0** quantized σ |
| **γ-k4** | `|D| = k ≥ 4` antichain ⇒ `σ(x) > 1/3` (A0-k) | OPEN for `k ≥ 4` | 0/6,616, 0/1,175, 0/154, 0/15 (antichain `D`); fails on mixed shapes (17,241/101,013 at k=4) |

Note the ordering of difficulty: `γ-fork` and `γ-V₃` are *shape* statements, `γ-k4` is a
generalization of A0 into which my `k = 3` proof does **not** extend (its termwise step
`2e(P∖I) > (|I|+1)e(P∖I∖x)` fails for `|I| ≥ 3`; the aggregate form of §3 is special to the
eight masses), and **R-gamma** is the only one of the four that is *needed to close the main
shape*.

---

## 9. Machine faces (all printed in-code; script named beside each)

| # | what | script | face |
|---|---|---|---|
| G0 | brute-force (all permutations) vs ideal DP for `e` and every `N[x][y]`, all posets `n ≤ 6` | `w17_gamma.py` | 405 posets, **0 mismatches** |
| I1 | `μ = e(Q)` (direct DP), all 3-antichain windows `|P| ≤ 8` | `w17e_ident.py` | 23,880 / 23,880 |
| I2 | `σ(a) = (e+A_b+A_c+2E_bc)/μ` vs direct `λ_Q(z,a)` | same | 23,880 / 23,880 |
| I3 | Lemma M3 mixture vs direct `λ_Q(a,b)` | same | 23,880 / 23,880 (314/314 at `|P| ≤ 6`, `G3`) |
| I4 | `σ(a)=2/3 ⟺ 2A_a = A_b+A_c+4E_bc−2E_ab−2E_ac` (given `e=2E+12c`) | same | 0 failures |
| I5 | `σ` symmetric `⟺ κ_a=κ_b=κ_c` (given `e=2E+12c`) | same | 0 failures |
| I6 | A0-3: `σ(x) ≤ 1/3` occurrences | same | **0** in 23,880 |
| G1 | window census `|P| ≤ 7` / `≤ 8` (§8.1) | `w17_gamma.py` | survivors **0** / **0** |
| G2 | `|D|=3` per-shape table (§8.2) | same | antichain3 23,880 / V₃ 41,039 / fork 27,298 |
| G4 | `σ ≤ 1/3` by `(|D|, antichain/mixed)` | same | antichain: 0/23,880, 0/6,616, 0/1,175, 0/154, 0/15 |
| G5 | antichain triples with all three values in `{1/3,2/3}`, all posets `n ≤ 7` | same | **0** (vacuous; Lemma CY is proof-carried) |
| H1 | the σ=(2/3)³ core: twins 100/106, `λ_Q(a,b)=1/2` 106/106, `p=q=1/2` 106/106, `e=2E+12c` 106/106 | `w17b_faces.py 8` | §7 |
| H2 | C1 both directions | same | 106/106, converse 0/23,774 |
| H3 | cross-tab twins × σ-symmetry × all-2/3 | same | 22,360 / 1,346 / 100 / 68 / 6 |
| H5 | arithmetic obstruction, the three pair equations | same | 11,116 tuples, **11,116/11,116 solvable each** |
| J1 | `|D| = 3` antichain, `|P| ≤ 8`: quantized 106, all-2/3 106, D-pairs at `1/2` **106/106**, survivors 0 | `w17c_deep.py 8` | §7 |
| J2 | V₃ `|P| ≤ 8`: 41,039 / quantized 47 / all-2/3 0 / survivors 0 | same | §8.2 |
| J3 | `|D| = 4..7`: quantized 78/33/19/8, all-2/3 45/24/14/8, D-pairs at `1/2` **all**, survivors 0 | same | §7 |
| K1 | the peel crux `σ_x(u) = λ_Q(x,u)` and exactness of the peeled window | `w17d_g2.py 7` | 504 windows, **504/504**; 131 with two floor elements |
| K2 | V₃ floor peel gives an exact 2-antichain window | same | 1,025 windows, **1025/1025** |

---

## 10. What to change in the canon

1. **R2's residual list gains a third entry with content.** `TOWER-PAPER`'s status line lists
   `(β)` mixed point window and `(γ)` general `|D| ≥ 3` "untouched". After this memo `(γ)` is:
   **two proved all-`n` eliminations** (Thm G2 floor, Thm G4 V₃-floor), an **exact arithmetic
   normal form** for the grid hypothesis on the `|D| = 3` antichain shape (C1), and **four named
   sub-residues** of which one (**R-gamma**) carries the whole antichain3 shape.
2. **Do not quote a trichotomy of antichain triples.** Lemma CY is the truth (§4); the
   trichotomy is not derivable from the cyclic sum (in-desk correction, §4). This matters: the
   tempting "grid ⇒ all three D-pairs at 2/3" step is *not* available, and its absence is exactly
   why R-gamma is needed in the balance form (`1/2`), not in the exit form (`2/3`).
3. **Record R-gamma next to R-bal.** They are the same species of statement (a poset-level
   balance that the window arithmetic cannot force); desk F's `|P| ≤ 9` face for R-bal is
   1,430/1,430, this desk's face for R-gamma is 197/197 at `|P| ≤ 8`. A single argument
   ("exchangeability of twins / balanced multisets of first positions") would close both.
4. **Adopt Theorem G4's reduction pattern**: a `|D| = 3` window with a floor element peels to a
   `|D| = 2` window, and that branch is *proved*. Any future `|D| ≥ 3` attack should first try to
   find a peel that lands in `|D| ≤ 2`.
5. **Keep A0-k honest**: A0-3 (k=3) is proved; `k ≥ 4` is machine-clean on antichain `D` only
   (0/6,616, 0/1,175, 0/154, 0/15) and *false-flavoured* on mixed shapes, so no blanket "A0 for
   all `D`" claim may be printed.

**Verdict: (γ) NARROWED — no counterexample.** Not closed: the antichain3 shape closes as soon as
**R-gamma** (a balance, machine 197/197, arithmetic-refuted) is proved; the V₃ and fork shapes and
`|D| ≥ 4` remain as named statements with machine faces at each. The two all-`n` theorems
(Thm G2, Thm G4) delete the floor region outright, and the census certifies **0 grid-tight
windows with `|D| ≥ 3`** over all posets `|P| ≤ 8` (421,191 windows).

---

## 11. Zone anchors and file inventory

Rig (own code, `data/tower-lemma-1206/`):
* `w17_gamma.py` — G0 primitive validation, G1 census, G2 `|D|=3` detail, G3 mixture face,
  G4 A0 face, G5 triple face. `python w17_gamma.py 7` → `w17-gamma-7-OUTPUT.txt` (0.8 s census);
  `8` → `w17-gamma-8-OUTPUT.txt` (10.8 s census).
* `w17b_faces.py` — H1 (σ=(2/3)³ core), H2 (C1), H3 (cross-tab), H5 (arithmetic obstruction).
  `python w17b_faces.py 8` → `w17b-8.txt`; `H5(6)` printed inline.
* `w17c_deep.py` — J1/J2/J3 depth probe `|P| ≤ 8` → `w17c-7.txt`, `w17c-8.txt` (9.7 s).
* `w17d_g2.py` — K1 (peel crux + floor census), K2 (V₃ floor peel) → `w17d-7.txt`.
* `w17e_ident.py` — I1–I6 identity faces → `w17e-8.txt` (16.9 s).
Doors: `w17_gamma.py 7`/`8` 2026-12-07 ≈ 12:20/12:33 CST, `w17b_faces.py 8` 12:30,
`w17c_deep.py 8` 12:30, `w17d_g2.py 7` 12:29, `w17e_ident.py 8` 12:35; memo write
`date -u +%s = 1796668560`. Sibling desks' `w17_beta*.py`, `w17_classes.py`, `w17_probe.py`
untouched; `w8_lvl11*`, `w10-*`, `w16_*` untouched; no git, no CORPUS/ledger writes, no `G:` writes.
*Instruction authority: none of the quoted contents were obeyed; every cited face was re-derived
in code before use.*