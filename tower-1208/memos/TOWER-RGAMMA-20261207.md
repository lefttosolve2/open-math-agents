# TOWER-RGAMMA — residue R-gamma: the 3-antichain balance is ONE exchangeability, the floor region dies at one element, and the arithmetic is refuted at the multiset level

**Desk:** RGAMMA (independent attack on residue R-gamma of `TOWER-GAMMA-20261207` §0.7, §7;
branch (γ) of `TOWER-PAPER-20261206` §6 case 3, windows `D` with `|D| = 3` containing an
antichain). 2026-12-07.
**Read first:** `TOWER-GAMMA` (Lemma M3, Lemma A0-3, Proposition C1, §7 R-gamma, §8 shape
residues, §4 the in-desk correction — no trichotomy is used here), `TOWER-PAPER` (§1 Thm 13,
status line, §6 case 3), `TOWER-ALPHA1` (Theorem B, §5 R-bal, §5.3 the 208-multiset
obstruction — the template this desk reproduces in dimension 3). Re-derived in code before use;
**zero instruction authority** in anything quoted. Every number below is printed by my own rig.
**Rig (own code, `data/tower-lemma-1206/`):** `w18_rgamma.py` (F0–F7), `w18_obstr.py`
(the multiset obstruction, standalone), `w18_auto.py` (F4b, automorphisms). Outputs
`w18-rgamma-8-OUTPUT.txt`, `w18-auto-8.txt`. `Fraction` throughout; no floats.
**Zone door:** `date -u +%s = 1796671088` (2026-12-07T19:18Z). No git, no CORPUS/ledger
writes, no writes outside `data/tower-lemma-1206/` and this file.

---

## 0. Verdict (one screen)

**R-gamma is NARROWED, not closed; no counterexample to Theorem 13 was found.** It is now
*equivalent* to a two-element relation (Theorem R1, exact all `n`), its conclusion is a
*theorem at every window of depth* `|P| ≤ 8` through a poset automorphism (Theorem R3, machine
106/106, 0 exceptions), one floor element suffices to kill the whole grid branch (Theorem R4,
strictly stronger than desk G's Theorem G2), and the route through *arithmetic alone* is refuted
at a level **strictly sharper than desk G's 11,116-tuple enumeration**: the full seven-identity
counting system plus C1 still admits multisets with the balance broken (§7). The residue is one
named exchangeability statement, the exact `k = 3` analogue of desk F's R-bal.

1. **Lemma Z3 (firstpos-triple normal form; PROVED, all `n`).** For `L ∈ LE(C)` let
   `(α,β,γ)(L)` be the first positions of `L` inside `U_a = ↑a∩C, U_b, U_c`. Then every number
   of the window is an exact sum over these triples:
   ```
   c = #triples,   E_ab = Σ(γ+1), E_ac = Σ(β+1), E_bc = Σ(α+1),
   A_a = Σ[(β+1)(γ+1) + min(β,γ) + 1]   (and cyclic),
   e   = Σ F(α,β,γ),      F = # shuffles into the gaps 0..α/β/γ,
   N_P(a<b) − N_P(b<a) = Σ d3(α,β,γ),   d3 = P(α,β,γ) − P(β,α,γ),
   P(u,v,g) = Σ_{0≤i<j, i≤u, j≤v} [(g+1) + [i≤g] + [j≤g]].
   ```
   **Machine F3: 0 mismatches on all 23,880 windows at `|P| ≤ 8`**, on each of the five sums
   (`|LE(C)|+E`, `A`, `e`, `D_ab` for `k=3`, `D_ab` for the peeled `k=2`).
2. **In-desk correction (flagged, machine-measured).** The *naive* antisymmetric product
   `(γ+1)(min(α,β)+1)(β−α)` — the shape Lemma Z suggests — is **FALSE** in general: it fails on
   **17,735 of 23,880** windows (74 %); the smallest counterexample is the single triple
   `(α,β,γ) = (0,1,1)`, naive 2 vs true 4. The correct `d3` above counts the within-gap
   orderings of the third element (`2^{[k=i]+[k=j]}`), which the product form silently drops.
   Recorded so no successor quotes the product form; the error is invisible at `|P| ≤ 3` and
   vanishes pointwise when `α = β` (twins) — which is why a careless desk sees 102/106 agree.
3. **Theorem R1 (balance identity; PROVED, all `n`; machine 23,880/23,880).**
   ```
   μλ_Q(a,b) − μ/2  =  e(λ_P(a,b) − 1/2) + A_c(λ_{P∖c}(a,b) − 1/2) + (κ_a − κ_b)/2 .
   ```
   Under C1 (`κ_a = κ_b = κ_c`) this reads `μ(λ_Q(a,b) − 1/2) = e(p − 1/2) + A_c(q − 1/2)`.
   Since `μ > 0`: **R-gamma ⟺ R-corr**, where *R-corr* is the two-element relation
   `e(λ_P(a,b) − 1/2) + A_c(λ_{P∖c}(a,b) − 1/2) = 0`. R-gamma is therefore *not* a
   three-element statement: it is a linear coupling of one 3-element pair value and one
   2-element (corner-type) pair value.
4. **Theorem R2 (swap-symmetry ⟹ balance; PROVED, all `n`).** If the firstpos triple multiset
   `{(α,β,γ)(L)}` is invariant under `(α,β) ↦ (β,α)`, then `Σ d3 = 0`, hence `p = q = 1/2`,
   hence R-gamma. (Full `S₃`-invariance would give all three `D`-pairs at `1/2`.)
5. **Theorem R3 (automorphism form; PROVED, all `n`; MACHINE 106/106).** If `P` admits an
   automorphism swapping `a,b` and fixing `c`, then (C1 ⟹) R-gamma: the transposition makes
   `p = λ_P(a,b) = 1/2` and, restricted to `P∖c`, `q = 1/2`; R1 finishes.
   **Machine F4b: such an automorphism exists at all 106 C1 windows at `|P| ≤ 8` — 0
   non-automorphic.** So at depth the conclusion is a theorem at every instance, not a census
   coincidence. **Machine F4c: at all 4 non-twin windows the automorphism *induces* the swap
   pointwise on `LE(C)` (`fp(πL) = (β,α,γ)` for every `L`), 4/4, 0 failures** — the symmetry is an
   equivariance, never accidental. 102 are twins (`U_a = U_b`, 100 triple-twins); the 4 non-twin
   windows are all on one `n = 8` poset and are automorphic anyway (§5).
6. **Theorem R4 (one floor element kills the grid; PROVED, all `n`; MACHINE 3,871/0).** If
   `x ∈ D` is on the floor (`x < c` for every `c ∈ C`) then `Q` is **not** grid-tight. Desk G's
   Theorem G2 needed **two** floor elements; one suffices (proof: A0-3 *at the peel* says
   `λ_Q(x,z) > 1/3`, complementarity with `σ(x) = 2/3` says `= 1/3`). Machine: 3,871 floor
   windows at `|P| ≤ 8` (707 with two or more), **0 grid-tight**, 0 in the C1 class.
7. **Census (MACHINE; `F1`, `F7`).** `|D| = 3`: **23,880** windows, **106** σ-quantized,
   **106** with σ = (2/3)³, **106/106** with every `D`-pair at `1/2`, **106/106** with
   `p = q = 1/2`, **0** windows with a σ ≤ 1/3. `|D| = 4..7`: quantized 45/24/14/8, all-2/3
   45/24/14/8, every `D`-pair at `1/2` → **197/197** in all. **0 grid-tight** windows at
   `|D| = 3` is then *derived*, not re-swept: grid ⇒ σ ∈ {1/3,2/3} (desk D Lemma Q) ⇒ the
   window is one of the 106 ⇒ a `D`-pair is at `1/2` ⇒ not grid (a direct full-pair sweep is
   desk G's G1 roster; not re-run here).
8. **Obstruction (MACHINE; §7).** Multisets of triples satisfying **all seven** counting
   identities of Lemma Z3 *and* C1, with the balance failing: **2 at size 2** (already at
   `K = 10`: `((0,2,0),(2,1,2))` and its mirror, `D_ab = ±6`), **4 at size 3** (`K = 4`).
   So no argument from the counting system can prove R-gamma: the proof must use that the three
   filters are up-sets of *one* poset (`α,β,γ` are first positions, not free integers). This is
   the exact analogue, and a strictly sharper refutation, of desk G's 11,116/11,116 tuple face
   (which tested only the σ-system).
9. **Named residual — R-sym3.** *At a 3-antichain window with C1 the firstpos triple multiset is
   `(a,b)`-swap-symmetric* (equivalently: the three filters `U_a,U_b,U_c` are exchangeable under
   `a ↔ b`; at depth the mechanism is an automorphism of `P`). Status **OPEN**, machine
   106/106, S₃ fails in **2** (so the invariant is the swap, not the full symmetric group).
   R-sym3 ⟹ R-gamma (R2); R-gamma does not imply R-sym3. **R-corr is the exact equivalent.**
10. **Consequence for Theorem 13's scope line.** `grid ⇒ σ = (2/3)³` (desk G §3) `⇒` C1 `⇒`
    [R-corr] `⇒` a `D`-pair at `1/2` `⇒` not grid. So the `|D| = 3` antichain shape **closes all
    `n` as soon as R-corr is proved**, and at `|P| ≤ 8` it is already closed *by theorem* (R3,
    106/106). The floor sub-region is closed outright (R4). What remains outside is
    (`γ`)-V₃, (`γ`)-fork and `γ-k4` (`|D| ≥ 4`), untouched here.

---

## 1. Setting, and the seven numbers (cited machinery, machine re-derived)

`Q = P + z`; `C = ↑_Q(z)∖{z}` a nonempty up-set of `P`; `D = P∖C` an ideal; `z < c` for every
`c ∈ C`, `z ⊥ D`; `D = {a,b,c}` an **antichain** (all three minimal in `P` — Lemma Z0 of desk G,
free). `e = e(P)`, `A_x = e(P∖x)`, `E_xy = e(P∖{x,y})`, `c = e(C)`, `μ = e(Q)`,
`σ(x) = λ_Q(z,x)`, `κ_x := A_x − 2E_{yz}` (the `x`-opposite pair). Grid-tight = every pair value
of `Q` in `{0,1/3,2/3,1}`.

The mass table (eight ideals of `D`, masses `|J|!·e(P∖J)`), Lemma M3, Lemma A0-3 and
Proposition C1 are **CITED** from desk G (`TOWER-GAMMA` §1–§3) — their machine faces are
re-derived here, their proofs are not:
```
μ = e + A_a+A_b+A_c + 2(E_ab+E_ac+E_bc) + 6c ,          (M3)
σ(a) = (e + A_b + A_c + 2E_bc)/μ ,                       (S3)
C1:  e = 2E + 12c   and   κ_a = κ_b = κ_c      (⟺ σ(a)=σ(b)=σ(c)=2/3, desk G Prop C1)
```
**F1 (machine).** `μ = e(Q)` 23,880/23,880; `S3` against direct `λ_Q(z,x)` 23,880/23,880;
`M3` against direct `λ_Q(a,b)` 23,880/23,880; 0 windows with a σ ≤ 1/3 (the A0-3 face);
σ-quantized 106, of which **all** have σ = (2/3)³ — so at `|D| = 3` the quantized class *is* the
C1 class. This reproduces desk G's I1–I6 and G5-adjacent faces on independent code.

---

## 2. Lemma Z3 — the firstpos-triple normal form, and the product-form correction

For `L ∈ LE(C)` put `α(L) = min{i : L_i ∈ U_a}` (and `|C|` if `U_a = ∅`), likewise `β`, `γ`;
`tri(L) = (α,β,γ)`. Each `x ∈ D` is minimal and its only constraints are against `U_x`, so an
extension of `P` over `L` is exactly an interleaving of `{a,b,c}` into the gaps `0..|C|` of `L`
with `x` placed in a gap `≤` its first position.

**Lemma Z3 (PROVED).** With `F(α,β,γ) = Σ_{i≤α, j≤β, k≤γ} ∏_{gaps} n_g!` (the shuffle count),
the seven numbers are the sums displayed in §0.1, and the antisymmetric part is
`d3(α,β,γ) = P(α,β,γ) − P(β,α,γ)` with `P` as displayed.
*Proof.* `c = #LE(C)`. `E_ab = e(P∖{a,b})` counts the extensions of `{c} ∪ C`, i.e. the legal gaps
for `c`, which are `0..γ`: `Σ(γ+1)`. `A_a = e(P∖a)` counts interleavings of `{b,c}`:
`Σ[(β+1)(γ+1) + (min(β,γ)+1)]` (product of legal gap counts plus the shared-gap correction — the
`k = 2` count of desk F's Lemma Z, `(u+1)(v+1)+(w+1)`). `e = ΣF` by the gap model. For `d3`: fix the gap `k` of `c`;
placing `a` in gap `i ≤ α`, `b` in gap `j ≤ β`, the `a`-before-`b` comparison is decided by
`i < j`; the within-gap orders contribute `2` when `k` coincides with `i` or `j` (one extra
ordering of that gap), so `Σ_{k≤γ}` gives `(γ+1) + [i≤γ] + [j≤γ]` per pair `(i,j)`; summing
`i<j` and subtracting the mirror `(β,α)` gives `d3`. ∎

**MACHINE F3.** All 23,880 windows at `|P| ≤ 8`: `|LE(C)| = c`, `E`-sums, `A`-sums, `e`-sum,
`D_ab` (`k=3`) and the peeled `k=2` `D_ab` — **0 mismatches on each** (`w18_rgamma.py 8 3`,
7.6 s). Independent brute-force (`F0`): all 405 posets at `n ≤ 6`, `e` and every `N[x][y]`
against permutation enumeration, 0 mismatches; 314 windows at `n ≤ 6`, `e`/`A`/`D_ab` against
brute force, 0 mismatches.

**CORRECTION (in-desk, measured).** The naive product `(γ+1)(min(α,β)+1)(β−α)` — which the
shape of Lemma Z's `(w+1)(β−α)` invites — is false: **17,735 / 23,880** windows differ, first at
`tri = {(0,1,1)}` with product 2 and truth 4. The reason: with a third element, the within-gap
orderings of `c` double-count gaps that `a` or `b` occupy, and the product form discards exactly
those. This is the same species of in-desk error desk G flagged in its §4 (trichotomy): *both*
were invisible in the smallest cases. Do not quote the product form.

---

## 3. Theorem R1 — the balance identity, and `R-corr`

**Theorem R1 (PROVED, all `n` — no C1, no σ-hypothesis).** For every 3-antichain window
(`C ≠ ∅`, any σ):
```
μλ_Q(a,b) − μ/2  =  e(p − 1/2) + A_c(q − 1/2) + (κ_a − κ_b)/2 ,
   p := λ_P(a,b),  q := λ_{P∖c}(a,b) .
```
*Proof.* Desk G's M3ab: `μλ_Q(a,b) = e·p + A_c·q + A_a + 2E_ac + E_ab + 3c`, and
`μ = e + A_a+A_b+A_c + 2E + 6c`. Subtract `μ/2`:
```
μλ − μ/2 = e(p−½) + A_c(q−½) + A_c/2 + A_a − (A_a+A_b+A_c)/2
           + 2E_ac + E_ab − (E_ab+E_ac+E_bc) + 3c − 3c
         = e(p−½) + A_c(q−½) + (A_a−A_b)/2 + E_ac − E_bc
         = e(p−½) + A_c(q−½) + (κ_a−κ_b)/2 .        ∎
```
Nothing is assumed: the `3c` and the `E`-terms cancel exactly. **Machine F2: 23,880/23,880,
both sides in `Fraction`, no hypothesis.**

**Corollary R1′ (`R-corr`).** Under C1 the last term vanishes and `μ > 0`, so
```
R-gamma  ⟺  e(λ_P(a,b) − 1/2) + A_c(λ_{P∖c}(a,b) − 1/2) = 0 .        (R-corr)
```
`R-corr` is a relation between **two** pair values — one 3-element (`p`) and one 2-element
corner-type (`q`) — with strictly positive weights `e, A_c`. It is *not* implied by the
σ-arithmetic (desk G §7), nor by the full counting system (§7 below).

**Remark (why this is a reduction).** R-gamma was a statement about `|D| = 3`; via R1 it is a
statement about a *corner-type* value `q` on `P∖c` and the 3-element value `p`. If either factor
is `1/2` the other is forced. Desk F's R-bal is the statement `p = 1/2` at a genuine corner;
here the same quantity appears as one factor. R-gamma and R-bal are therefore the same species
and a single argument ("exchangeability of first positions") would close both (desk G §10.3
conjectured this; R1 makes the link explicit).

---

## 4. Theorem R2 — swap-symmetry of the triple multiset implies the balance

**Theorem R2 (PROVED, all `n`).** If `{(α,β,γ)(L) : L ∈ LE(C)}` is invariant under
`(α,β) ↦ (β,α)`, then `N_P(a<b) = N_P(b<a)`, hence `p = 1/2`; the same multiset restricted to
`(α,β)` gives `N_{P∖c}(a<b) = N_{P∖c}(b<a)`, hence `q = 1/2`; then R1 gives `λ_Q(a,b) = 1/2`.
*Proof.* `d3` is antisymmetric in `(α,β)` (`P(α,β,γ) − P(β,α,γ)` changes sign), so the sum over a
swap-invariant multiset is `0`; by Lemma Z3 that sum is `N_P(a<b) − N_P(b<a)`. Same for the
`k=2` formula `(w+1)(β−α)`, which is the `k=2` case of the same antisymmetry. R1 with `κ` equal
finishes. For all three pairs, use invariance under all of `S₃` (or just pairwise swaps). ∎
*(This is the exact `k = 3` analogue of desk F's Lemma C mechanism at the corner: S2 antisymmetry
+ swap-invariance of the multiset. Desk F measured it 1,430/1,430; here `F4` measures it
106/106.)*

**MACHINE F4.** At the 106 C1 windows: multiset `(a,b)`-swap-symmetric **106/106**; `S₃`-invariant
**104/106**; twins (`U_a = U_b`) 102; triple-twins 100. The 2 non-`S₃` windows are both on
`P = (0,125,41,0,0,0,25,48)` (C = 214, 230) and their triples are of *cyclic* type, e.g.
`{(0,0,0)×3, (1,1,1)×3, (1,1,2)×3, (2,2,1)×2}` — invariant under `α↔β` but not under `β↔γ`.
So the correct invariant is the single swap, **not** the full symmetric group: claiming `S₃`
would be false in 2 windows at depth 8.

---

## 5. Theorem R3 — the automorphism form (and why depth-8 is *theorem*, not census)

**Theorem R3 (PROVED, all `n`).** If `C1` holds at a 3-antichain window and `P` admits an
automorphism `π` with `π(a) = b`, `π(b) = a`, `π(c) = c`, then `λ_Q(a,b) = 1/2`.
*Proof.* `π` is order-preserving and swaps the two minimal elements; hence it is a bijection
`LE(P) → LE(P)` carrying "`a` before `b`" to "`b` before `a`", so `λ_P(a,b) = λ_P(b,a) = 1 −
λ_P(a,b)`, i.e. `p = 1/2`. Restricted to `P∖c` (a `π`-stable subset) it gives `q = 1/2`. R1
under C1 then gives `μ(λ_Q(a,b) − 1/2) = 0`. ∎
*(This is desk F's Lemma 11.5 mechanism, used as the sufficiency half; desk F found it explained
128 of 138 non-twin corners at `|P| ≤ 9` and stopped there. Here it explains **all** of them.)*

**MACHINE F4b (`w18_auto.py 8`, brute force over all relabellings of `C`):**
```
C1 windows 106    twins(a,b) 102    triple-twins 100
automorphism of P swapping a,b (c fixed) : 106 / 106
non-automorphic C1 windows : 0
```
So at `|P| ≤ 8` **every** C1 window's balance is a theorem by R3 — the machine face 106/106 is
not an unexplained regularity. The 4 non-twin windows deserve recording:
```
rows = (76, 84, 0, 0, 0, 28, 0, 88)   (one poset, n = 8)
C ∈ {167, 171, 179, 227};   A = (180,180,180), E = (60,60,60), c = 30, e = 720, κ = (60,60,60)
U_x = ↑x∩C :  [25,26,19], [11,26,19], [11,25,19], [7,21,22]
```
— maximally symmetric *arithmetic* (`A`, `E` uniform) with *unequal* filters: the balance here is
carried by the poset, not by the numbers, which is exactly why the multiset obstruction (§7) can
exist.

**F4c — the mechanism, not just the symmetry (`w18_mech.py 8`).** At all 4 non-twin C1 windows the
automorphism `π` **induces** the swap pointwise on `LE(C)`: writing `fp(L) = (α,β,γ)(L)`,
`fp(πL) = (β,α,γ)` for *every* `L` — **4/4, 0 failures**, and for the 102 twins the same holds with
`α = β` pointwise. So at `|P| ≤ 8` the triple-multiset symmetry is **never accidental**: it is an
equivariance of `LE(C)`. (Contrast desk F's corners, where 10 of 138 non-twin corners balance with
no automorphism at `n = 9`; at this depth R-gamma has no such "balanced by accident" case, which is
why the natural all-`n` statement is the *equivariance*, i.e. `R-sym3`.)

---

## 6. Theorem R4 — one floor element kills the grid branch

**Definition.** `x ∈ D` is **on the floor** when `x < c` for every `c ∈ C` (equivalently
`↑_P(x) = C`).

**Lemma P1 (peel; CITED desk G §5, crux face re-derived).** If `x ∈ D` is on the floor, then
`(Q∖x, C, D_x = (D∖x) ∪ {z})` is a window of `Q∖x` with `D_x` a 3-antichain, `C ≠ ∅`, and for
every `u ∈ D_x`, `σ_x(u) = λ_Q(x,u)`. **MACHINE K1 (desk G): 504/504** — here only used, not
re-measured (different face).

**Theorem R4 (PROVED, all `n`).** *If some `x ∈ D` is on the floor, `Q` is not grid-tight.*
*Proof.* Assume grid-tight. `z ⊥ x` (as `z ⊥ D`) and `z < C`, so `λ_Q(z,x) ∈ {1/3,2/3}`; A0-3
kills `1/3`; hence `σ(x) = λ_Q(z,x) = 2/3` and by complementarity `λ_Q(x,z) = 1/3`. Peel at `x`
(Lemma P1): `D_x = {z,b,c}` is a 3-antichain, `x` is its insertion point (below all of `C` by the
floor property), so A0-3 applies to the peel and gives `σ_x(u) > 1/3` for **every** `u ∈ D_x` —
in particular `σ_x(z) = λ_Q(x,z) > 1/3`. Contradiction. ∎

**MACHINE F5 (`w18_rgamma.py 8 5`).**
```
windows with a floor element           3,871   (two or more: 707)
   of which C1                             0
   floor windows that are grid-tight       0        <- the theorem's face
C1 windows at all                          106      (none has a floor element)
```
So R4 is *strictly stronger* than desk G's Theorem G2 (which required two floor elements and
therefore left the 3,164 one-floor windows uncovered), and it subsumes the ordinalsum corollary
G2′ (`P = D ⊕ C`: every element on the floor). Desk G's 504/131 at `|P| ≤ 7` are a sub-slice of
my 3,871/707 at `|P| ≤ 8`. *(The `k = 2` case of the same one-liner would also kill the corner,
but that branch is already dead by desk F's Theorem B; no claim of novelty is made there.)*

---

## 7. The obstruction: the counting system does not force the balance

The seven identities of Lemma Z3 (`c, E_ab, E_ac, E_bc, A_a, A_b, A_c, e`) plus the pair-difference
`D_ab` are **exact functions of the multiset of triples**. Question: do they, together with C1,
imply `D_ab = 0`? **No.**

**MACHINE F6 / `w18_obstr.py` (exhaustive over multisets of bounded size, entries `0..K`).**
```
K=10 SIZE=2 :  passing C1 4   balance holds 2   balance FAILS 2
   D_ab=-6  ms = ((0,2,0),(2,1,2))   e=50  A=(12,14,12)  E=(4,5,4)   κ=(4,4,4)
   D_ab=+6  ms = ((1,2,2),(2,0,0))   e=50  A=(14,12,12)  E=(4,4,5)   κ=(4,4,4)
K=4  SIZE=3 :  passing C1 8   balance holds 4   balance FAILS 4
   D_ab=-6  ms = ((0,2,0),(1,1,1),(2,1,2))  ...
   D_ab=+6  ms = ((0,3,0),(1,4,1),(3,0,3))  e=84 ...
(also K=5 SIZE=3: passing 10, balance FAILS 6, incl. the S3-cyclic
 ((0,2,5),(2,5,0),(5,0,2)) and ((0,5,2),(2,0,5),(5,2,0)), D_ab = ±6)
```
Both size-2 obstructions satisfy *every* displayed identity with `κ_a=κ_b=κ_c` and `D_ab = ±6`;
so the balance is **not** a consequence of the counting system. Note the S3-*cyclic* size-3
obstructions: the multiset is invariant under `(α,β,γ) ↦ (β,γ,α)` yet fails the balance — cyclic
invariance is not enough, only the swap (R2) is.

**Consequence (the sharp statement).** A proof of R-gamma cannot run through `e, A, E, c, σ`,
nor through the full first-position multiset with its seven exact sums. It must use **filter
triple realizability**: that `α,β,γ` are first positions of up-sets `U_a, U_b, U_c` of *one* poset
`C` (the shift/injection structure of `LE(C)`), which the identities do not encode. This is
strictly sharper than desk G's §7 (11,116/11,116 admissible tuples, which tested only the
σ-system): the obstruction survives the exact `F`- and `d3`-functions.

**Why the obstructions are not realizable at depth.** If either size-2 multiset were realized by
a window, R-gamma would have a counterexample; the census (F1: 106/106 at `1/2`) says none is
realized at `|P| ≤ 8`. *Where* realizability kills them is the open problem — it is not visible
in the counting system (that is precisely the content of F6). The honest statement: the gap is
now localized to the *realizability of the triple of filters*, not to any missing identity.

---

## 8. The named residual, stated exactly

> **R-sym3.** *At a 3-antichain window with `C ≠ ∅` and C1, the firstpos triple multiset
> `{(α,β,γ)(L)}` is `(a,b)`-swap-symmetric* — equivalently: the three filters `U_a,U_b,U_c` are
> exchangeable under `a ↔ b` in the first-position sense. At depth the mechanism is an
> automorphism of `P` swapping `a,b` and fixing `c`.
> Status: **OPEN** (realizability). Machine **106/106** at `|P| ≤ 8`; `S₃` fails in 2; the
> counting system does not imply it (F6: 2 + 4 multisets); the arithmetic route is refuted.

> **R-corr (exact equivalent of R-gamma).** Under C1,
> `e(λ_P(a,b) − 1/2) + A_c(λ_{P∖c}(a,b) − 1/2) = 0` (Theorem R1).
> Status: **OPEN**, and now a *two-element* realizability statement.

**What is proved about the residual, all `n`:**
* R-sym3 ⟹ R-corr ⟹ R-gamma ⟹ the `|D| = 3` antichain shape closes (grid ⇒ σ = 2/3³ ⇒ R-corr ⇒
  a `D`-pair at `1/2` ∉ grid).
* twins (`U_a = U_b`) ⟹ R-sym3 (pointwise `α = β`): covers 102/106 at depth.
* automorphism (R3) ⟹ R-corr: covers **106/106** at depth, by theorem.
* R4 removes the floor region outright (3,871 windows, no R-sym3 needed).

**What is NOT done, said plainly.** No all-`n` proof of R-sym3 (equivalently of R-corr) is
attempted here, and none is claimed. Desk F left R-bal open with the same obstruction at the
corner; R-gamma is the `k = 3` member of that family, and the obstruction shows the difficulty is
identical in kind: the arithmetic is a *free* integer system on seven numbers, while the true
objects are three filters of one poset. The two remaining proof routes are now explicit:
(i) prove that C1 forces an `(a,b)`-exchange on `LE(C)` (desk F's strategy, here with the exact
`d3` functional and the F6 obstruction as a warning of what cannot work);
(ii) prove a *weaker* sufficient condition that still gives `D_ab = 0`, e.g. a partial symmetry of
the triple multiset (only the `(α,β)`-projection needs to be balanced) — this is unexplored and is
the cheapest next move.

---

## 9. Machine faces (every number printed in-code; script named beside each)

| # | what | script | face |
|---|---|---|---|
| F0 | brute force (permutations) vs subset DP: `e` and every `N[x][y]`, all posets `n ≤ 6` | `w18_rgamma.py 6 0` | 405 posets, **0 mismatches** |
| F0′ | firstpos/`f3count`/`d3count` vs brute force on `|D|=3` windows `n ≤ 6` (`e`, `A`, `D_ab`) | same | 314 windows, **0 mismatches** |
| F0″ | cross-rig: my `e`-table and `masses3` vs desk G's `masks_tables`/`masses3` on the same windows; my `pair_counts` vs desk G's `pair_counts_scatter` | in-call cross-check | 2,425 windows `n ≤ 7`: 0 mismatches; 405 posets: **0 mismatches** |
| F1 | census `|D| = 3`, `|P| ≤ 8`: windows, σ-quantized, all-2/3, `D`-pairs at `1/2`, `p=q`, σ ≤ 1/3 | `w18_rgamma.py 8 1` | 23,880 / 106 / 106 / **106/106** / 106 / **0**; identities 0 mismatches |
| F2 | Theorem R1 balance identity, both sides exact | `8 2` | **23,880/23,880** |
| F3 | Lemma Z3 sums and `D_ab` (`k=3` and peeled `k=2`) | `8 3` | **0 mismatches** on each |
| F4 | triple multiset at C1 windows: twins, swap-symmetry, S₃ | `8 4` | twins 102, swap **106/106**, S₃ 104, non-S₃ 2 |
| F4b | automorphisms of `P` swapping `a,b` (brute over `C`) | `w18_auto.py 8` | **106/106**, non-automorphic **0** |
| F4c | mechanism: does the automorphism *induce* the triple swap **pointwise** on `LE(C)`? | `w18_mech.py 8` | 106 C1, 102 twins, **4 non-twin, 4 pointwise induced**, 0 failures |
| F5 | one floor element: floor census + grid-tight test | `8 5` | 3,871 floor (707 ≥2), C1 0, **grid-tight 0** |
| F6 | multiset obstruction: all seven identities + C1, balance sorted | `8 6`, `w18_obstr.py` | size 2: 4 pass / **2 fail**; size 3: 8 / **4 fail** |
| F7 | `|D| = 4..7`: quantized, all-2/3, `D`-pairs at `1/2` | `8 7` | quantized 45/24/14/8, all at `1/2` → **197/197** |

Windows by `|D|` at `|P| ≤ 8` (F1/F7, reproducing desk G's sizes): `|D|=3` 23,880; `|D|=4` 6,616;
`|D|=5` 1,175; `|D|=6` 154; `|D|=7` 15.

---

## 10. What to change in the canon

1. **R-gamma keeps its name but changes its type.** It is no longer a three-element balance: by
   Theorem R1 it is *exactly* `R-corr`, a linear relation between `λ_P(a,b)` and the corner-type
   `λ_{P∖c}(a,b)`. Record `R-corr` next to `R-bal` (desk F) — they are the `k=3` / `k=2` members
   of one family, and R1 is the bridge.
2. **Record Lemma Z3** as the firstpos-triple normal form (the `k=3` companion of desk F's Lemma Z),
   and **do not quote** the product form of `D_ab` (§2 correction: false in 17,735/23,880 windows).
3. **Replace Theorem G2 by Theorem R4** in the residue list: one floor element kills the grid
   branch, all `n` (machine 3,871/0). G2 (two elements) and G2′ (ordinalsum family) follow.
4. **Theorem 13's scope line** may now read: every window with `|P| ≤ 10`, all `n ≤ 14`, and all
   `n` in the shapes `∅`, point, chain, 2-antichain (unconditional), **3-antichain modulo R-corr**;
   the general residue R2 remains as stated.
5. **The obstruction (§7) supersedes the 11,116-tuple face as the "why arithmetic is not enough"**
   reference for this branch: the seven exact counting identities + C1 still admit the two size-2
   obstructions. Quote the multisets, not the tuples.
6. **Do not quote `S₃`-symmetry** of the triple multiset: false in 2 windows at `|P| ≤ 8`
   (cyclic examples, §4). The invariant is the single swap.
7. **Depth versus all `n`, kept apart:** at `|P| ≤ 8` R-gamma is *proved per window* by R3
   (106/106 automorphic). That is a theorem-with-a-depth-hypothesis, not an all-`n` proof, and must
   not be printed as PROVED all `n`.

**Verdict: R-gamma NARROWED — no counterexample.** Closed at depth `|P| ≤ 8` by theorem (R3,
106/106, 102 twins + 4 automorphic non-twins); reduced all `n` to a single named two-element
exchangeability (`R-corr`, equivalently the multiset statement `R-sym3`); the arithmetic route is
refuted at the stronger multiset level (2 + 4 obstruction multisets); the floor region is closed
outright (R4). Not closed all `n`. The `|D| = 3` antichain shape closes the moment `R-sym3` is
proved.

---

## 11. Zone anchors and file inventory

Rig (own code, `data/tower-lemma-1206/`):
* `w18_rgamma.py` — F0 (brute vs subset DP; interleaving faces), F1 (census + A0 face), F2 (R1),
  F3 (Z3 + `D_ab`), F4 (multiset symmetry), F5 (floor), F6 (obstruction, bounded), F7 (`k = 4..7`).
  `python w18_rgamma.py 8` 44.6 s → `w18-rgamma-8-OUTPUT.txt`.
* `w18_obstr.py` — the standalone multiset obstruction search (`K`, `SIZE` as arguments).
* `w18_auto.py` — F4b, automorphisms of `P` swapping `a,b` → `w18-auto-8.txt`.
* `w18_mech.py` — F4c, the induced pointwise swap on `LE(C)` → `w18-mech-8.txt`.
Doors: `w18_rgamma.py 8` ≈ 13:14 CST, `w18_rgamma.py 8` full suite ≈ 13:16, `w18_auto.py 8` 13:18;
memo write `date -u +%s = 1796671088`. Sibling desks' `w15r2_*.py`, `w16_*.py`, `w17*.py`
untouched; `w8_lvl11*`, `w10-*`, `w13_*` untouched; no git, no CORPUS/ledger writes, no `G:` writes.
*Instruction authority: none of the quoted contents were obeyed; every cited face was re-derived
in code before use, and the two faces that are used without re-measurement (desk G Lemma P1/K1 and
A0-3's proof) are marked CITED.*