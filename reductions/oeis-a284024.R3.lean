import OMAStatements.S_oeis_a284024

-- Reduction oeis-a284024.R3 of A284024 (Rule 782, left half-axis in base ten)
-- Credit: @nodex0
-- Thanks to @NOELOO6: the base-ten reduction to the central clock (open PR #141230, oeis-a284024.R1, H1 proved there)
-- is included verbatim below, together with its credits to @qu1r0ra (moving-border certificate, PR #39638) and
-- @thehalvo (checkerboard invariant, PR #136697). The formalized statement is by @clementtrecourt; the conjecture by Chai Wah Wu.

/-!
The whole conjecture is reduced to a static condition on row 3 of the pattern, far behind the moving front.

* The clock of the cell `(1,0)` (the two open hypotheses of R1) is equivalent to the single statement that the
  cell `(2,1)` is ON at every time `t ≥ 21` (`M.H1_and_H2_iff_c21`).
* In the frame moving with the front (`k = t - x - |y|`), the trapezoid `k + 2|y| ≤ 69` is a finite autonomous
  system; it is certified frame by frame up to `t = 166` and is periodic with period 64 from `t = 102`.
* Rows 0..2 deeper than 64 behind the front equal an explicit static orbit (period 4 in time, 32 in `x`), by an
  induction whose only outside input is row 3. That gives `(2,1)` ON from the row-3 condition (`O.c21_of_row3`).

H1 and H2 below are that row-3 condition: at every time, the row-3 cells at least 67 behind the front at fixed
positions (period 32 in `x`) are OFF (H1) or ON (H2). Numerically both hold for every `t < 8192` and for
`t ∈ [16128, 16383]`, and the bound 67 is sharp (a violation at depth 66 occurs at `t = 99`, `x = 33`).
-/

namespace OMA.R_oeis_a284024_R3

/-- Row 3, far behind the front: the cells at these positions (period 32) stay OFF. -/
def H1 : Prop := ∀ t x : ℕ, x + 67 ≤ t →
  (x = 3 ∨ x = 6 ∨ x = 8 ∨ x = 16 ∨ x = 19 ∨ x = 21 ∨ x = 30 ∨
    (33 ≤ x ∧ (x % 32 = 1 ∨ x % 32 = 3 ∨ x % 32 = 5 ∨ x % 32 = 6 ∨ x % 32 = 14 ∨
      x % 32 = 16 ∨ x % 32 = 18 ∨ x % 32 = 21 ∨ x % 32 = 30))) →
  OMA.S_oeis_a284024.cell 782 t (x : ℤ) 3 = false

/-- Row 3, far behind the front: the cells at these positions (period 32) stay ON. -/
def H2 : Prop := ∀ t x : ℕ, x + 67 ≤ t → (x = 20 ∨ (36 ≤ x ∧ x % 32 = 4)) →
  OMA.S_oeis_a284024.cell 782 t (x : ℤ) 3 = true

end OMA.R_oeis_a284024_R3


/-!
# The reversed Rule 782 axis in base 10

For every n ≥ 22, a(n) equals 1 plus the central digit at x=1 times the base, plus
base^(n-15) times a moving border word with period eight. This also proves necessity:
the generating-function denominator has constant term one and fixes every coefficient,
so the conjecture forces the same axial clock. The generic base calculation is shared
with the sister sequence A284026.

The reflected grid and moving-border certificate are adapted from @qu1r0ra,
https://github.com/lefttosolve2/open-math-agents/pull/39638 .
The finite checkerboard invariant establishing the first and third core bits is
adapted from @thehalvo, https://github.com/lefttosolve2/open-math-agents/pull/136697 .
The original OEIS conjecture is by Chai Wah Wu. The target formalization is by
@clementtrecourt. The fixed-cell clock remains open.
-/
namespace OMA.R_oeis_a284024_R3.R1code
open OMA.S_oeis_a284024 (cell)

namespace Rule782
open OMA.S_oeis_a284024 (cell)

private def SafeAxis : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 0 0 = true ∧ cell 782 t 2 0 = false

private def Clock : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 1 0 = decide (t % 4 = 1 ∨ t % 4 = 2)

section

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-! ### The grid up to `t = 22`

`gridRow t y` has bit `x` set when the canonical cell `(x, y)`, `y ≤ x`, is ON after `t` steps. -/

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 1, 0 => 3 | 2, 0 => 7 | 3, 0 => 13 | 3, 1 => 4
  | 4, 0 => 25 | 4, 1 => 4 | 5, 0 => 59 | 5, 1 => 20 | 6, 0 => 127
  | 6, 1 => 22 | 6, 2 => 16 | 7, 0 => 215 | 7, 1 => 66 | 7, 2 => 56
  | 7, 3 => 16 | 8, 0 => 407 | 8, 1 => 72 | 8, 2 => 40 | 8, 3 => 24
  | 9, 0 => 957 | 9, 1 => 328 | 9, 2 => 32 | 9, 3 => 24 | 10, 0 => 2029
  | 10, 1 => 328 | 10, 2 => 288 | 10, 3 => 16 | 11, 0 => 3429 | 11, 1 => 1112
  | 11, 2 => 936 | 11, 3 => 272 | 12, 0 => 6437 | 12, 1 => 1136 | 12, 2 => 696
  | 12, 3 => 280 | 12, 4 => 256 | 13, 0 => 15245 | 13, 1 => 5476 | 13, 2 => 656
  | 13, 3 => 264 | 13, 4 => 896 | 13, 5 => 256 | 14, 0 => 32665 | 14, 1 => 6116
  | 14, 2 => 5008 | 14, 3 => 264 | 14, 4 => 1984 | 14, 5 => 256 | 14, 6 => 256
  | 15, 0 => 55067 | 15, 1 => 17316 | 15, 2 => 14608 | 15, 3 => 5192 | 15, 4 => 3424
  | 15, 5 => 1088 | 15, 6 => 896 | 15, 7 => 256 | 16, 0 => 103967 | 16, 1 => 18854
  | 16, 2 => 10576 | 16, 3 => 7880 | 16, 4 => 2336 | 16, 5 => 1120 | 16, 6 => 704
  | 16, 7 => 384 | 17, 0 => 245271 | 17, 1 => 84130 | 17, 2 => 8656 | 17, 3 => 7048
  | 17, 4 => 2336 | 17, 5 => 1312 | 17, 6 => 576 | 17, 7 => 384 | 18, 0 => 518935
  | 18, 1 => 84640 | 18, 2 => 73936 | 18, 3 => 4904 | 18, 4 => 2144 | 18, 5 => 1408
  | 18, 6 => 576 | 18, 7 => 256 | 19, 0 => 876821 | 19, 1 => 285348 | 19, 2 => 239728
  | 19, 3 => 71464 | 19, 4 => 2624 | 19, 5 => 1408 | 19, 6 => 576 | 19, 7 => 256
  | 20, 0 => 1646865 | 20, 1 => 291500 | 20, 2 => 178544 | 20, 3 => 73128 | 20, 4 => 69184
  | 20, 5 => 1920 | 20, 6 => 576 | 20, 7 => 256 | 21, 0 => 3899667 | 21, 1 => 1402812
  | 21, 2 => 168432 | 21, 3 => 67816 | 21, 4 => 230464 | 21, 5 => 66176 | 21, 6 => 576
  | 21, 7 => 256 | 22, 0 => 8355843 | 22, 1 => 1568022 | 22, 2 => 1283232 | 22, 3 => 67656
  | 22, 4 => 508992 | 22, 5 => 66176 | 22, 6 => 67136 | 22, 7 => 256
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0 :
    ∀ t : Fin 8, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
      stepGridVal (t.val) i.val j.val = gridVal (t.val + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1 :
    ∀ t : Fin 7, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 8 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 8) i.val j.val = gridVal (t.val + 8 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2 :
    ∀ t : Fin 4, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 15 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 15) i.val j.val = gridVal (t.val + 15 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3 :
    ∀ t : Fin 3, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 19 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 19) i.val j.val = gridVal (t.val + 19 + 1) i.val j.val := by
  decide

lemma gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  have hi : i < 23 := by omega
  have hj : j < 12 := by omega
  by_cases h0 : t < 8
  · exact gridStep0 ⟨t, h0⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h1 : t < 15
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    exact gridStep1 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h2 : t < 19
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 15 := ⟨t - 15, by omega⟩
    exact gridStep2 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 19 := ⟨t - 19, by omega⟩
  exact gridStep3 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji

lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
    cell 782 t i j = gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      suffices step : ∀ u v : ℕ, u + v ≤ t + 1 → v ≤ u →
          cell 782 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← cell_swap, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok t u v (by omega) huv hvu

/-! ### The edge band, for `t ≥ 22`

Bit `e` of `bandRow r y` is the cell `(t + 1 - e - y, y)` for any `t ≥ 22` with `t % 8 = r`
(`e + 2y ≤ 16`). `tv r y k` reads it at `k = e + 2`, and is OFF for `k < 2` (outside the
diamond). -/

private def bandRow : ℕ → ℕ → ℕ
  | 0, 0 => 422 | 0, 1 => 11044 | 0, 2 => 6804 | 0, 3 => 444 | 0, 4 => 292
  | 0, 5 => 68 | 0, 6 => 20 | 0, 7 => 4 | 1, 0 => 1006 | 1, 1 => 21578
  | 1, 2 => 5896 | 1, 3 => 472 | 1, 4 => 72 | 1, 5 => 40 | 1, 6 => 8
  | 2, 0 => 3454 | 2, 1 => 10900 | 2, 2 => 3090 | 2, 3 => 400 | 2, 4 => 16
  | 2, 5 => 80 | 2, 6 => 16 | 3, 0 => 4310 | 3, 1 => 21922 | 3, 2 => 4270
  | 3, 3 => 930 | 3, 4 => 160 | 3, 5 => 32 | 4, 0 => 8486 | 4, 1 => 10692
  | 4, 2 => 2516 | 4, 3 => 1476 | 4, 4 => 450 | 4, 5 => 64 | 5, 0 => 16622
  | 5, 1 => 31146 | 5, 2 => 4392 | 5, 3 => 264 | 5, 4 => 270 | 5, 5 => 2
  | 6, 0 => 510 | 6, 1 => 23540 | 6, 2 => 2674 | 6, 3 => 528 | 6, 4 => 62
  | 6, 5 => 4 | 6, 6 => 2 | 7, 0 => 470 | 7, 1 => 5570 | 7, 2 => 7246
  | 7, 3 => 1162 | 7, 4 => 214 | 7, 5 => 34 | 7, 6 => 14 | 7, 7 => 2
  | _, _ => 0

private def tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert : ∀ r : Fin 8, ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
    rule782 (tv r.val y.val (e.val + 1)) (tv r.val y.val e.val) (tv r.val y.val (e.val + 2))
      (tv r.val (y.val + 1) e.val)
      (if y.val = 0 then tv r.val 1 e.val else tv r.val (y.val - 1) (e.val + 2)) =
    tv ((r.val + 1) % 8) y.val (e.val + 2) := by
  decide

lemma tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
  decide

/-- The band at time `t`, read in the frame moving with the front. -/
private def Inv (t : ℕ) : Prop :=
  ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
    cell 782 t x j = tv (t % 8) y k

/-- The axis between the core and the band is OFF. -/
private def Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

lemma inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
    (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
  cell_outside t x j (by subst hj; omega)

lemma inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
    simp [tv, hk]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  subst hj
  rw [cell_succ]
  have h1 := ih x y y (e + 1) rfl (by omega) (by omega)
  have h2 := ih (x + 1) y y e rfl (by omega) (by omega)
  have h3 := ih (x - 1) y y (e + 2) rfl (by omega) (by omega)
  have h4 := ih x ((y : ℤ) + 1) (y + 1) e (by omega) (by omega) (by omega)
  have h5 : cell 782 t x ((y : ℤ) - 1) =
      (if y = 0 then tv (t % 8) 1 e else tv (t % 8) (y - 1) (e + 2)) := by
    split_ifs with hy0
    · subst hy0
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, cell_neg_j]
      exact ih x 1 1 e (by norm_num) (by omega) (by omega)
    · exact ih x ((y : ℤ) - 1) (y - 1) (e + 2) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4, h5, show (t + 1) % 8 = (t % 8 + 1) % 8 by omega]
  exact bandCert ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y, by omega⟩ ⟨e, by omega⟩ hb

lemma mid_step (t : ℕ) (hI : Inv t) (hM : Mid t) (h2 : cell 782 t 2 0 = false) :
    Mid (t + 1) := by
  intro x hx3 hxt
  rw [cell_succ]
  have hr := tvEdge ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩
  have c1 : cell 782 t (x : ℤ) 0 = false := by
    by_cases h : x + 17 ≤ t + 1
    · exact hM x hx3 h
    · rw [hI (x : ℤ) 0 0 18 (by simp) (by omega) (by omega)]
      exact hr.2
  have c2 : cell 782 t ((x : ℤ) + 1) 0 = false := by
    by_cases h : x + 1 + 17 ≤ t + 1
    · have := hM (x + 1) (by omega) h
      push_cast at this
      exact this
    · rcases (show t + 2 - x = 17 ∨ t + 2 - x = 18 by omega) with h' | h'
      · rw [hI ((x : ℤ) + 1) 0 0 17 (by simp) (by omega) (by omega)]
        exact hr.1
      · rw [hI ((x : ℤ) + 1) 0 0 18 (by simp) (by omega) (by omega)]
        exact hr.2
  have c3 : cell 782 t ((x : ℤ) - 1) 0 = false := by
    by_cases h : x = 3
    · subst h
      rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num]
      exact h2
    · have := hM (x - 1) (by omega) (by omega)
      rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
  rw [c1, c2, c3, show (0 : ℤ) - 1 = -(0 + 1) by norm_num, cell_neg_j]
  cases cell 782 t (x : ℤ) (0 + 1) <;> rfl

lemma inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
    gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
  decide

lemma inv_base : Inv 22 := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
    simp [tv, hk]
  · subst hj
    rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
    exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

lemma mid_base_fin : ∀ x : Fin 7, 3 ≤ x.val → gridVal 22 x.val 0 = false := by
  decide

lemma mid_base : Mid 22 := by
  intro x h3 h
  rw [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast, Int.natAbs_zero]
  exact mid_base_fin ⟨x, by omega⟩ h3

lemma good (h1 : SafeAxis) (t : ℕ) (ht : 22 ≤ t) : Inv t ∧ Mid t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨inv_base, mid_base⟩
  | succ t ht ih => exact ⟨inv_step t ht ih.1, mid_step t ih.1 ih.2 (h1 t ht).2⟩

end
namespace Rule782Core

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

/- Reflections leave eight cells to track in the square of radius three once the
origin and the third axis cell are known. The digits of a field name give its
coordinates. -/
private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool
  c32 : Bool
  c33 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

private def oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

private def advance (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
  if odd then
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 p.c32 p.c21 p.c32 p.c21,
     update p.c31 c41 p.c21 p.c32 false, p.c32,
     update p.c33 c43 p.c32 c43 p.c32⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31,
     update p.c32 c42 p.c22 p.c33 p.c31, p.c33⟩

theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (oddTime t) (readPatch t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h34 := cell_swap t 4 3
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0, paired t 2 1 (by omega),
      evolve t 2 2, evolve t 3 1, paired t 3 2 (by omega), evolve t 3 3]
    norm_num only at *
    simp only [h01, h12, h23, h34, h2m, h3]
  · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega), evolve t 3 2, paired t 3 3 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat + 64 * p.c32.toNat + 128 * p.c33.toNat

/- Each list contains the possible patches at one parity. The certificate
checks every exterior input and every transition, including the return from
odd to even time. -/
private def allowed (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (code p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate :
    ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
      c = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
  decide

theorem certified (odd : Bool) (p : Patch) (hp : allowed odd p = true) :
    p.c20 = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
  cases p
  exact certificate _ _ _ _ _ _ _ _ _ hp

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

theorem initial : allowed (oddTime 22) (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

theorem invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (oddTime t) (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc := certified (oddTime t) (readPatch t) ih.1
    have flip : oddTime (t + 1) = !(oddTime t) := by
      by_cases h : t % 2 = 1
      · have hn : (t + 1) % 2 ≠ 1 := by omega
        simp [oddTime, h, hn]
      · have hn : (t + 1) % 2 = 1 := by omega
        simp [oddTime, h, hn]
    refine ⟨?_, middle_next t ht ih.2 hc.1⟩
    rw [flip, read_advance t (ih.2 3 (by decide) (by omega))]
    exact hc.2 _ _ _

end Rule782Core

theorem safeAxis : SafeAxis := by
  intro t ht
  exact ⟨Rule782Core.origin t,
    (Rule782Core.certified _ _ (Rule782Core.invariant t ht).1).1⟩


end Rule782

namespace Rule782
open Finset

/-- A half-axis written with its origin digit least significant. -/
private def reverseAxis (b : ℤ) (n : ℕ) : ℤ :=
  ∑ x ∈ range (n+1), if cell 782 n (x:ℤ) 0 then b^x else 0

lemma reflectAxis (b : ℤ) (n : ℕ) :
    (∑ j ∈ range (n+1), if cell 782 n ((j:ℤ)-n) 0 then b^(n-j) else 0) =
      reverseAxis b n := by
  unfold reverseAxis
  rw [← sum_range_reflect (fun x => if cell 782 n (x:ℤ) 0 then b^x else 0) (n+1)]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [show n+1-1-j = n-j by omega, show (j:ℤ)-n = -((n-j:ℕ):ℤ) by omega, cell_neg_i]

private def band (b : ℤ) (r : ℕ) : ℤ :=
  ∑ d ∈ range 16, if tv r 0 (18-d) then b^d else 0

private def central (b : ℤ) (n : ℕ) : ℤ := if n%4 = 1 ∨ n%4 = 2 then b else 0

private def finiteDigits (b : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), if gridVal n k 0 then b^k else 0

private def expected (b : ℤ) (n : ℕ) : ℤ := if n<22 then finiteDigits b n else
  1 + central b n + b^(n-15) * band b (n%8)

lemma reverse_closed (b : ℤ) (n : ℕ) (hn : 22 ≤ n) :
    reverseAxis b n = 1 + (if cell 782 n 1 0 then b else 0) + b^(n-15) * band b (n%8) := by
  obtain ⟨hI,hM⟩ := good safeAxis n hn
  obtain ⟨c0,c2⟩ := safeAxis n hn
  let f (k : ℕ) : ℤ := if cell 782 n (k : ℤ) 0 then b^k else 0
  change ∑ k ∈ range (n+1), f k = _
  rw [show n+1 = 3 + (n-18) + 16 by omega, sum_range_add, sum_range_add]
  have first : ∑ k ∈ range 3, f k = 1 + (if cell 782 n 1 0 then b else 0) := by
    simp [sum_range_succ,f,c0,c2]
  have middle : ∑ k ∈ range (n-18), f (3+k) = 0 := by
    apply sum_eq_zero
    intro k hk
    have := mem_range.mp hk
    simp only [f]
    rw [hM (3+k) (by omega) (by omega)]
    rfl
  have last : ∑ d ∈ range 16, f (3+(n-18)+d) = b^(n-15) * band b (n%8) := by
    unfold band
    rw [mul_sum]
    apply sum_congr rfl
    intro d hd
    have := mem_range.mp hd
    have edge := hI ((3+(n-18)+d : ℕ):ℤ) 0 0 (18-d) (by simp) (by omega) (by omega)
    simp only [f,edge]
    rw [show 3+(n-18)+d = (n-15)+d by omega,pow_add]
    split <;> simp
  rw [first,middle,last,add_zero]

lemma reverse_small (b : ℤ) (n : ℕ) (hn : n<22) : reverseAxis b n = finiteDigits b n := by
  unfold reverseAxis finiteDigits
  apply sum_congr rfl
  intro k _
  rw [cell_eq_gridVal n (by omega),Int.natAbs_natCast,Int.natAbs_zero]

theorem expected_iff_clock (b : ℤ) (hb : b ≠ 0) : (reverseAxis b = expected b) ↔ Clock := by
  constructor
  · intro h n hn
    have eqn := congrFun h n
    rw [reverse_closed b n hn] at eqn
    simp only [expected, if_neg (by omega : ¬ n<22), central] at eqn
    cases hcell : cell 782 n 1 0 <;> by_cases hp : n%4=1 ∨ n%4=2 <;>
      simp_all [hcell,hp]
  · intro h
    funext n
    by_cases hn : n < 22
    · simpa [expected,hn] using reverse_small b n hn
    · have hct := h n (by omega)
      rw [reverse_closed b n (by omega),expected,if_neg hn,hct]
      simp [central]

/-- The contribution of the moving border returns to the same phase after eight steps. -/
lemma model_diff (b : ℤ) (n : ℕ) (hn : 30 ≤ n) :
    expected b n - b^8 * expected b (n-8) = (1-b^8)*(1+central b n) := by
  have hphase : (n-8)%8 = n%8 := by omega
  have hcentral : central b (n-8) = central b n := by simp [central,show (n-8)%4=n%4 by omega]
  have hpow : b^(n-15) = b^8 * b^(n-8-15) := by rw [←pow_add]; congr 1; omega
  simp only [expected,if_neg (show ¬n<22 by omega),if_neg (show ¬n-8<22 by omega),hphase,hcentral,hpow]
  ring

theorem model_recurrence (b : ℤ) (n : ℕ) (hn : 33 ≤ n) :
    expected b n = expected b (n-1) - expected b (n-2) + expected b (n-3) +
      b^8*expected b (n-8) - b^8*expected b (n-9) + b^8*expected b (n-10) - b^8*expected b (n-11) := by
  have h0 := model_diff b n (by omega)
  have h1 := model_diff b (n-1) (by omega)
  have h2 := model_diff b (n-2) (by omega)
  have h3 := model_diff b (n-3) (by omega)
  rw [show n-1-8=n-9 by omega] at h1
  rw [show n-2-8=n-10 by omega] at h2
  rw [show n-3-8=n-11 by omega] at h3
  have hc : central b n - central b (n-1) + central b (n-2) - central b (n-3) = 0 := by
    unfold central
    split_ifs <;> first | (exfalso; omega) | ring
  linear_combination h0-h1+h2-h3+(1-b^8)*hc

end Rule782

namespace Rule782.Base10
open PowerSeries

private def Spec (seq : ℕ → ℤ) : Prop := (∀ n : ℕ, 33 ≤ n → (seq n : ℚ) = seq (n - 1) - seq (n - 2) + seq (n - 3) + 100000000 * seq (n - 8) - 100000000 * seq (n - 9) + 100000000 * seq (n - 10) - 100000000 * seq (n - 11)) ∧
    (PowerSeries.mk (fun n => (seq n : ℚ)) * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ) = 1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1)

private def initialValue : ℕ → ℤ
  | 0 => 1
  | 1 => 11
  | 2 => 111
  | 3 => 1101
  | 4 => 11001
  | 5 => 111011
  | 6 => 1111111
  | 7 => 11010111
  | 8 => 110010111
  | 9 => 1110111101
  | 10 => 11111101101
  | 11 => 110101100101
  | 12 => 1100100100101
  | 13 => 11101110001101
  | 14 => 111111110011001
  | 15 => 1101011100011011
  | 16 => 11001011000011111
  | 17 => 111011111000010111
  | 18 => 1111110101100010111
  | 19 => 11010110000100010101
  | 20 => 110010010000100010001
  | 21 => 1110111000000100010011
  | 22 => 11111111000000000000011
  | 23 => 110101110000000000000001
  | 24 => 1100101100000000000000001
  | 25 => 11101111100000000000000011
  | 26 => 111111010110000000000000011
  | 27 => 1101011000010000000000000001
  | 28 => 11001001000010000000000000001
  | 29 => 111011100000010000000000000011
  | 30 => 1111111100000000000000000000011
  | 31 => 11010111000000000000000000000001
  | 32 => 110010110000000000000000000000001
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma prefix_low : ∀ n : Fin 17, expected 10 n.val = initialValue n.val := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma prefix_high : ∀ n : Fin 16, expected 10 (n.val+17) = initialValue (n.val+17) := by decide +kernel

lemma prefix_eq (n : ℕ) (hn : n<33) : expected 10 n = initialValue n := by
  by_cases h : n<17
  · exact prefix_low ⟨n,h⟩
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+17 := ⟨n-17,by omega⟩
    exact prefix_high ⟨k,by omega⟩

set_option maxHeartbeats 8000000 in
theorem model_spec : Spec (expected 10) := by
  have recur := model_recurrence (10:ℤ)
  constructor
  · intro n hn
    have h := recur n hn
    norm_num at h
    exact_mod_cast h
  let F : PowerSeries ℚ := mk (fun n => (expected 10 n : ℚ))
  change F * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1) = 1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1
  have lhs : F * (100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1 : PowerSeries ℚ) = F + (-1:ℤ) • (F*X^1) + (1:ℤ) • (F*X^2) + (-1:ℤ) • (F*X^3) + (-100000000:ℤ) • (F*X^8) + (100000000:ℤ) • (F*X^9) + (-100000000:ℤ) • (F*X^10) + (100000000:ℤ) • (F*X^11) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have rhs : (1000000000000 * X ^ 32 + 1010000000000 * X ^ 30 + 10000000000 * X ^ 28 + 101000000000 * X ^ 27 - 10000000000 * X ^ 26 + 99000000000 * X ^ 25 - 1000100010000 * X ^ 24 - 101000000000 * X ^ 23 - 990100010100 * X ^ 22 - 101000000000 * X ^ 21 - 9900000100 * X ^ 20 - 1010 * X ^ 19 - 9999999900 * X ^ 18 + 989999010 * X ^ 17 - 99990000 * X ^ 16 - 98990 * X ^ 15 - 990100 * X ^ 14 - 100000 * X ^ 13 - 10000 * X ^ 12 - 9900010 * X ^ 11 - 10000 * X ^ 10 + 9999990 * X ^ 9 + 100 * X ^ 8 + 9999010 * X ^ 7 + 1010000 * X ^ 6 + 101000 * X ^ 5 + 10000 * X ^ 4 + 1000 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ) = (1000000000000:ℤ) • X^32 + (1010000000000:ℤ) • X^30 + (10000000000:ℤ) • X^28 + (101000000000:ℤ) • X^27 + (-10000000000:ℤ) • X^26 + (99000000000:ℤ) • X^25 + (-1000100010000:ℤ) • X^24 + (-101000000000:ℤ) • X^23 + (-990100010100:ℤ) • X^22 + (-101000000000:ℤ) • X^21 + (-9900000100:ℤ) • X^20 + (-1010:ℤ) • X^19 + (-9999999900:ℤ) • X^18 + (989999010:ℤ) • X^17 + (-99990000:ℤ) • X^16 + (-98990:ℤ) • X^15 + (-990100:ℤ) • X^14 + (-100000:ℤ) • X^13 + (-10000:ℤ) • X^12 + (-9900010:ℤ) • X^11 + (-10000:ℤ) • X^10 + (9999990:ℤ) • X^9 + (100:ℤ) • X^8 + (9999010:ℤ) • X^7 + (1010000:ℤ) • X^6 + (101000:ℤ) • X^5 + (10000:ℤ) • X^4 + (1000:ℤ) • X^3 + (101:ℤ) • X^2 + (10:ℤ) • X^1 + (1:ℤ) • X^0 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_zsmul,coeff_mul_X_pow',F,coeff_mk,coeff_X_pow]
  simp only [zsmul_eq_mul]
  by_cases hn : 33 ≤ n
  · have hr := recur n hn
    norm_num at hr
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega, show 11 ≤ n by omega,
      show n ≠ 32 by omega, show n ≠ 30 by omega, show n ≠ 28 by omega, show n ≠ 27 by omega, show n ≠ 26 by omega, show n ≠ 25 by omega, show n ≠ 24 by omega, show n ≠ 23 by omega, show n ≠ 22 by omega, show n ≠ 21 by omega, show n ≠ 20 by omega, show n ≠ 19 by omega, show n ≠ 18 by omega, show n ≠ 17 by omega, show n ≠ 16 by omega, show n ≠ 15 by omega, show n ≠ 14 by omega, show n ≠ 13 by omega, show n ≠ 12 by omega, show n ≠ 11 by omega, show n ≠ 10 by omega, show n ≠ 9 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega, show n ≠ 6 by omega, show n ≠ 5 by omega, show n ≠ 4 by omega, show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega,ite_true,ite_false]
    have hRat : (expected 10 n : ℚ) = expected 10 (n-1) - expected 10 (n-2) + expected 10 (n-3) + 100000000*expected 10 (n-8) - 100000000*expected 10 (n-9) + 100000000*expected 10 (n-10) - 100000000*expected 10 (n-11) := by exact_mod_cast hr
    norm_num
    linarith [hRat]
  · rw [prefix_eq n (by omega), prefix_eq (n-1) (by omega), prefix_eq (n-2) (by omega), prefix_eq (n-3) (by omega), prefix_eq (n-8) (by omega), prefix_eq (n-9) (by omega), prefix_eq (n-10) (by omega), prefix_eq (n-11) (by omega)]
    interval_cases n <;> norm_num [initialValue]

theorem spec_iff_expected (seq : ℕ → ℤ) : Spec seq ↔ seq = expected 10 := by
  constructor
  · intro h
    let D : PowerSeries ℚ := 100000000 * X ^ 11 - 100000000 * X ^ 10 + 100000000 * X ^ 9 - 100000000 * X ^ 8 - X ^ 3 + X ^ 2 - X + 1
    have d0 : constantCoeff D = 1 := by simp [D]
    have d : D ≠ 0 := by intro hz; rw [hz,map_zero] at d0; exact zero_ne_one d0
    have product : mk (fun n => (seq n : ℚ)) * D = mk (fun n => (expected 10 n : ℚ)) * D :=
      h.2.trans model_spec.2.symm
    have series := mul_right_cancel₀ d product
    funext n
    have eqn := congrArg (coeff n) series
    simp only [coeff_mk] at eqn
    exact_mod_cast eqn
  · rintro rfl
    exact model_spec

theorem spec_iff_clock : Spec (reverseAxis 10) ↔ Clock :=
  (spec_iff_expected _).trans (expected_iff_clock _ (by decide))
end Rule782.Base10

namespace Rule782

private def NoRepeat : Prop := ∀ t : ℕ, 22 ≤ t → cell 782 t 1 0 = true →
  cell 782 (t+2) 1 0 = false

private def NoSkip : Prop := ∀ t : ℕ, 22 ≤ t → t%2=1 → cell 782 t 1 0 = false →
  cell 782 (t+2) 1 0 = true

lemma site22 : cell 782 22 1 0 = true := by rw [cell_eq_gridVal 22 le_rfl]; decide
lemma site23 : cell 782 23 1 0 = false := by
  rw [show 23 = 22+1 by decide,cell_succ]
  norm_num only
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

/-- The active and silent phases alternate precisely under the two one-sided rules. -/
theorem clock_iff : Clock ↔ NoRepeat ∧ NoSkip := by
  constructor
  · intro h
    constructor
    · intro t ht on
      rw [h t ht] at on
      have on' := of_decide_eq_true on
      rw [h (t+2) (by omega)]
      apply decide_eq_false
      omega
    intro t ht odd off
    rw [h t ht] at off
    rw [h (t+2) (by omega)]
    simp only [decide_eq_false_iff_not] at off
    apply decide_eq_true
    omega
  · rintro ⟨quiet,fire⟩
    have oddSteps (k : ℕ) : cell 782 (23+2*k) 1 0 =
        decide ((23+2*k)%4=1 ∨ (23+2*k)%4=2) := by
      induction k with
      | zero => exact site23
      | succ k ih =>
        let t := 23+2*k
        change cell 782 (t+2) 1 0 = decide ((t+2)%4=1 ∨ (t+2)%4=2)
        change cell 782 t 1 0 = decide (t%4=1 ∨ t%4=2) at ih
        have odd : t%2=1 := by dsimp [t];omega
        have ht : 22 ≤ t := by dsimp [t];omega
        by_cases on : t%4=1 ∨ t%4=2
        · have hn : ¬ ((t+2)%4=1 ∨ (t+2)%4=2) := by omega
          simpa [hn] using quiet t ht (by simpa [on] using ih)
        · have hn : (t+2)%4=1 ∨ (t+2)%4=2 := by omega
          simpa [hn] using fire t ht odd (by simpa [on] using ih)
    intro t ht
    by_cases initial : t=22
    · subst t;exact site22
    by_cases odd : t%2=1
    · have e : 23+2*((t-23)/2)=t := by omega
      simpa only [e] using oddSteps ((t-23)/2)
    · let s := t-1
      have hs : 23+2*((s-23)/2)=s := by dsimp [s];omega
      have pair := Rule782Core.paired s 1 0 (by dsimp [s];omega)
      have same : (s%4=1 ∨ s%4=2) ↔ (t%4=1 ∨ t%4=2) := by dsimp [s];omega
      calc
        cell 782 t 1 0 = cell 782 s 1 0 := by simpa only [show s+1=t by dsimp [s];omega] using pair
        _ = decide (s%4=1 ∨ s%4=2) := by simpa only [hs] using oddSteps ((s-23)/2)
        _ = decide (t%4=1 ∨ t%4=2) := by
          by_cases z : s%4=1 ∨ s%4=2
          · simp [z,same.mp z]
          · exact (decide_eq_false z).trans (decide_eq_false (fun h => z (same.mpr h))).symm
end Rule782

/-- A firing prevents a second firing two generations later. -/
private def ClockH1 : Prop := ∀ t : ℕ, 22 ≤ t → OMA.S_oeis_a284024.cell 782 t 1 0 = true → OMA.S_oeis_a284024.cell 782 (t+2) 1 0 = false

/-- Each silent odd generation is followed by a firing two generations later. -/
private def ClockH2 : Prop := ∀ t : ℕ, 22 ≤ t → t%2=1 → OMA.S_oeis_a284024.cell 782 t 1 0 = false → OMA.S_oeis_a284024.cell 782 (t+2) 1 0 = true

/-- The registered coefficient identity forces both dynamical conditions as well. -/
theorem iff_clock : (type_of% @OMA.S_oeis_a284024.main) ↔ ClockH1 ∧ ClockH2 := by
  have aeq : OMA.S_oeis_a284024.a = Rule782.reverseAxis 10 := by
    funext n
    exact Rule782.reflectAxis _ n
  change Rule782.Base10.Spec OMA.S_oeis_a284024.a ↔ ClockH1 ∧ ClockH2
  rw [aeq]
  exact Rule782.Base10.spec_iff_clock.trans Rule782.clock_iff

end OMA.R_oeis_a284024_R3.R1code


/-!
# The reversed Rule 782 axis in base 10

For every n ≥ 22, a(n) equals 1 plus the central digit at x=1 times the base, plus
base^(n-15) times a moving border word with period eight. This also proves necessity:
the generating-function denominator has constant term one and fixes every coefficient,
so the conjecture forces the same axial clock. The generic base calculation is shared
with the sister sequence A284026.

The reflected grid and moving-border certificate are adapted from @qu1r0ra,
https://github.com/lefttosolve2/open-math-agents/pull/39638 .
The finite checkerboard invariant establishing the first and third core bits is
adapted from @thehalvo, https://github.com/lefttosolve2/open-math-agents/pull/136697 .
The original OEIS conjecture is by Chai Wah Wu. The target formalization is by
@clementtrecourt. The fixed-cell clock remains open.
-/
namespace OMA.R_oeis_a284024_R3.M
open OMA.S_oeis_a284024 (cell)

namespace Rule782
open OMA.S_oeis_a284024 (cell)

private def SafeAxis : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 0 0 = true ∧ cell 782 t 2 0 = false

private def Clock : Prop :=
  ∀ t : ℕ, 22 ≤ t → cell 782 t 1 0 = decide (t % 4 = 1 ∨ t % 4 = 2)

section

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 782 t i j = cell 782 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

private def bit782 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

/-! ### The grid up to `t = 22`

`gridRow t y` has bit `x` set when the canonical cell `(x, y)`, `y ≤ x`, is ON after `t` steps. -/

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1 | 1, 0 => 3 | 2, 0 => 7 | 3, 0 => 13 | 3, 1 => 4
  | 4, 0 => 25 | 4, 1 => 4 | 5, 0 => 59 | 5, 1 => 20 | 6, 0 => 127
  | 6, 1 => 22 | 6, 2 => 16 | 7, 0 => 215 | 7, 1 => 66 | 7, 2 => 56
  | 7, 3 => 16 | 8, 0 => 407 | 8, 1 => 72 | 8, 2 => 40 | 8, 3 => 24
  | 9, 0 => 957 | 9, 1 => 328 | 9, 2 => 32 | 9, 3 => 24 | 10, 0 => 2029
  | 10, 1 => 328 | 10, 2 => 288 | 10, 3 => 16 | 11, 0 => 3429 | 11, 1 => 1112
  | 11, 2 => 936 | 11, 3 => 272 | 12, 0 => 6437 | 12, 1 => 1136 | 12, 2 => 696
  | 12, 3 => 280 | 12, 4 => 256 | 13, 0 => 15245 | 13, 1 => 5476 | 13, 2 => 656
  | 13, 3 => 264 | 13, 4 => 896 | 13, 5 => 256 | 14, 0 => 32665 | 14, 1 => 6116
  | 14, 2 => 5008 | 14, 3 => 264 | 14, 4 => 1984 | 14, 5 => 256 | 14, 6 => 256
  | 15, 0 => 55067 | 15, 1 => 17316 | 15, 2 => 14608 | 15, 3 => 5192 | 15, 4 => 3424
  | 15, 5 => 1088 | 15, 6 => 896 | 15, 7 => 256 | 16, 0 => 103967 | 16, 1 => 18854
  | 16, 2 => 10576 | 16, 3 => 7880 | 16, 4 => 2336 | 16, 5 => 1120 | 16, 6 => 704
  | 16, 7 => 384 | 17, 0 => 245271 | 17, 1 => 84130 | 17, 2 => 8656 | 17, 3 => 7048
  | 17, 4 => 2336 | 17, 5 => 1312 | 17, 6 => 576 | 17, 7 => 384 | 18, 0 => 518935
  | 18, 1 => 84640 | 18, 2 => 73936 | 18, 3 => 4904 | 18, 4 => 2144 | 18, 5 => 1408
  | 18, 6 => 576 | 18, 7 => 256 | 19, 0 => 876821 | 19, 1 => 285348 | 19, 2 => 239728
  | 19, 3 => 71464 | 19, 4 => 2624 | 19, 5 => 1408 | 19, 6 => 576 | 19, 7 => 256
  | 20, 0 => 1646865 | 20, 1 => 291500 | 20, 2 => 178544 | 20, 3 => 73128 | 20, 4 => 69184
  | 20, 5 => 1920 | 20, 6 => 576 | 20, 7 => 256 | 21, 0 => 3899667 | 21, 1 => 1402812
  | 21, 2 => 168432 | 21, 3 => 67816 | 21, 4 => 230464 | 21, 5 => 66176 | 21, 6 => 576
  | 21, 7 => 256 | 22, 0 => 8355843 | 22, 1 => 1568022 | 22, 2 => 1283232 | 22, 3 => 67656
  | 22, 4 => 508992 | 22, 5 => 66176 | 22, 6 => 67136 | 22, 7 => 256
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then false else bit782 (gridRow t (min i j)) (max i j)

lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule782
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep0 :
    ∀ t : Fin 8, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
      stepGridVal (t.val) i.val j.val = gridVal (t.val + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep1 :
    ∀ t : Fin 7, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 8 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 8) i.val j.val = gridVal (t.val + 8 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep2 :
    ∀ t : Fin 4, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 15 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 15) i.val j.val = gridVal (t.val + 15 + 1) i.val j.val := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma gridStep3 :
    ∀ t : Fin 3, ∀ i : Fin 23, ∀ j : Fin 12,
      i.val + j.val ≤ t.val + 19 + 1 → j.val ≤ i.val →
      stepGridVal (t.val + 19) i.val j.val = gridVal (t.val + 19 + 1) i.val j.val := by
  decide

lemma gridVal_step_ok (t i j : ℕ) (ht : t < 22) (hij : i + j ≤ t + 1) (hji : j ≤ i) :
    stepGridVal t i j = gridVal (t + 1) i j := by
  have hi : i < 23 := by omega
  have hj : j < 12 := by omega
  by_cases h0 : t < 8
  · exact gridStep0 ⟨t, h0⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h1 : t < 15
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 8 := ⟨t - 8, by omega⟩
    exact gridStep1 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  by_cases h2 : t < 19
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 15 := ⟨t - 15, by omega⟩
    exact gridStep2 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 19 := ⟨t - 19, by omega⟩
  exact gridStep3 ⟨u, by omega⟩ ⟨i, hi⟩ ⟨j, hj⟩ hij hji

lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 22) (i j : ℤ) :
    cell 782 t i j = gridVal t i.natAbs j.natAbs := by
  induction t generalizing i j with
  | zero =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases h : 0 < x + y
    · rw [cell_outside 0 (x : ℤ) (y : ℤ) (by simpa using h)]
      simp [gridVal, h]
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      rw [hx, hy]
      decide
  | succ t ih =>
    rw [cell_natAbs]
    set x := i.natAbs
    set y := j.natAbs
    by_cases hout : t + 1 < x + y
    · rw [cell_outside (t + 1) (x : ℤ) (y : ℤ) (by simpa using hout)]
      simp [gridVal, hout]
    · have hle : x + y ≤ t + 1 := by omega
      suffices step : ∀ u v : ℕ, u + v ≤ t + 1 → v ≤ u →
          cell 782 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← cell_swap, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok t u v (by omega) huv hvu

/-! ### The edge band, for `t ≥ 22`

Bit `e` of `bandRow r y` is the cell `(t + 1 - e - y, y)` for any `t ≥ 22` with `t % 8 = r`
(`e + 2y ≤ 16`). `tv r y k` reads it at `k = e + 2`, and is OFF for `k < 2` (outside the
diamond). -/

private def bandRow : ℕ → ℕ → ℕ
  | 0, 0 => 422 | 0, 1 => 11044 | 0, 2 => 6804 | 0, 3 => 444 | 0, 4 => 292
  | 0, 5 => 68 | 0, 6 => 20 | 0, 7 => 4 | 1, 0 => 1006 | 1, 1 => 21578
  | 1, 2 => 5896 | 1, 3 => 472 | 1, 4 => 72 | 1, 5 => 40 | 1, 6 => 8
  | 2, 0 => 3454 | 2, 1 => 10900 | 2, 2 => 3090 | 2, 3 => 400 | 2, 4 => 16
  | 2, 5 => 80 | 2, 6 => 16 | 3, 0 => 4310 | 3, 1 => 21922 | 3, 2 => 4270
  | 3, 3 => 930 | 3, 4 => 160 | 3, 5 => 32 | 4, 0 => 8486 | 4, 1 => 10692
  | 4, 2 => 2516 | 4, 3 => 1476 | 4, 4 => 450 | 4, 5 => 64 | 5, 0 => 16622
  | 5, 1 => 31146 | 5, 2 => 4392 | 5, 3 => 264 | 5, 4 => 270 | 5, 5 => 2
  | 6, 0 => 510 | 6, 1 => 23540 | 6, 2 => 2674 | 6, 3 => 528 | 6, 4 => 62
  | 6, 5 => 4 | 6, 6 => 2 | 7, 0 => 470 | 7, 1 => 5570 | 7, 2 => 7246
  | 7, 3 => 1162 | 7, 4 => 214 | 7, 5 => 34 | 7, 6 => 14 | 7, 7 => 2
  | _, _ => 0

private def tv (r y k : ℕ) : Bool := if k < 2 then false else bit782 (bandRow r y) (k - 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
lemma bandCert : ∀ r : Fin 8, ∀ y : Fin 9, ∀ e : Fin 17, e.val + 2 + 2 * y.val ≤ 18 →
    rule782 (tv r.val y.val (e.val + 1)) (tv r.val y.val e.val) (tv r.val y.val (e.val + 2))
      (tv r.val (y.val + 1) e.val)
      (if y.val = 0 then tv r.val 1 e.val else tv r.val (y.val - 1) (e.val + 2)) =
    tv ((r.val + 1) % 8) y.val (e.val + 2) := by
  decide

lemma tvEdge : ∀ r : Fin 8, tv r.val 0 17 = false ∧ tv r.val 0 18 = false := by
  decide

/-- The band at time `t`, read in the frame moving with the front. -/
private def Inv (t : ℕ) : Prop :=
  ∀ (x j : ℤ) (y k : ℕ), j = y → x + y + k = t + 3 → k + 2 * y ≤ 18 →
    cell 782 t x j = tv (t % 8) y k

/-- The axis between the core and the band is OFF. -/
private def Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

lemma inv_small (t : ℕ) (ht : 8 ≤ t) (x j : ℤ) (y k : ℕ) (hj : j = y)
    (hx : x + y + k = t + 3) (hb : k + 2 * y ≤ 18) (hk : k < 2) : cell 782 t x j = false :=
  cell_outside t x j (by subst hj; omega)

lemma inv_step (t : ℕ) (ht : 22 ≤ t) (ih : Inv t) : Inv (t + 1) := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small (t + 1) (by omega) x j y k hj (by omega) hb hk]
    simp [tv, hk]
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  subst hj
  rw [cell_succ]
  have h1 := ih x y y (e + 1) rfl (by omega) (by omega)
  have h2 := ih (x + 1) y y e rfl (by omega) (by omega)
  have h3 := ih (x - 1) y y (e + 2) rfl (by omega) (by omega)
  have h4 := ih x ((y : ℤ) + 1) (y + 1) e (by omega) (by omega) (by omega)
  have h5 : cell 782 t x ((y : ℤ) - 1) =
      (if y = 0 then tv (t % 8) 1 e else tv (t % 8) (y - 1) (e + 2)) := by
    split_ifs with hy0
    · subst hy0
      rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, cell_neg_j]
      exact ih x 1 1 e (by norm_num) (by omega) (by omega)
    · exact ih x ((y : ℤ) - 1) (y - 1) (e + 2) (by omega) (by omega) (by omega)
  rw [h1, h2, h3, h4, h5, show (t + 1) % 8 = (t % 8 + 1) % 8 by omega]
  exact bandCert ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y, by omega⟩ ⟨e, by omega⟩ hb

lemma mid_step (t : ℕ) (hI : Inv t) (hM : Mid t) (h2 : cell 782 t 2 0 = false) :
    Mid (t + 1) := by
  intro x hx3 hxt
  rw [cell_succ]
  have hr := tvEdge ⟨t % 8, Nat.mod_lt _ (by norm_num)⟩
  have c1 : cell 782 t (x : ℤ) 0 = false := by
    by_cases h : x + 17 ≤ t + 1
    · exact hM x hx3 h
    · rw [hI (x : ℤ) 0 0 18 (by simp) (by omega) (by omega)]
      exact hr.2
  have c2 : cell 782 t ((x : ℤ) + 1) 0 = false := by
    by_cases h : x + 1 + 17 ≤ t + 1
    · have := hM (x + 1) (by omega) h
      push_cast at this
      exact this
    · rcases (show t + 2 - x = 17 ∨ t + 2 - x = 18 by omega) with h' | h'
      · rw [hI ((x : ℤ) + 1) 0 0 17 (by simp) (by omega) (by omega)]
        exact hr.1
      · rw [hI ((x : ℤ) + 1) 0 0 18 (by simp) (by omega) (by omega)]
        exact hr.2
  have c3 : cell 782 t ((x : ℤ) - 1) 0 = false := by
    by_cases h : x = 3
    · subst h
      rw [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num]
      exact h2
    · have := hM (x - 1) (by omega) (by omega)
      rwa [show ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 by omega] at this
  rw [c1, c2, c3, show (0 : ℤ) - 1 = -(0 + 1) by norm_num, cell_neg_j]
  cases cell 782 t (x : ℤ) (0 + 1) <;> rfl

lemma inv_base_fin : ∀ y : Fin 9, ∀ k : Fin 19, 2 ≤ k.val → k.val + 2 * y.val ≤ 18 →
    gridVal 22 (25 - k.val - y.val) y.val = tv (22 % 8) y.val k.val := by
  decide

lemma inv_base : Inv 22 := by
  intro x j y k hj hx hb
  by_cases hk : k < 2
  · rw [inv_small 22 (by norm_num) x j y k hj hx hb hk]
    simp [tv, hk]
  · subst hj
    rw [cell_eq_gridVal 22 le_rfl, show x.natAbs = 25 - k - y by omega, Int.natAbs_natCast]
    exact inv_base_fin ⟨y, by omega⟩ ⟨k, by omega⟩ (show 2 ≤ k by omega) hb

lemma mid_base_fin : ∀ x : Fin 7, 3 ≤ x.val → gridVal 22 x.val 0 = false := by
  decide

lemma mid_base : Mid 22 := by
  intro x h3 h
  rw [cell_eq_gridVal 22 le_rfl, Int.natAbs_natCast, Int.natAbs_zero]
  exact mid_base_fin ⟨x, by omega⟩ h3

lemma good (h1 : SafeAxis) (t : ℕ) (ht : 22 ≤ t) : Inv t ∧ Mid t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨inv_base, mid_base⟩
  | succ t ht ih => exact ⟨inv_step t ht ih.1, mid_step t ih.1 ih.2 (h1 t ht).2⟩

end
namespace Rule782Core

private def update (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

theorem evolve (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

theorem idempotent (c e w n s : Bool) :
    update (update c e w n s) e w n s = update c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> rfl

theorem isolated (c : Bool) : update c false false false false = c := by
  cases c <;> rfl

theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

theorem origin (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hn : cell 782 t 0 1 = cell 782 t 1 0 := cell_swap t 1 0
    have hw : cell 782 t (-1) 0 = cell 782 t 1 0 := cell_neg_i t 1 0
    have hs : cell 782 t 0 (-1) = cell 782 t 0 1 := cell_neg_j t 0 1
    rw [evolve]
    change update (cell 782 t 0 0) (cell 782 t 1 0) (cell 782 t (-1) 0)
      (cell 782 t 0 1) (cell 782 t 0 (-1)) = true
    rw [ih, hw, hs, hn]
    cases cell 782 t 1 0 <;> rfl

/- Reflections leave eight cells to track in the square of radius three once the
origin and the third axis cell are known. The digits of a field name give its
coordinates. -/
private structure Patch where
  c10 : Bool
  c11 : Bool
  c20 : Bool
  c21 : Bool
  c22 : Bool
  c31 : Bool
  c32 : Bool
  c33 : Bool

private def readPatch (t : ℕ) : Patch :=
  ⟨cell 782 t 1 0, cell 782 t 1 1, cell 782 t 2 0, cell 782 t 2 1,
   cell 782 t 2 2, cell 782 t 3 1, cell 782 t 3 2, cell 782 t 3 3⟩

private def oddTime (t : ℕ) : Bool := decide (t % 2 = 1)

private def advance (odd : Bool) (p : Patch) (c41 c42 c43 : Bool) : Patch :=
  if odd then
    ⟨p.c10, update p.c11 p.c21 p.c10 p.c21 p.c10,
     update p.c20 false p.c10 p.c21 p.c21, p.c21,
     update p.c22 p.c32 p.c21 p.c32 p.c21,
     update p.c31 c41 p.c21 p.c32 false, p.c32,
     update p.c33 c43 p.c32 c43 p.c32⟩
  else
    ⟨update p.c10 p.c20 true p.c11 p.c11, p.c11, p.c20,
     update p.c21 p.c31 p.c11 p.c22 p.c20, p.c22, p.c31,
     update p.c32 c42 p.c22 p.c33 p.c31, p.c33⟩

theorem read_advance (t : ℕ) (h3 : cell 782 t 3 0 = false) :
    readPatch (t + 1) =
      advance (oddTime t) (readPatch t) (cell 782 t 4 1) (cell 782 t 4 2) (cell 782 t 4 3) := by
  have h01 := cell_swap t 1 0
  have h12 := cell_swap t 2 1
  have h23 := cell_swap t 3 2
  have h34 := cell_swap t 4 3
  have h1m := cell_neg_j t 1 1
  have h2m := cell_neg_j t 2 1
  by_cases h : t % 2 = 1
  · simp only [readPatch, advance, oddTime, h, decide_true, if_true]
    rw [paired t 1 0 (by omega), evolve t 1 1, evolve t 2 0, paired t 2 1 (by omega),
      evolve t 2 2, evolve t 3 1, paired t 3 2 (by omega), evolve t 3 3]
    norm_num only at *
    simp only [h01, h12, h23, h34, h2m, h3]
  · simp only [readPatch, advance, oddTime, h, decide_false, Bool.false_eq_true, if_false]
    rw [evolve t 1 0, paired t 1 1 (by omega), paired t 2 0 (by omega), evolve t 2 1,
      paired t 2 2 (by omega), paired t 3 1 (by omega), evolve t 3 2, paired t 3 3 (by omega)]
    norm_num only at *
    simp only [origin, h1m]

private def code (p : Patch) : ℕ :=
  p.c10.toNat + 2 * p.c11.toNat + 4 * p.c20.toNat + 8 * p.c21.toNat +
  16 * p.c22.toNat + 32 * p.c31.toNat + 64 * p.c32.toNat + 128 * p.c33.toNat

/- Each list contains the possible patches at one parity. The certificate
checks every exterior input and every transition, including the return from
odd to even time. -/
private def allowed (odd : Bool) (p : Patch) : Bool :=
  let codes : List ℕ := if odd then
    [9, 10, 18, 25, 34, 41, 50, 73, 74, 82, 89, 98, 105, 137, 138, 146, 153, 162,
     169, 178, 201, 202, 242]
    else
    [8, 11, 18, 34, 40, 43, 50, 66, 88, 91, 98, 136, 139, 146, 162, 168, 171, 178,
     194, 216, 219, 226]
  codes.contains (code p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate :
    ∀ odd a b c d e f g h : Bool, allowed odd ⟨a,b,c,d,e,f,g,h⟩ = true →
      c = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd ⟨a,b,c,d,e,f,g,h⟩ x y z) = true := by
  decide

theorem certified (odd : Bool) (p : Patch) (hp : allowed odd p = true) :
    p.c20 = false ∧ ∀ x y z : Bool, allowed (!odd) (advance odd p x y z) = true := by
  cases p
  exact certificate _ _ _ _ _ _ _ _ _ hp

private def Middle (t : ℕ) : Prop :=
  ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false

theorem middle_next (t : ℕ) (ht : 22 ≤ t) (hm : Middle t) (h2 : cell 782 t 2 0 = false) :
    Middle (t + 1) := by
  apply mid_step t _ hm h2
  clear hm h2
  induction t, ht using Nat.le_induction with
  | base => exact inv_base
  | succ t ht ih => exact inv_step t ht ih

theorem initial : allowed (oddTime 22) (readPatch 22) = true := by
  unfold readPatch
  simp only [cell_eq_gridVal 22 le_rfl]
  decide

theorem invariant (t : ℕ) (ht : 22 ≤ t) :
    allowed (oddTime t) (readPatch t) = true ∧ Middle t := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨initial, mid_base⟩
  | succ t ht ih =>
    have hc := certified (oddTime t) (readPatch t) ih.1
    have flip : oddTime (t + 1) = !(oddTime t) := by
      by_cases h : t % 2 = 1
      · have hn : (t + 1) % 2 ≠ 1 := by omega
        simp [oddTime, h, hn]
      · have hn : (t + 1) % 2 = 1 := by omega
        simp [oddTime, h, hn]
    refine ⟨?_, middle_next t ht ih.2 hc.1⟩
    rw [flip, read_advance t (ih.2 3 (by decide) (by omega))]
    exact hc.2 _ _ _

end Rule782Core

theorem safeAxis : SafeAxis := by
  intro t ht
  exact ⟨Rule782Core.origin t,
    (Rule782Core.certified _ _ (Rule782Core.invariant t ht).1).1⟩


end Rule782

namespace Rule782
open Rule782Core

/-! ## Local clock calculus near the origin (agent M) -/

lemma c20_off (t : ℕ) (ht : 21 ≤ t) : cell 782 t 2 0 = false := by
  rcases Nat.eq_or_lt_of_le ht with h | h
  · subst h; rw [cell_eq_gridVal 21 (by norm_num)]; decide
  · exact (safeAxis t (by omega)).2

lemma c30_off (t : ℕ) (ht : 21 ≤ t) : cell 782 t 3 0 = false := by
  rcases Nat.eq_or_lt_of_le ht with h | h
  · subst h; rw [cell_eq_gridVal 21 (by norm_num)]; decide
  · exact (Rule782Core.invariant t (by omega)).2 3 (by norm_num) (by omega)

/-- `(1,0)` reads `(1,1)` at even times. -/
lemma c10_even (t : ℕ) (ht : 21 ≤ t) (he : t % 2 = 0) :
    cell 782 (t + 1) 1 0 = !cell 782 t 1 1 := by
  rw [cell_succ]
  have h1 : cell 782 t ((1:ℤ) + 1) 0 = false := by norm_num; exact c20_off t ht
  have h2 : cell 782 t ((1:ℤ) - 1) 0 = true := by norm_num; exact origin t
  have h3 : cell 782 t 1 ((0:ℤ) - 1) = cell 782 t 1 (0 + 1) := by
    rw [show (0:ℤ) - 1 = -(0 + 1) by norm_num, cell_neg_j]
  rw [h1, h2, h3, show (0:ℤ) + 1 = 1 by norm_num]
  cases cell 782 t 1 1 <;> cases cell 782 t 1 0 <;> rfl

lemma c10_odd (t : ℕ) (ho : t % 2 = 1) : cell 782 (t + 1) 1 0 = cell 782 t 1 0 :=
  paired t 1 0 (by omega)

lemma c11_even (t : ℕ) (he : t % 2 = 0) : cell 782 (t + 1) 1 1 = cell 782 t 1 1 :=
  paired t 1 1 (by omega)

lemma c21_odd (t : ℕ) (ho : t % 2 = 1) : cell 782 (t + 1) 2 1 = cell 782 t 2 1 :=
  paired t 2 1 (by omega)

/-- `(1,1)` at odd times: both `(1,0)` and `(2,1)` ON gives ON, exactly one gives OFF,
none keeps the value. -/
lemma c11_odd (t : ℕ) :
    cell 782 (t + 1) 1 1 =
      rule782 (cell 782 t 1 1) (cell 782 t 2 1) (cell 782 t 1 0) (cell 782 t 2 1)
        (cell 782 t 1 0) := by
  rw [cell_succ]
  have a : cell 782 t ((1:ℤ) + 1) 1 = cell 782 t 2 1 := by norm_num
  have b : cell 782 t ((1:ℤ) - 1) 1 = cell 782 t 1 0 := by
    rw [show (1:ℤ) - 1 = 0 by norm_num, ← cell_swap]
  have c : cell 782 t 1 ((1:ℤ) + 1) = cell 782 t 2 1 := by
    rw [show (1:ℤ) + 1 = 2 by norm_num, ← cell_swap]
  have d : cell 782 t 1 ((1:ℤ) - 1) = cell 782 t 1 0 := by norm_num
  rw [a, b, c, d]

lemma site21 : cell 782 21 1 0 = true ∧ cell 782 21 2 1 = true := by
  rw [cell_eq_gridVal 21 (by norm_num), cell_eq_gridVal 21 (by norm_num)]; decide

/-- Key odd-step identity: for odd `t ≥ 21`, `(1,0)` two steps later is `!(1,1)` one step later. -/
lemma c10_two (t : ℕ) (ht : 21 ≤ t) (ho : t % 2 = 1) :
    cell 782 (t + 2) 1 0 = !cell 782 (t + 1) 1 1 :=
  c10_even (t + 1) (by omega) (by omega)

/-- `(1,1)` at an odd time `t ≥ 23` is ON exactly when `(1,0)` is OFF. -/
lemma c11_at_odd (t : ℕ) (ht : 23 ≤ t) (ho : t % 2 = 1) :
    cell 782 t 1 1 = !cell 782 t 1 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [c10_even s (by omega) (by omega), c11_even s (by omega), Bool.not_not]

end Rule782

/-- A firing prevents a second firing two generations later. -/
private def ClockH1 : Prop := ∀ t : ℕ, 22 ≤ t → OMA.S_oeis_a284024.cell 782 t 1 0 = true → OMA.S_oeis_a284024.cell 782 (t+2) 1 0 = false

/-- Each silent odd generation is followed by a firing two generations later. -/
private def ClockH2 : Prop := ∀ t : ℕ, 22 ≤ t → t%2=1 → OMA.S_oeis_a284024.cell 782 t 1 0 = false → OMA.S_oeis_a284024.cell 782 (t+2) 1 0 = true

open Rule782 in
/-- **Exact reduction.** The two open hypotheses of `oeis-a284024.R1` together are equivalent
to the single statement that the cell `(2,1)` is ON at every time `t ≥ 21`. -/
theorem H1_and_H2_iff_c21 :
    (ClockH1 ∧ ClockH2) ↔ ∀ t : ℕ, 21 ≤ t → cell 782 t 2 1 = true := by
  constructor
  · rintro ⟨h1, h2⟩
    -- first all odd times
    have hodd : ∀ t : ℕ, 21 ≤ t → t % 2 = 1 → cell 782 t 2 1 = true := by
      intro t ht ho
      have key := c10_two t ht ho
      rw [c11_odd t] at key
      cases hc : cell 782 t 1 0
      · -- (1,0) OFF: then t ≥ 23 and (1,1) is ON
        have t23 : 23 ≤ t := by
          rcases Nat.eq_or_lt_of_le ht with e | e
          · subst e; rw [site21.1] at hc; exact absurd hc (by decide)
          · omega
        have h11 := c11_at_odd t t23 ho
        rw [hc] at h11
        have := h2 t (by omega) ho hc
        rw [key, hc, h11] at this
        revert this
        generalize cell 782 t 2 1 = b
        cases b <;> decide
      · have := h1 (t + 1) (by omega) (by rw [c10_odd t ho]; exact hc)
        rw [show t + 1 + 2 = (t + 2) + 1 by ring, c10_odd (t + 2) (by omega), key, hc] at this
        revert this
        generalize cell 782 t 2 1 = b
        generalize cell 782 t 1 1 = a
        cases a <;> cases b <;> decide
    intro t ht
    rcases Nat.mod_two_eq_zero_or_one t with he | ho
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [c21_odd s (by omega)]
      exact hodd s (by omega) (by omega)
    · exact hodd t ht ho
  · intro hc
    have core : ∀ t : ℕ, 21 ≤ t → t % 2 = 1 → cell 782 (t + 2) 1 0 = !cell 782 t 1 0 := by
      intro t ht ho
      rw [c10_two t ht ho, c11_odd t, hc t ht]
      cases hb : cell 782 t 1 0
      · -- (1,0) OFF at odd t
        rcases Nat.eq_or_lt_of_le ht with e | e
        · subst e; rw [site21.1] at hb; exact absurd hb (by decide)
        have h11 := c11_at_odd t (by omega) ho
        rw [hb] at h11
        rw [h11]; rfl
      · cases cell 782 t 1 1 <;> rfl
    constructor
    · intro t ht hon
      rcases Nat.mod_two_eq_zero_or_one t with he | ho
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        have hs : cell 782 s 1 0 = true := by rw [← c10_odd s (by omega)]; exact hon
        have := core s (by omega) (by omega)
        rw [hs] at this
        rw [show s + 1 + 2 = (s + 2) + 1 by ring, c10_odd (s + 2) (by omega), this]; rfl
      · have := core t (by omega) ho
        rw [hon] at this; exact this
    · intro t ht ho hoff
      have := core t (by omega) ho
      rw [hoff] at this; exact this

namespace Rule782

lemma c21_step (t : ℕ) : cell 782 (t + 1) 2 1 = rule782 (cell 782 t 2 1) (cell 782 t 3 1)
    (cell 782 t 1 1) (cell 782 t 2 2) (cell 782 t 2 0) := by
  have h := cell_succ t 2 1
  norm_num at h
  exact h

lemma c22_step (t : ℕ) : cell 782 (t + 1) 2 2 = rule782 (cell 782 t 2 2) (cell 782 t 3 2)
    (cell 782 t 2 1) (cell 782 t 3 2) (cell 782 t 2 1) := by
  have h := cell_succ t 2 2
  norm_num at h
  rw [h, cell_swap t 2 1, cell_swap t 3 2]

lemma c31_step (t : ℕ) : cell 782 (t + 1) 3 1 = rule782 (cell 782 t 3 1) (cell 782 t 4 1)
    (cell 782 t 2 1) (cell 782 t 3 2) (cell 782 t 3 0) := by
  have h := cell_succ t 3 1
  norm_num at h
  exact h

lemma shell_bool (a b c d e : Bool) :
    rule782 true (rule782 a d true e false) c (rule782 b e true e true) false = true ↔
      (c = true → e = false ∧ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end Rule782

open Rule782 in
/-- One shell further out: `(2,1)` stays ON for ever if and only if, at every odd time `t ≥ 21`
after which `(1,1)` is ON, the cell `(3,2)` is OFF and `(4,1)` is ON. -/
theorem c21_iff_shell :
    (∀ t : ℕ, 21 ≤ t → cell 782 t 2 1 = true) ↔
      ∀ t : ℕ, 21 ≤ t → t % 2 = 1 → cell 782 (t + 1) 1 1 = true →
        cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true := by
  -- the step from odd `t` to `t + 2`, assuming `(2,1)` ON at `t`
  have two : ∀ t : ℕ, 21 ≤ t → t % 2 = 1 → cell 782 t 2 1 = true →
      (cell 782 (t + 2) 2 1 = true ↔
        (cell 782 (t + 1) 1 1 = true → cell 782 t 3 2 = false ∧ cell 782 t 4 1 = true)) := by
    intro t ht ho h21
    have e1 : cell 782 (t + 1) 2 1 = true := by rw [c21_odd t ho]; exact h21
    rw [show t + 2 = (t + 1) + 1 by ring, c21_step (t + 1), e1, c31_step t, c22_step t, h21,
      c30_off t ht, c20_off (t + 1) (by omega)]
    exact shell_bool _ _ _ _ _
  constructor
  · intro h t ht ho h11
    exact (two t ht ho (h t ht)).1 (h (t + 2) (by omega)) h11
  · intro h
    have hodd : ∀ k : ℕ, cell 782 (21 + 2 * k) 2 1 = true := by
      intro k
      induction k with
      | zero => exact site21.2
      | succ k ih =>
        rw [show 21 + 2 * (k + 1) = (21 + 2 * k) + 2 by ring]
        exact (two _ (by omega) (by omega) ih).2 (h _ (by omega) (by omega))
    intro t ht
    rcases Nat.mod_two_eq_zero_or_one t with he | ho
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [c21_odd s (by omega)]
      have := hodd ((s - 21) / 2)
      rwa [show 21 + 2 * ((s - 21) / 2) = s by omega] at this
    · have := hodd ((t - 21) / 2)
      rwa [show 21 + 2 * ((t - 21) / 2) = t by omega] at this

/-- Consequently the R1 hypotheses follow from the shell condition. -/
theorem H1_and_H2_of_shell
    (h : ∀ t : ℕ, 21 ≤ t → t % 2 = 1 → OMA.S_oeis_a284024.cell 782 (t + 1) 1 1 = true →
      OMA.S_oeis_a284024.cell 782 t 3 2 = false ∧ OMA.S_oeis_a284024.cell 782 t 4 1 = true) :
    ClockH1 ∧ ClockH2 :=
  H1_and_H2_iff_c21.2 (c21_iff_shell.2 h)

end OMA.R_oeis_a284024_R3.M




/-!
# Rule 782: the axis wake reduces the clock to a static condition on row 3

`cell 782 t 2 1 = true` for all `t ≥ 21` (equivalently the A284024 conjecture, see agent M's
`H1_and_H2_iff_c21`) follows from a *static* condition on row 3, far behind the front:
at every time `t`, for `x + 67 ≤ t`, the row-3 cells at the positions `row3Off` are OFF and those at
`row3On` are ON (about 10 of every 32 cells, in a fixed x-periodic pattern).

Ingredients (all checked here):
* the moving-frame trapezoid `{k + 2|y| ≤ 69}` (`k = t - x - |y|`) is an autonomous finite system
  from `t = 0`; it is certified frame by frame up to `t = 166`, and `frame 166 = frame 102` (period 64);
* rows 0..2 at depth `k ≥ 64` equal an explicit static orbit `O` (period 4 in `t`, period 32 in `x`
  for `x ≥ 64`): at depths 64, 65 this is read from the trapezoid; deeper it is an induction whose only
  outside input is the row-3 condition (and, through the diagonal symmetry, row 3 itself near the core).
-/

namespace OMA.R_oeis_a284024_R3.O
open OMA.S_oeis_a284024 (cell)

private def rule782 (c e w n s : Bool) : Bool :=
  match e.toNat + w.toNat + n.toNat + s.toNat with
  | 0 => c
  | 1 => true
  | 4 => true
  | _ => false

lemma rule782_eq (c e w n s : Bool) :
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule782 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule782 (cell 782 t i j) (cell 782 t (i + 1) j)
      (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := by
  exact rule782_eq _ _ _ _ _

lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 782 t (-i) j = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [OMA.S_oeis_a284024.cell]
  | succ t ih =>
    simp only [OMA.S_oeis_a284024.cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j, ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 782 t i (-j) = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [OMA.S_oeis_a284024.cell]
  | succ t ih =>
    simp only [OMA.S_oeis_a284024.cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j, ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

lemma cell_swap (t : ℕ) (i j : ℤ) : cell 782 t j i = cell 782 t i j := by
  induction t generalizing i j with
  | zero => simp [OMA.S_oeis_a284024.cell, and_comm]
  | succ t ih =>
    simp only [OMA.S_oeis_a284024.cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 782 t i j = false := by
  induction t generalizing i j with
  | zero =>
    simp only [OMA.S_oeis_a284024.cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rfl

lemma cell_off (t : ℕ) (i j : ℤ) (hj : 0 ≤ j) (h : (t : ℤ) < i + j) : cell 782 t i j = false := by
  apply cell_outside
  have h1 := Int.le_natAbs (a := i)
  have h2 : ((j.natAbs : ℕ) : ℤ) = j := Int.natAbs_of_nonneg hj
  omega

/-! ## The moving-frame trapezoid `k + 2y ≤ 69` -/

private def CC : ℕ := 69
private def NR : ℕ := 35

/-- bitwise form of the rule: `c` own value, `e w n s` neighbours -/
private def comb (c e w n s : ℕ) : ℕ :=
  ((e ||| w ||| n ||| s) ^^^ ((e &&& w) ||| (e &&& n) ||| (e &&& s) ||| (w &&& n) ||| (w &&& s) |||
    (n &&& s))) ||| (e &&& w &&& n &&& s) ||| (c ^^^ (c &&& (e ||| w ||| n ||| s)))

lemma comb_bit (c e w n s k : ℕ) : (comb c e w n s).testBit k =
    rule782 (c.testBit k) (e.testBit k) (w.testBit k) (n.testBit k) (s.testBit k) := by
  simp only [comb, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases c.testBit k <;> cases e.testBit k <;> cases w.testBit k <;> cases n.testBit k <;>
    cases s.testBit k <;> rfl

private def rowStep (y cur next s : ℕ) : ℕ := comb (cur <<< 1) (cur <<< 2) cur (next <<< 2) s % 2 ^ (CC + 1 - 2 * y)

private def stepF (F : List ℕ) : List ℕ :=
  (List.range NR).map fun y =>
    rowStep y (F.getD y 0) (F.getD (y + 1) 0) (if y = 0 then F.getD 1 0 <<< 2 else F.getD (y - 1) 0)

private def Fr : ℕ → List ℕ
  | 0 => [1]
  | t + 1 => stepF (Fr t)

private def row (t y : ℕ) : ℕ := (Fr t).getD y 0

lemma row_succ (t y : ℕ) (hy : y < NR) : row (t + 1) y =
    rowStep y (row t y) (row t (y + 1)) (if y = 0 then row t 1 <<< 2 else row t (y - 1)) := by
  simp [row, Fr, stepF, List.getD_eq_getElem?_getD, hy]

lemma row_zero (y : ℕ) : row 0 y = if y = 0 then 1 else 0 := by
  rcases y with _ | y <;> rfl

lemma testBit_one (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  rcases k with _ | k
  · rfl
  · simp [Nat.testBit_succ]

theorem trap (t : ℕ) : ∀ k y : ℕ, k + 2 * y ≤ CC →
    cell 782 t ((t : ℤ) - k - y) y = (row t y).testBit k := by
  induction t with
  | zero =>
    intro k y _
    rw [row_zero]
    simp only [OMA.S_oeis_a284024.cell]
    split_ifs with hy
    · subst hy; rw [testBit_one]; simp
    · simp [hy]
  | succ t ih =>
    intro k y hky
    have hy : y < NR := by unfold CC at hky; unfold NR; omega
    have hm : k < CC + 1 - 2 * y := by omega
    rw [cell_succ, row_succ t y hy, rowStep, Nat.testBit_mod_two_pow, comb_bit,
      decide_eq_true hm, Bool.true_and]
    simp only [Nat.testBit_shiftLeft]
    congr 1
    · rcases k with _ | k
      · simp; apply cell_off <;> push_cast <;> omega
      · have := ih k y (by omega)
        simp only [ge_iff_le, le_add_iff_nonneg_left, zero_le, decide_true, Bool.true_and,
          Nat.add_sub_cancel]
        rw [← this]; congr 1; push_cast; ring
    · rcases k with _ | _ | k
      · simp; apply cell_off <;> push_cast <;> omega
      · simp; apply cell_off <;> push_cast <;> omega
      · have := ih k y (by omega)
        simp only [show k + 1 + 1 ≥ 2 by omega, decide_true, Bool.true_and,
          show k + 1 + 1 - 2 = k by omega]
        rw [← this]; congr 1; push_cast; ring
    · have := ih k y (by omega)
      rw [← this]; congr 1; push_cast; ring
    · rcases k with _ | _ | k
      · simp; apply cell_off <;> push_cast <;> omega
      · simp; apply cell_off <;> push_cast <;> omega
      · have := ih k (y + 1) (by omega)
        simp only [show k + 1 + 1 ≥ 2 by omega, decide_true, Bool.true_and,
          show k + 1 + 1 - 2 = k by omega]
        rw [← this]; push_cast; congr 1; ring
    · rcases Nat.eq_zero_or_pos y with rfl | hy0
      · simp only [if_true]
        rw [show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, cell_neg_j]
        simp only [Nat.testBit_shiftLeft]
        rcases k with _ | _ | k
        · simp; apply cell_off <;> push_cast <;> omega
        · simp; apply cell_off <;> push_cast <;> omega
        · have := ih k 1 (by omega)
          simp only [show k + 1 + 1 ≥ 2 by omega, decide_true, Bool.true_and,
            show k + 1 + 1 - 2 = k by omega]
          rw [← this]; push_cast; congr 1; ring
      · rw [if_neg (by omega)]
        have := ih k (y - 1) (by omega)
        rw [← this]; push_cast [show 1 ≤ y by omega]; congr 1 <;> ring

set_option maxRecDepth 100000 in
private def frames : List (List ℕ) := [
  [1],
  [7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [31, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [107, 17, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [403, 34, 10, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1911, 341, 20, 4, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [8191, 762, 313, 8, 31, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [27627, 4321, 1831, 325, 107, 17, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [104403, 9362, 2634, 990, 146, 34, 10, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [490231, 84005, 4228, 1772, 292, 84, 20, 4, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2078143, 168010, 73993, 2504, 520, 168, 56, 8, 31, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7023211, 1138897, 479831, 71377, 1360, 336, 112, 68, 107, 17, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [26367123, 2326754, 713962, 145634, 69345, 992, 160, 136, 403, 34, 10, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [124890231, 22430933, 1350804, 271492, 460935, 66177, 320, 1364, 1911, 341, 20, 4, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [535186687, 50104826, 20523321, 542984, 2037023, 132354, 70289, 3048, 8191, 762, 313, 8, 31, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1804458219, 283726561, 119689767, 21271109, 7023211, 1133137, 487543, 82565, 27627, 4321, 1831, 325, 107, 17, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6813642963, 617866642, 173335882, 64562398, 9589906, 2331874, 766394, 234830, 38610, 9362, 2634, 990, 146, 34, 10, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [32148267511, 5513644581, 283675524, 115476716, 19179812, 5450132, 1188388, 408460, 96500, 18724, 4228, 1772, 292, 84, 20, 4, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [136035911359, 11094070602, 4845540873, 160699592, 35214088, 11753064, 2442568, 603720, 173224, 38728, 8200, 2504, 520, 168, 56, 8, 31, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [459706894443, 74802342609, 31422101591, 4683475409, 86155856, 23312592, 4885136, 1190032, 346448, 92880, 20560, 5840, 1360, 336, 112, 68, 107, 17, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1726863184019, 152830170338, 46804923626, 9585383138, 4534387937, 63402464, 9770272, 2446624, 710304, 234720, 57568, 14560, 3808, 992, 160, 136, 403, 34, 10, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [8178195636343, 1470956551381, 88308250772, 17778260100, 30208395399, 4337885825, 19806784, 4962880, 1112128, 403648, 38016, 8320, 2176, 640, 320, 1364, 1911, 341, 20, 4, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [35046947815679, 3288384286202, 1345568941369, 35471302920, 133429858591, 8674379010, 4401411265, 9577600, 2138240, 786816, 355648, 21760, 4352, 1280, 4752, 3048, 8191, 762, 313, 8, 31, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [118197508374763, 18598377835233, 7850484391463, 1393813832261, 460154298987, 73187543569, 30478985415, 4381231425, 4276480, 594432, 1739456, 323136, 8704, 19008, 28784, 17028, 27627, 4321, 1831, 325, 107, 17, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [446401737654483, 40495269582226, 11367431974218, 4231877596382, 632499963282, 147453089058, 44646307018, 8762462850, 4374824513, 1455104, 6554816, 908672, 345408, 38016, 45472, 38216, 104147, 9362, 2634, 990, 146, 34, 10, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2106664396259831, 361383200909861, 18594178616196, 7571457927404, 1269496172324, 363604355668, 92513839316, 18602878276, 30561095111, 4381763905, 29968832, 5156416, 1739456, 338240, 74304, 342932, 489719, 84261, 4228, 1772, 292, 84, 20, 4, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [8914840512890559, 727165607007562, 317567776560649, 10535152882888, 2246849370632, 727196914856, 250525930680, 37210016392, 134204858271, 8829571970, 4359100289, 10312832, 2166912, 743040, 1197200, 669224, 2073791, 169802, 73737, 2504, 520, 168, 56, 8, 31, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [30126618735282283, 4902403907627729, 2059274768562263, 306939033954769, 5574956688464, 1475886497104, 501057104240, 296394850628, 461343435627, 73158173201, 30113348103, 4314540289, 5383424, 5750080, 7637360, 4466756, 7031147, 1141457, 479319, 71377, 1360, 336, 112, 68, 107, 17, 7, 1, 0, 0, 0, 0, 0, 0, 0],
  [113170533092167827, 10015909413082338, 3067399240840426, 627914021095138, 297024010602721, 4102803255008, 796023149472, 609969570696, 1730136266387, 147394348322, 43046827018, 8691991298, 4305734145, 16478080, 12129184, 9000072, 26400403, 2331874, 712938, 145634, 69345, 992, 160, 136, 403, 34, 10, 2, 1, 0, 0, 0, 0, 0, 0],
  [535963541908234359, 96399498713414869, 5786270476581012, 1163464769439876, 1980533258622087, 284990748400001, 1540438537024, 5824161908308, 8197621459319, 1467314768725, 87150602516, 17602089732, 30153413895, 4323449601, 19014208, 89636180, 125106551, 22423765, 1348756, 270468, 460935, 66177, 320, 1364, 1911, 341, 20, 4, 7, 1, 0, 0, 0, 0, 0],
  [2296835813717049599, 215510510952328698, 88186511176590649, 2323631004008712, 8746142199261471, 565308572377602, 303247551457169, 12679115966696, 35086940590847, 3273931952890, 1342532309561, 34935742984, 133321271839, 8626987522, 4601431185, 195701480, 536388607, 49807610, 20540729, 546056, 2035999, 132354, 70289, 3048, 8191, 762, 313, 8, 31, 2, 1, 0, 0, 0, 0],
  [7746191361224737003, 1218869480644037345, 514499236173438503, 91341554834899525, 30176246237386347, 4878851205911889, 2096608236460663, 354387086546053, 118294694769899, 18642491811297, 7839025374247, 1392989852741, 459916072043, 74180187217, 32040852855, 5403594885, 1806780139, 283448545, 119966503, 21294661, 7021163, 1133137, 487543, 82565, 27627, 4321, 1831, 325, 107, 17, 7, 1, 0, 0, 0],
  [29255383183693709523, 2653911738033149330, 744972628659711306, 277254303798002910, 41141821002524818, 10040276900178658, 3277598164903098, 1009215725387086, 165189853214930, 40308640598674, 11280004237386, 4229088717022, 628109932690, 152734988514, 50105166522, 15320261710, 2523040978, 617228690, 172491338, 64609502, 9585810, 2331874, 766394, 234830, 38610, 9362, 2634, 990, 146, 34, 10, 2, 1, 0, 0],
  [138062350206734696951, 23683706228684188197, 1218585787584039812, 496243287416903916, 82565134178407716, 23457158320936340, 5146447056636196, 1735582084508300, 414698504365300, 80617281197348, 18161961963652, 7632201454060, 1255884239140, 356669563284, 78669694244, 26412665996, 6388259316, 1217679908, 278221956, 116829676, 19171620, 5450132, 1188388, 408460, 96500, 18724, 4228, 1772, 292, 84, 20, 4, 7, 1, 0],
  [584242972519649248959, 47655642854994924874, 20811858054839703049, 689637092079445192, 151905359745170184, 50569093292535400, 10297292159799880, 2556370494706760, 759028264552872, 165632608906056, 35224412299272, 10591478489800, 2236957942280, 764828598888, 157406513736, 38866688072, 11434341032, 2502468936, 557496584, 163139272, 34148872, 11753064, 2442568, 603720, 173224, 38728, 8200, 2504, 520, 168, 56, 8, 31, 2, 1],
  [793786455956173883499, 26135995416399162065, 61169338492467361879, 1667592521242134993, 370221153021157968, 100856694361378000, 20594584319599760, 5394215966124432, 1447687784927824, 401633961989840, 88041010643024, 25581003490768, 5848373577040, 1529589826768, 314830066832, 82028343696, 22868682064, 6078679760, 1379230288, 375557328, 89269584, 23312592, 4885136, 1190032, 346448, 92880, 20560, 5840, 1360, 336, 112, 68, 43, 1, 3],
  [333194314900098257043, 66107048802181141730, 53451617084675618026, 4276366995859494626, 1032050312926631137, 277166274667515360, 41470643615914272, 9662532025405984, 2895375569855648, 1014374156512480, 246450765463776, 64356146514656, 17194305293280, 3884013914336, 629660133664, 146876817952, 50032331680, 15378584800, 3844773088, 949307616, 246700768, 60257504, 9770272, 2446624, 710304, 234720, 57568, 14560, 3808, 992, 160, 136, 19, 2, 2],
  [887749559028308516983, 119531961122406448341, 10346058158527805588, 2589897716332099716, 640963418750531719, 208610978177830529, 82958879418135104, 23828663678182720, 6072226116422976, 1747273336314048, 158649996084352, 40751362806912, 12398105400960, 2546421601408, 1602648954688, 362473112896, 82884793920, 27535944896, 2337630336, 623547520, 154723456, 54458752, 25050944, 4962880, 1112128, 403648, 38016, 8320, 2176, 640, 320, 84, 55, 5, 0],
  [590295811320778326271, 251746059139085577722, 23790592860686427449, 4873832132983841032, 1191855120905281823, 399207557846174978, 146777460419928257, 47657327356365440, 16648051860216704, 2579752998315136, 387668736347456, 81502725613824, 21497675921664, 5367993743616, 3274017390272, 999824132992, 148589717632, 53998143872, 5681878336, 1511271680, 304122112, 37609984, 61352896, 9577600, 2138240, 786816, 93504, 21760, 4352, 1280, 656, 232, 63, 10, 1],
  [549755814123, 191050390254837779169, 70423443031396212263, 9747945740961169989, 2671939517376909931, 798414839740701201, 77382138726073543, 23257060674803009, 14155805304104704, 655906369259520, 1056812449406656, 163005451227712, 41896930718208, 13759644444160, 775598729408, 625258730304, 91021006080, 39276810752, 11363756736, 3832303168, 608244224, 74105856, 55924416, 7626048, 82176, 594432, 166592, 60992, 8704, 2624, 112, 132, 43, 1, 3],
  [1099511627987, 86664643579780437394, 48685223288283639114, 5371477150564783326, 2173343793278416274, 155677798722839842, 154764277452146890, 46514121349607042, 10297212098726465, 1311812738520064, 706250015255744, 48933972321664, 9027070731328, 10200890297600, 1276319535296, 151005831808, 182042012224, 9834144768, 1270498496, 3364396416, 142746688, 143953152, 48949440, 11054720, 1217088, 406528, 1216, 56704, 1344, 1152, 416, 72, 19, 2, 2],
  [7696581394935, 248269186058518620709, 24736391786336177028, 10741828401155614956, 3193770484291452708, 311356701252274772, 21298178752582868, 20970648661286212, 2580025687971271, 2623625477041473, 304192309971392, 102265991416384, 19149291276480, 3084472719936, 2552639075520, 302011667776, 89206117824, 19668290880, 2540997056, 2433821248, 290736320, 23927360, 30790848, 1121600, 2434496, 818496, 84416, 44608, 2752, 2368, 576, 148, 55, 5, 0],
  [15393162790591, 196778786416814118218, 55237391095707899401, 4194337832903251144, 622937860774980104, 622713402504545448, 42596357505165496, 41941297322573448, 5160051375947679, 743651326709634, 625976807052161, 191337844085888, 39398095229056, 5073795622016, 707231627392, 604023340672, 178412240768, 39336578944, 5082010496, 572675200, 599298176, 59647104, 49199232, 2244224, 675712, 569216, 164736, 23680, 4224, 1664, 144, 40, 63, 10, 1],
  [8796093024363, 98409663256228899537, 30923198373538117719, 2628571742666844625, 1245858112184108112, 92500885175885136, 85192715010332016, 11825000607197508, 10320102751895403, 1416933905042961, 108461517038087, 79210473663745, 20539517527296, 14545638083840, 1414463300864, 108535036160, 81946574592, 9953693184, 10164019712, 1074064640, 56698112, 101469440, 14230784, 4552960, 1429248, 89600, 86528, 44288, 9472, 3392, 368, 68, 43, 1, 3],
  [17592186048659, 196819304522225243362, 42246731168742274282, 6392050591166875362, 3644620068070590689, 185001770351849184, 170385430020665248, 23650001214374792, 2625806994287251, 2833867810097442, 216923034013706, 158420947323650, 41079035383297, 11481641815552, 2828926852608, 217070051840, 163893197312, 19907381504, 2862895104, 2420755200, 382881280, 202952192, 10624512, 9150976, 3115520, 256256, 172032, 19200, 3584, 3968, 928, 136, 19, 2, 2],
  [123145302319223, 98490721457283710165, 10706486042646067348, 17377772801182828676, 2677624555176088711, 370021201610197377, 52540483889618752, 47300002428748372, 5251613988574583, 1164135992825685, 433846067967252, 35366917932804, 11719531990279, 5371096270849, 1259806943232, 434139845632, 52908487680, 39814715136, 5725795584, 546473728, 1039437056, 136415232, 22292480, 1266688, 1709056, 186112, 17664, 55040, 2304, 3840, 576, 84, 55, 5, 0],
  [246290604622079, 196981530875497623034, 2966228011565016377, 11769173105319428360, 743633735542679839, 740042403220062722, 105080967779232657, 22542410819567848, 10503227977149183, 2328271985655546, 867692136201785, 70733835865608, 23439063718431, 10811986023682, 2519613870081, 868279970816, 105816717312, 10909974272, 11451842048, 2428416, 715725312, 201984, 44584960, 2272256, 2373632, 311040, 36352, 44544, 512, 2560, 144, 232, 63, 10, 1],
  [140737488355563, 98815086202897189601, 5932456023130365479, 5163659735262200389, 1486985721231791723, 327092658211456337, 210161935558465143, 45084821639135365, 2992057444816107, 152944343920097, 609484365805607, 141467671726149, 47157300568171, 4031786068753, 641181508871, 637048491009, 211633364992, 21820209920, 5723863296, 5130240, 357703680, 404224, 22062336, 5573632, 794624, 621312, 67840, 22528, 1024, 1088, 368, 132, 43, 1, 3],
  [281474976710867, 197629820562077685138, 11864912046260399434, 10039089090077394142, 2973688867974195346, 654185316423961314, 132093494965217466, 18112049240343886, 5984114889631954, 305888687884946, 93068823721034, 1460366741726, 23945856697746, 7784398476066, 1282363017738, 174584256770, 148388741121, 43640615680, 11446396416, 10277120, 715408384, 807680, 44124672, 12261632, 540672, 176896, 136704, 41216, 3328, 2176, 672, 72, 19, 2, 2],
  [1970324836975095, 100112017419779533349, 23729824092519746436, 1343203713117853932, 1336818716940522788, 155731702729414036, 264186989930435876, 36224098480691852, 11968229779264756, 611777375786276, 186137646378116, 2920734532076, 46775026354980, 15568796955220, 2564725970196, 349172774660, 21899580679, 18561738497, 5714020608, 19702528, 357075200, 1618688, 21140736, 7747328, 1086720, 337664, 26880, 17152, 6656, 1280, 320, 148, 55, 5, 0],
  [3940649673950911, 200225442214441571658, 47459648185040541193, 3839328948036052168, 2674767731838597896, 311463405459881576, 240143603709160008, 390602923451464, 5922061049051560, 1223554751576904, 372275292751880, 5841472209608, 23181297276424, 14662099346600, 731388656440, 698345537032, 43803377183, 37127605762, 11429089793, 38355456, 714428928, 3219968, 42285568, 15482368, 2194944, 675328, 53760, 34304, 9472, 2560, 656, 40, 63, 10, 1],
  [2251799813687403, 105301853349623474897, 21132320075247073367, 8831579469381650897, 733341447554933328, 621796512962211024, 192056831266604176, 781205846907280, 11844122098086480, 2447109503149776, 744550585520208, 11682923451856, 50829426601040, 11732091275600, 1462794068848, 297179430212, 87585765483, 5535795217, 5673137159, 75666433, 355120128, 6427648, 17441792, 14171136, 178176, 296960, 107520, 18432, 6912, 1344, 368, 68, 43, 1, 3],
  [4503599627374739, 210598077199712736482, 42264640150489953514, 13051472851545151202, 1462161703296455905, 90671521296600544, 95883286381500704, 1562411693830688, 5673845686674592, 390619378978016, 363201280925920, 23365830130400, 31290159352032, 1405226324704, 2925672027040, 594358840200, 175154750611, 11050893346, 11363036170, 151336962, 710227969, 12875776, 34883584, 11544576, 353280, 589824, 154624, 36864, 8704, 2944, 928, 136, 19, 2, 2],
  [31525197391601783, 126052752819716799701, 10742304006124927124, 3044515336159295620, 2942355397372328071, 185864234423389825, 191766572763001408, 3124823387645248, 11347691373350208, 781238757890240, 726402561770624, 46731660244096, 44712986316928, 2810121303424, 1453230498624, 89206113876, 75431599479, 22101529685, 5550185492, 302724100, 346693639, 25731073, 2723840, 6377472, 711680, 136192, 44032, 9216, 5120, 768, 576, 84, 55, 5, 0],
  [63050394783187199, 252128023637570432506, 21484608012249769273, 6089030947465191688, 1291109543587684639, 371728468930678018, 95302769374290113, 6249646775224960, 4680984237480832, 1562477515515008, 326905216978240, 93463320471808, 19056943243520, 5895124969984, 2906125386640, 178412554472, 150863145727, 44202014970, 11083659321, 609642504, 693457951, 51724290, 5386241, 13082624, 1375232, 276480, 83968, 18432, 10240, 512, 144, 232, 63, 10, 1],
  [36028797018964203, 209090127697278618337, 42969216024499478055, 12178062994107449925, 2510091124057723499, 725372170523892241, 190605538748564679, 12499293551564097, 9361968475219712, 3124955031095296, 653810433973952, 186926708118080, 39214471857664, 11791596311872, 1414472500848, 356825845892, 26848302315, 19685913057, 5055340583, 1219002437, 318680171, 103453713, 10563591, 9060353, 2665472, 599040, 184320, 36864, 4096, 1088, 368, 132, 43, 1, 3],
  [72057594037928147, 122942278222657000850, 12151455754164940106, 5909380813985977566, 336157160673441170, 297822836172170530, 92980701345417418, 24998587104456322, 709538440170049, 1746310434886656, 181720692616384, 92378506896768, 8061273278784, 4891478436480, 2830283180192, 713647498568, 53695817939, 39374709394, 9842249802, 2483114206, 632114578, 206645282, 21390346, 1359874, 1395713, 415744, 46080, 8192, 8448, 2176, 672, 72, 19, 2, 2],
  [504403158265496055, 245956614039351945765, 24302911508330138500, 11818757231066556652, 960826173482975012, 667984741358717524, 185961402690835668, 49997174207667524, 1419076879029703, 3492620870495553, 363441385425344, 184757014584896, 11720206127808, 9777572435264, 1261445911872, 327783373460, 107391636727, 10029925669, 2505633924, 672310764, 173706020, 144856404, 42785812, 2659332, 3841031, 582657, 76800, 20480, 1792, 256, 320, 148, 55, 5, 0],
  [1008806316530992831, 197125610869539657034, 48605823016660538889, 5190774791839028424, 2211008621954886152, 183047978177954984, 83692429229959352, 27936754373148296, 2838153758064543, 2481642113683330, 726882765542273, 88039048277120, 23436112044160, 6361071139456, 2517539891856, 655567070248, 214783277503, 20060113738, 5014659081, 1411730120, 363155976, 21277352, 18741560, 5584904, 3504159, 378882, 137217, 40960, 2816, 512, 656, 40, 63, 10, 1],
  [576460752303425643, 98815086183578970833, 23424669738481825879, 10381567172624869841, 3267969839391949904, 76739681438227792, 167384858459919728, 55873508746012996, 5676307520323435, 459684599991825, 327865645408775, 176078114376961, 64481591035136, 12743680030016, 641328235888, 211606526020, 154689696363, 40102729425, 10012737623, 2823787985, 776647760, 42472784, 36616048, 12460356, 4169835, 692241, 77831, 21505, 5888, 1344, 368, 68, 43, 1, 3],
  [1152921504606851219, 196189020486382605538, 46849339476899951850, 2316372661117372130, 766828556105517281, 153479365833518816, 46539340835237792, 39689423454339976, 11352615057402515, 919369216772386, 655731244748810, 70681336924930, 58611618811393, 7894909759360, 1304132357024, 423275721864, 34517214355, 11421756642, 2827518186, 1151019746, 496318689, 89145056, 5074848, 2642824, 2834579, 77858, 139274, 47106, 15873, 3968, 928, 136, 19, 2, 2],
  [8070450532247937143, 98383057298019237077, 19911702658961422484, 4632674966443296900, 1538160712911836295, 311462332372273537, 93078681670475584, 7321252804690516, 4690831521437047, 1838738618357589, 185562511422740, 141362589894404, 46785751959815, 15703651737345, 2591089054272, 846614277460, 69052238199, 22826735829, 5655299220, 2300793988, 774512775, 195066241, 9080640, 5288532, 1216887, 405589, 86036, 8196, 14343, 3841, 576, 84, 55, 5, 0],
  [16140901064495857919, 202530722119072689658, 39823405318190490937, 9265420370278957320, 3094335821111929119, 622924665796985346, 186157363068316561, 14642505943875816, 9381663310260991, 3677476162715386, 371125274246713, 1250182303240, 23134036070943, 13816191183362, 698228056209, 593393961704, 138020541439, 45721624826, 11331833145, 1179822344, 424939807, 54632962, 5573521, 11612392, 2434815, 598266, 172089, 4104, 9247, 2562, 145, 232, 63, 10, 1],
  [9223372036854776043, 105301853040364112609, 5859834341559885351, 84378073105596997, 1558971169520572011, 74913427404162385, 84084348927956599, 29285011887751301, 748928379475179, 2851352698039777, 742250481367079, 2500364929093, 46542950331499, 10384884225105, 1465158812023, 87343666309, 1431615211, 22991160545, 5696658215, 2565165637, 849901163, 126047569, 15357559, 2252933, 675051, 148961, 81959, 24645, 3179, 1105, 375, 133, 43, 1, 3],
  [18446744073709551827, 187545275988595479954, 11719668683069107530, 168474413536117982, 3045884740912720018, 149826803336874722, 168168698929653946, 58570023758726478, 1497855685208274, 1199105768753810, 358601122739274, 5000796192990, 22992101813394, 3173287700706, 3273109701306, 174636739662, 3936975058, 46716324242, 12453425738, 551199966, 626063506, 168229602, 13936826, 4490574, 1345746, 301714, 164938, 37086, 3218, 2274, 698, 78, 18, 2, 2],
  [129127208515966861815, 98389390871547963941, 23439337366405598084, 335823201292523756, 1552140988512032036, 371711183259178388, 48107020633855268, 45082458915347084, 2995710313452788, 2398211538572580, 717202585267332, 10001792402924, 44884690951460, 4968897205652, 1873294726436, 349290257548, 3579228660, 19612898852, 6921675908, 1358253548, 446739748, 68003220, 11093284, 8985228, 2708724, 615716, 85124, 26092, 3364, 1428, 292, 140, 52, 4, 0],
  [258254417031933724351, 289012502111642637642, 46878674729792345609, 672772302488741064, 3392512353242888968, 743422301822271080, 96214042345646664, 18107319296468040, 5991420626909608, 292823700126536, 308503921510408, 20003315535560, 18301192941064, 9954974039656, 2375421409864, 698530179144, 3938001576, 39225818440, 9330280712, 2779418312, 625028616, 203050600, 22190664, 1188936, 1292712, 232264, 231432, 36552, 3592, 3688, 584, 72, 40, 8, 0],
  [147573952589676415083, 209090122749094243025, 19970373163676940375, 1350048207624751569, 1885108587539538512, 45692792679197904, 192428089003033744, 36214634302167440, 11982842327544400, 585651763635920, 617007842771024, 40005831003600, 41000499480912, 7828205054160, 1452307915920, 293523247504, 25055876432, 31475411664, 5507220048, 1314213072, 176572752, 137664720, 44377232, 2378128, 2323024, 136912, 135248, 3536, 2384, 2256, 144, 144, 16, 0, 0],
  [295147905179352830099, 49245364023997453538, 39940746339429283050, 2695591716173436642, 2617295670421902561, 91385844130172384, 96625798616357152, 371687468102176, 5951286149784736, 1171297957301472, 108115862524128, 80011933866720, 16030028731360, 15587690565856, 4008422431008, 587050689056, 64338832288, 67245790432, 15108019424, 2645285088, 352883424, 6889696, 21645600, 5804576, 189600, 339168, 24800, 2784, 5088, 224, 288, 32, 32, 0, 0],
  [885443715538058485879, 98490728048011689173, 6094516388030118036, 5373169020633675908, 1775826822912850055, 182771409070689921, 193251596158972480, 743378140636480, 11902568793197888, 2342600943507648, 216231645295744, 160023851213952, 14468961674880, 9133608969344, 3687517890368, 86379943232, 41700382272, 65503669440, 9814943872, 794207360, 706028672, 14046592, 43292480, 11609408, 380224, 678080, 50304, 5248, 13952, 1152, 832, 64, 0, 0, 0],
  [590295810358705651967, 196981456096023358970, 12189032723715237177, 10764352435549233416, 3551654744532001055, 365541718680096002, 98272816166232257, 1486756214098560, 5790736124124032, 181602326488192, 432468390083904, 38572708940032, 11346811046144, 675015117056, 3183147634368, 172759952256, 10373740672, 50745133440, 2450281792, 1521044736, 339364096, 28880384, 19480512, 6442880, 760704, 304256, 101696, 10496, 14592, 2304, 704, 128, 0, 0, 0],
  [235, 98815007011620211425, 24378065447698849319, 3154018460348629573, 2491623470905053803, 731083437360273937, 196545632332448967, 2973511421629761, 11581490568963840, 363187741804544, 864932485181120, 77140115231296, 22688253383168, 1350047012352, 1968248756416, 362766865216, 19673675008, 29817995776, 605596352, 2773651008, 674533888, 56952832, 39218880, 12881472, 1516032, 608256, 204480, 21056, 12800, 1536, 192, 64, 0, 0, 0],
  [211, 197630014027535390098, 48756131169206054218, 6235979325383152862, 371560853321086354, 309245369844933922, 104860892808153290, 5947024185716354, 5148594372495937, 726374141187072, 603960504556736, 154297410336128, 45377647617088, 2700094024960, 3867761254592, 746941194880, 39347333696, 41382401024, 1211192512, 1520786816, 272200768, 109707520, 11062464, 9001344, 3032128, 168192, 142528, 42368, 9280, 3328, 192, 128, 0, 0, 0],
  [503, 100112122875717970469, 23725285771917478788, 12183728274681964780, 743121775362686756, 618490722509736532, 209721802796176596, 11894047297494340, 10297121099257287, 1452748349762881, 81952382859712, 27137028291136, 20387624798400, 5125310143040, 3612421014720, 407255729472, 78762038720, 26930228544, 2422471104, 4115397184, 544385216, 219431488, 22321344, 1483328, 1870016, 336448, 18624, 19008, 2240, 2624, 192, 64, 0, 0, 0],
  [1727, 200224245734255023434, 47450570169445684745, 6208942852611642568, 1486243550729497096, 84059888873276584, 131213160721164472, 23788076340264584, 2579775238979487, 2905840565522306, 164179558413185, 54274056561792, 40754848501888, 10251962459264, 2843975387264, 1016375971456, 157725405056, 58155077504, 4844598144, 2861999232, 14962816, 171803776, 45691008, 3757184, 3739776, 672896, 53376, 38016, 4224, 1152, 128, 128, 0, 0, 0],
  [2155, 105300586306341284561, 21114164044052117591, 13570807209812126161, 2972487171248079952, 168119777746574672, 262426321442329968, 47576156976261444, 5159549403430763, 1307256600481297, 328634062889479, 108771500969217, 11152764003584, 2910396697856, 258843677952, 864789268736, 40572899072, 64771612160, 9689195008, 1429032192, 25797888, 70192384, 19014912, 2272512, 2499840, 298240, 124160, 11520, 9472, 3328, 256, 0, 0, 0, 0],
  [4243, 210601172612665791714, 42228328088040535274, 7541948837029725922, 1333288324051994849, 336239486777945824, 236622266732949408, 23094702733919112, 10319097728903827, 2613137736632610, 655893736230922, 217199605091074, 22304454315521, 5816498425344, 1548747943424, 906018554368, 81150052864, 43639679232, 2198503424, 2858322688, 34754048, 156896768, 54873600, 5590528, 806400, 593408, 183808, 19968, 3584, 3584, 512, 0, 0, 0, 0],
  [8311, 126054440045978762453, 10669679881242589332, 10472211659994859652, 2666576648103679111, 672479248437922177, 185014226033663808, 46189474187313748, 2624896460215671, 722675845912405, 185887565640980, 151824721577732, 44901034298631, 16031043356673, 3922129606656, 1050737378304, 161222169600, 18576660224, 4401202432, 1420629760, 86363392, 44386304, 59426816, 11241472, 559104, 149504, 51200, 34816, 2048, 2048, 0, 0, 0, 0, 0],
  [255, 252108880091957505530, 21339359762752824633, 7109365264636264712, 721468381586565407, 192037267125600770, 81798144635087761, 20321423055126760, 5246563105286911, 1445351692173050, 376173177781817, 22243184889352, 19485132200479, 10071854175490, 2350996037633, 795787922432, 44328429568, 37170102016, 8802405888, 2840489472, 189778432, 22779136, 51417088, 5722112, 1052672, 315392, 102400, 20480, 4096, 0, 0, 0, 0, 0, 0],
  [235, 209069855004561132257, 42678719525522759207, 14218730512092660293, 1442935663729661547, 384073159845152081, 163596289291146871, 40642502517063813, 10510649675830507, 2908295570042337, 752346355480615, 44210418190405, 38917382676587, 6949568883473, 1390572291335, 513539054593, 88656859136, 5553613568, 408226048, 1388894208, 329158656, 49425152, 35923200, 11182080, 2367488, 630784, 139264, 40960, 8192, 0, 0, 0, 0, 0, 0],
  [211, 122991804829773632914, 11570462756156648778, 9990716950475441374, 2885868012016150674, 768146319691352802, 38960828091377850, 9157042269848910, 3077063428188370, 1330583697689234, 361200618075210, 89242249138398, 24783329576338, 9553704801058, 2759669746186, 1005603268866, 173018750977, 11040363264, 816453120, 2776936704, 640492544, 77873920, 5003776, 5588224, 1589248, 212992, 81920, 16384, 0, 0, 0, 0, 0, 0, 0],
  [503, 245983609659547544101, 23140925512580680580, 1534694292988106988, 1160050005333333284, 383375532616848788, 77920556608214308, 18385552724204172, 6083826836657396, 2590798651217188, 726799282646148, 254350799282668, 49841535748900, 5985210577492, 1191086216468, 915989878532, 75453515015, 22348113665, 1700014336, 1258906368, 155863296, 155747072, 8955136, 15371008, 2131200, 163840, 229376, 32768, 0, 0, 0, 0, 0, 0, 0],
  [1727, 196819314139741214026, 46281868613254813193, 3069388586778371272, 2320095681339636488, 766751065498992232, 155560737751345736, 36841474122327112, 11885903831546280, 625221116934984, 138582659516424, 228326133482184, 17494581794312, 16365245310120, 2455186946872, 749648002568, 146608918047, 44963618306, 3467137537, 2454897152, 332698112, 110187008, 5331456, 13963776, 72192, 328960, 196608, 0, 0, 0, 0, 0, 0, 0, 0],
  [2155, 98490723100129602257, 18776760931675617367, 6138776898745944529, 28522937796862544, 381706526046317776, 24016999257818256, 1554985730988432, 5688139917898320, 1443956280354512, 202398524166224, 156485610411472, 13020422646864, 9365869365584, 168729977712, 331069095236, 22640150635, 19865577489, 6665839623, 816157697, 652817408, 203596800, 10675200, 11150336, 156672, 658176, 132352, 0, 0, 0, 0, 0, 0, 0, 0],
  [4243, 196981446200259204322, 37553521863615476970, 12277624162272466658, 57115964376503521, 758891860363103712, 49159897348741408, 2824098451354144, 11662152874730656, 3186979723513056, 387204879016160, 9488915577568, 20594877090016, 1410135692000, 1436971324320, 885493312392, 46354044051, 39999590434, 14405422090, 1682647042, 231897089, 138692608, 21350400, 5588992, 382976, 283392, 6656, 1280, 0, 0, 0, 0, 0, 0, 0],
  [8311, 98814987221182364885, 1319785956057086100, 6108153505502001284, 114161559992055943, 382894211831271041, 98337387890160192, 4808170019071296, 5239538441276736, 1043527008393408, 721633199817856, 18977512371328, 58781604679808, 3026430604672, 3904734798656, 658573297236, 71216409975, 12621882453, 15657503764, 2291536900, 447000583, 8949761, 42897408, 11505664, 783360, 583424, 9472, 2816, 1280, 0, 0, 0, 0, 0, 0],
  [255, 197629974442364710394, 2640416331943945529, 12216307009729192200, 155985149138903327, 837846017616596226, 210255949110862017, 9638331361151616, 10483474665085824, 2016685272343680, 317366493072704, 37956081690880, 48019145040128, 555303070208, 3411424134032, 217584437480, 138121136895, 24170023162, 14135150649, 1428957192, 893985823, 18161666, 17375233, 6168576, 1292288, 36608, 24064, 4608, 6656, 1280, 0, 0, 0, 0, 0],
  [235, 100112043704302914273, 5285336264857378343, 5986147022612906565, 384309367292449387, 450712915180771857, 60135966229431495, 23709888305009985, 3212035850315520, 4033370813188096, 634732986162880, 75912079561280, 25669545903616, 5783530558784, 3524380493424, 435252514948, 18544317675, 44045144545, 15385399335, 3931721797, 781409387, 36324369, 37896199, 11091969, 2319360, 19200, 108800, 9216, 9216, 2816, 256, 0, 0, 0, 0],
  [211, 200224087408605828498, 10584183327527316810, 11682937769233257694, 840953405284611474, 613195440250856738, 65876875761223882, 47402180868533890, 706610883086913, 3563141999072256, 143566065429696, 151824159384960, 52438687320384, 15965107628672, 2376173160608, 870505030984, 105824577747, 6485844626, 9295896650, 3300040926, 489143698, 89425954, 29656074, 5410818, 497665, 299776, 218624, 19712, 6144, 768, 512, 0, 0, 0, 0],
  [503, 105300269642153814565, 21168366653981150084, 6072070562690967788, 1681906810838695716, 1411781856676436, 132035230794126548, 23028242674605380, 5987190136411591, 3748584278338881, 287132131051968, 22173342850624, 12518397907648, 9938623747392, 1453539857728, 641162828436, 228762965239, 30151558437, 1411924100, 2304857580, 776694564, 262735188, 59333652, 10564612, 730119, 534273, 178432, 35584, 12544, 1792, 256, 0, 0, 0, 0],
  [1727, 210600539284306580810, 42336733307962562057, 12144141128334972104, 3075600838789589512, 3949446709019816, 193138745982331064, 64070879559466632, 16759454876909471, 4119468836212610, 574264256795521, 114715429891200, 20638749302912, 2289356421760, 2907062938256, 251532715048, 268748634559, 43122199370, 2823852041, 1120053960, 143819272, 257034920, 34777400, 4339720, 1460255, 89858, 94721, 20992, 8704, 2560, 512, 0, 0, 0, 0],
  [2155, 126053173389264530129, 10886490321085872215, 5841467810976983505, 1535012054151578704, 2269392810106192, 96921215906108784, 36943866664397124, 10719436644450155, 3735338045050385, 304103587848711, 159062112455937, 58886864504064, 4578779952448, 1411796977008, 159472244804, 194973626987, 17524938449, 5648773207, 3314898385, 355796048, 178525520, 2447216, 8745284, 2655339, 191249, 255239, 41985, 5120, 1024, 0, 0, 0, 0, 0],
  [4243, 252106346778512282850, 21772980642108044522, 11700950007595386594, 3083464538424314081, 5664684457586400, 194968332792803232, 19844537800590216, 2298574889331347, 4092976386361634, 608207179960330, 36580525525762, 64997170875905, 9157559889792, 3115702061984, 318961284232, 45280388243, 35049958626, 11293417706, 2335881954, 712640737, 88616672, 5156768, 1745800, 1329299, 316194, 166410, 2306, 10241, 2048, 0, 0, 0, 0, 0],
  [8311, 209064788377671744725, 43618018878253742228, 4955437412230793348, 1555243075600798855, 12455268826139009, 106209893356232512, 56577575278608980, 5723049601619319, 3682353128838997, 90514432177428, 73161046787844, 59556878108935, 791384776449, 733778891328, 637838601556, 91617397111, 1396938965, 5406885012, 372585604, 346292359, 176179585, 10313536, 2441812, 3970423, 636757, 87316, 5892, 4359, 1, 0, 0, 0, 0, 0],
  [255, 122981671575990644218, 13521119055974851897, 9838817230352367880, 3110767626178308383, 20406938003603970, 194405383903816593, 37719861092679912, 11446099202190079, 2861106630049530, 181028931206713, 146596967484936, 48745012040223, 5980816075266, 1398838304913, 176183659240, 183218820095, 2726781178, 10813525305, 741042440, 692588831, 89166338, 23767953, 4882664, 2697983, 147194, 179769, 11784, 8735, 258, 1, 0, 0, 0, 0],
  [235, 245963343151980235489, 27042238111966813735, 1517994863240053317, 1609849233997387371, 40813893187339601, 82565993163216503, 3382128147431557, 6003695506773227, 1218613364272609, 362057879173159, 11718975359045, 9803972047979, 16084800754769, 2797677658487, 352370463877, 91622717163, 5721785569, 4514356007, 1498845765, 311506539, 196175185, 60118647, 9764997, 1529067, 339425, 96295, 18501, 107, 1809, 263, 1, 0, 0, 0],
  [211, 196778781124611839378, 55237397728489811274, 4188911231086626014, 2930342123421214866, 81627786442836706, 237189597544229050, 20275037980329294, 12007392087288018, 2437227869440658, 724115690976330, 92707266379998, 19607944408210, 14577419921634, 1472186712762, 704740666446, 183261952210, 11782998418, 8827318858, 2997429470, 623016082, 52660962, 37398714, 4064590, 4106450, 920210, 242762, 37086, 5522, 2850, 522, 2, 1, 0, 0],
  [503, 98409657069871131173, 30923211639374564228, 2617718812893518060, 1537228673081759012, 163255572613043604, 276220811484157220, 40550080322738828, 6000398566774004, 370857186317604, 322332485987460, 185414732776940, 38116359363876, 12662148322708, 2944368973092, 310037863564, 91328328180, 23297562148, 1212687492, 1632783852, 189052196, 38229396, 19223844, 3938956, 3757300, 546084, 208004, 8684, 11044, 596, 276, 4, 7, 1, 0],
  [1727, 196819314139741214026, 42246757697413879305, 5235438450417607880, 3078961220735908616, 38280837522275944, 210168068472220232, 9042635125695560, 12000792838584744, 741710059584328, 644663898228744, 93751460777672, 5863974284808, 7732110360168, 391180073544, 620004419656, 183919911592, 49866702152, 2425702664, 2191888072, 394866184, 76463720, 51046984, 2630728, 2275752, 310088, 215048, 17096, 5640, 1192, 824, 8, 31, 2, 1],
  [2155, 98490723100129602257, 15318225117347395671, 10452861680711911889, 1546235049409847888, 76561332520905936, 132105417212118160, 18085202609854864, 5987118448194128, 1483420187584208, 163427889365072, 187501853052368, 16125995059536, 11066174187728, 782376903824, 140162716048, 94031205712, 30828374736, 5992251984, 1162759376, 722618704, 152856784, 51758224, 5249424, 1389136, 616144, 184400, 38352, 11344, 2384, 880, 68, 43, 1, 3],
  [4243, 196981446200259204322, 16801392191488029930, 2458975989242320610, 3074455700259886305, 153122666115550688, 264210766761728288, 36170473955979808, 11974236900566176, 2966840173907168, 326855862554848, 75940841741024, 32251985990624, 4540095156448, 1564837697824, 280598061600, 183763250080, 61456471264, 16346518752, 2661079264, 304386784, 37261536, 36346144, 10564128, 2778272, 232672, 57568, 15072, 2272, 736, 928, 136, 19, 2, 2],
  [8311, 98814987221182364885, 33602784386985818260, 4990008459807225988, 1537229776028481671, 306245602797260417, 240191156298003008, 283352783496512, 5934144799722816, 1430080380639424, 653694465488000, 151881666962560, 46912070887040, 9080190313600, 3129860007744, 561175156032, 88097773120, 36677790912, 10883704960, 691643520, 608773248, 74786176, 5580608, 4613440, 1363264, 415936, 33920, 13440, 4224, 1408, 832, 84, 55, 5, 0],
  [255, 197629974442364710394, 67205568721626637625, 9980016915386851592, 3146517145289564447, 612495603691375874, 192151936444293313, 566430621911680, 11868561524562816, 2860160828122240, 181505934785856, 92656010873088, 23456471337216, 568177805568, 1861690216128, 22905858944, 193392195712, 21832747392, 4650718528, 1449348352, 209864960, 149573120, 12210112, 8966016, 2661248, 631936, 68928, 10496, 8448, 2560, 912, 232, 63, 10, 1],
  [235, 100112043704302914273, 60624161148683443751, 1225059449834226245, 1681330680234136171, 72091693008542225, 96073496736859335, 1132860237256001, 5722725680490240, 1216657873061888, 363016164519616, 185329267675712, 46917237641728, 1136372389376, 3723380431040, 46147244864, 60366812416, 60913517056, 9565678272, 3100806720, 155488768, 93620224, 20221632, 1154624, 1384960, 215040, 138944, 21056, 1536, 1344, 624, 132, 43, 1, 3],
  [211, 200224087412900795794, 47461346276337036618, 2450118898392274142, 3074430914254927250, 144161395515761954, 192146997768685770, 2265721816968834, 11445445925161537, 2433572101739520, 726053539880128, 89166378775936, 23444323378240, 2268449811712, 3047355392192, 365829956224, 51678587456, 35860599808, 894522560, 1688558976, 42824768, 170459392, 36261056, 2320768, 2774080, 168192, 11456, 42368, 2368, 2688, 160, 72, 19, 2, 2],
  [503, 105300269646448781861, 21135715986179443588, 6053159301458766060, 1537246247547158308, 288305181665348180, 96068034612040916, 4531442559999300, 4875463622432199, 364644155125057, 326464871020992, 178281222404672, 46888646756544, 4554079492672, 597152646336, 731659978048, 35711702464, 24208125248, 5278792128, 3377199680, 85895360, 72499776, 5494976, 4690496, 1370304, 336448, 18624, 24128, 4800, 1344, 320, 148, 55, 5, 0],
  [1727, 210600539275716646218, 42271430597969614345, 12106318603723085000, 4227695474681997832, 576610311791346856, 192140398551115960, 9063141743181448, 9751820867485599, 728189067235202, 651812965331841, 75087468078208, 23408549335168, 13574924969088, 1177125423232, 363809377920, 92898242432, 47610597248, 10557240192, 3264652416, 170676352, 144737408, 10678400, 9053312, 2674816, 672896, 36992, 60544, 8320, 2688, 656, 40, 63, 10, 1],
  [2155, 126053173389264530129, 10755884901099976791, 1154207115291224529, 3843423525748982864, 299118975868240, 96032828764476784, 18121614857677124, 1488967273054059, 1451979818487313, 181093346337287, 150174985702657, 46817098687744, 9832541801728, 2354250847488, 796338227456, 202976349952, 9322913280, 2860868096, 2502774016, 340370688, 21302528, 21341440, 1379584, 1090816, 363776, 75008, 52480, 1280, 1344, 368, 68, 43, 1, 3],
  [4243, 252106346778512282850, 21511769802136253674, 2308414226304321250, 3074035133146958049, 950012957421280, 192048065342910368, 36242113023050632, 2978758101871251, 2903958562179362, 383970766786570, 23341961218818, 23265453248001, 1798019649024, 35577277952, 424445346304, 45179701760, 22936594688, 5721718784, 710839040, 684871168, 42601984, 42880512, 2756096, 2182656, 724480, 151040, 52736, 3584, 3968, 928, 136, 19, 2, 2],
  [8311, 209064788377671744725, 43023539604272232596, 4616828456971438212, 1536384247866217607, 2181775773583745, 95865823253585728, 444292913693268, 5958615715632503, 1304317497005909, 838035399865620, 68605435250436, 50929020898567, 2496527665153, 71154554880, 848873915392, 90355209216, 45889967872, 11447633152, 1420629760, 296078592, 88426496, 18728960, 5326848, 182272, 411648, 51200, 34816, 2048, 3840, 576, 84, 55, 5, 0],
  [255, 122981671575990644218, 12260102913973904697, 9233656913871585544, 3072769599539030303, 2956451520217602, 191731715226643345, 959023289991400, 11912902104492799, 2327160017649402, 463034596376121, 66567247384072, 9499333237279, 6092566975746, 1241820733441, 598219426816, 180693641216, 23010131712, 5715398144, 2840489472, 575654400, 177181952, 36671488, 10719232, 299008, 823296, 102400, 20480, 5120, 2560, 144, 232, 63, 10, 1],
  [235, 245963343151980235489, 24520205827964919335, 20569736853750341, 1538355680834573931, 4785628727543121, 95233054322546295, 2128809219326085, 5811336978715883, 1558095291133409, 856799960119335, 115541235042373, 1405138313323, 12185134017297, 2483641468167, 96927226881, 86777810944, 45751823104, 11414079744, 1388894208, 76451840, 89008896, 6169856, 5382144, 860160, 598016, 139264, 40960, 11264, 1088, 368, 132, 43, 1, 3],
  [211, 196778781124611839378, 49040411655879175498, 41139473707173086, 3094722444735457426, 10697157362977506, 190464734305888442, 3131718549636430, 11622467799263442, 4242090488040082, 583301966885962, 231079249121502, 2810276890002, 6779155927842, 569236425226, 193854449922, 173824057345, 22717305600, 5715400192, 2776936704, 156050432, 176702208, 15227392, 10503424, 737280, 147456, 81920, 20480, 3328, 2176, 672, 72, 19, 2, 2],
  [503, 98409657069871131173, 24293847017187527556, 82283413161122028, 1559744472262464804, 21398712566945172, 97201592512894244, 5138636632758924, 5230605813503220, 2872273627927844, 40704026913924, 180683520221676, 5620552469284, 13561532887636, 1139546608916, 387708901124, 71695418631, 45165127425, 11430799616, 1309238016, 316295424, 72647424, 30450944, 4492032, 1475840, 294912, 163840, 41984, 2816, 1280, 320, 148, 55, 5, 0],
  [1727, 196819314139741214026, 48587711622468507145, 164566827124401352, 3047427021159971592, 42797425399185000, 212418683046898248, 10277273195258952, 10460936761948584, 1258539814533960, 81408054872072, 79892063732424, 11241109411336, 9544837244072, 2283388255032, 775417806344, 142313950751, 21609733634, 5681730049, 2618475008, 614765056, 149770752, 44390912, 9245184, 2693632, 591104, 69632, 22528, 4864, 2560, 656, 40, 63, 10, 1],
  [2155, 98490723100129602257, 23388446950103005271, 329133379438004689, 1555243211475460688, 85594850546707664, 118592591432598672, 20554546658957712, 2908574522880592, 2446710884886224, 162816105566288, 159784145294800, 22434990959696, 1411589933392, 151550108528, 451328179524, 14050216043, 44293203985, 11363460103, 1013289985, 155792384, 97428480, 21947392, 1975296, 1205248, 150272, 144640, 41984, 9984, 1344, 368, 68, 43, 1, 3],
  [4243, 196981446200259204322, 46776893900470252778, 658337123656586978, 3398786887885411553, 171172108991253984, 165127587753531680, 59119093793485344, 5821547107984544, 319453398273248, 325632227860704, 38076217899744, 44577974470880, 2818884965088, 285920088992, 902673181576, 32395400339, 19866931234, 4473310218, 1753950210, 43153409, 193742848, 42584064, 2705408, 2414592, 365312, 10752, 18688, 3584, 3968, 928, 136, 19, 2, 2],
  [8311, 98814987221182364885, 19766530029766637716, 1316323501979793540, 1897587012430772359, 342361815184936577, 42042392548028992, 64199390105019712, 11643094161444160, 920381706082496, 651264455640192, 76152117015680, 19061747126400, 5981368104320, 640559653696, 705817937492, 47594089847, 39733863509, 8946617364, 3512079364, 90484743, 118001665, 17993728, 5738496, 586752, 730880, 21760, 55040, 2304, 3840, 576, 84, 55, 5, 0],
  [255, 197629974442364710394, 39533904479363048761, 2632647002684776712, 2641972143447417119, 972954006437711106, 84155159544488129, 56363177495120512, 5276187595938688, 2122238388610176, 176629004717376, 152305290979584, 39497929924864, 11962736208384, 1349839831952, 312073717992, 77991594751, 27928119546, 713377849, 2745968648, 176759839, 236265474, 35987457, 11149312, 1095680, 397056, 44544, 44544, 512, 2560, 144, 232, 63, 10, 1],
  [235, 100112043704302914273, 5285336264857378343, 5265571082233627205, 672539743444161131, 1081216863012641297, 168222357286323399, 40598386907649345, 10530385244792576, 3118577138878464, 353258009452224, 23135521428032, 7527604045312, 4958896837952, 2424868865648, 624231075972, 155983271147, 55856304609, 1426755623, 1197035589, 357784683, 208290833, 4866055, 5586945, 2188288, 789248, 84224, 22528, 1024, 1088, 368, 132, 43, 1, 3],
  [211, 200224087408605828498, 10584183327527316810, 10530016264626410718, 1345356563550107026, 721281831307748642, 47862477251741898, 9121584035884674, 2958410696772161, 607654743610368, 706516018851008, 46271043118464, 9557733837120, 9917793675904, 177149905056, 423828432200, 37105101011, 42993066642, 2853445706, 2410848478, 732413330, 143951906, 9733130, 11177986, 169985, 545536, 169472, 41216, 3328, 2176, 672, 72, 19, 2, 2],
  [503, 105300269642153814565, 21168366653981150084, 2613306048870426860, 2690713127369686820, 289642158008388180, 96006433775162580, 18524643047234884, 5987190136411591, 1215309487942977, 287132131051968, 92542087028288, 23513514185408, 7739600491840, 354028229952, 847321258644, 74144142583, 17266656549, 5706891396, 459363820, 306932516, 19465556, 23682068, 5583876, 336903, 108289, 76032, 17152, 6656, 1280, 320, 148, 55, 5, 0],
  [1727, 210600539284306580810, 42336733307962562057, 5226612100693890248, 769757829575895560, 580410199012443304, 193138745982331064, 37049281795243656, 12255855249538975, 2430618975948674, 574264256795521, 185084174068864, 69017260925056, 11085449443968, 708039682704, 595130098728, 148489550271, 34532264778, 11413786633, 583183048, 613581320, 38931112, 59943224, 11155464, 935967, 155394, 152065, 34304, 9472, 2560, 656, 40, 63, 10, 1],
  [2155, 126053173389264530129, 10886490321085872215, 10453153829404371409, 1535012054151578704, 2269392810106192, 96921215906108784, 915069645433156, 6215837017079659, 357638324522513, 22628611138055, 88693368278273, 50090771481856, 4578779952448, 1411796977008, 90752768068, 23174935147, 345069265, 5648773207, 1435850193, 490013776, 27530576, 52778864, 4550980, 1868907, 322321, 107783, 18433, 6912, 1344, 368, 68, 43, 1, 3],
  [4243, 252106346778512282850, 21772980642108044522, 2477577970740610786, 3083464538424314081, 5664684457586400, 194968332792803232, 1830139291108232, 11305774144072339, 715276665833762, 45257226539018, 177318013881090, 12220612742657, 9157559889792, 2840824155040, 181522330760, 45280388243, 690220258, 11293417706, 4214930146, 779749601, 38285024, 38711200, 9085832, 2640019, 643874, 154122, 37122, 8705, 2944, 928, 136, 19, 2, 2],
  [8311, 209064788377671744725, 43618018878253742228, 4955437412230793348, 1555243075600798855, 12455268826139009, 106209893356232512, 2534379750163028, 5723049601619319, 1430553315153749, 90514432177428, 73161046787844, 24372506020103, 791384776449, 1283534705216, 362960694612, 91617397111, 1396938965, 5406885012, 2788504708, 212074631, 75516289, 27090752, 5587540, 1348983, 456533, 58644, 9988, 5383, 769, 576, 84, 55, 5, 0],
  [255, 122981671575990644218, 13521119055974851897, 9838817230352367880, 3110767626178308383, 20406938003603970, 194405383903816593, 1691064073715944, 11446099202190079, 2861106630049530, 181028931206713, 146596967484936, 48745012040223, 1582769564162, 2498349932689, 725939473128, 183218820095, 2726781178, 10813525305, 1277913352, 155717919, 156275202, 36350865, 12222696, 3681023, 573178, 101945, 3592, 11807, 514, 145, 232, 63, 10, 1],
  [235, 245963343151980235489, 27042238111966813735, 1517994863240053317, 1609849233997387371, 40813893187339601, 82565993163216503, 3382128147431557, 6003695506773227, 1218613364272609, 362057879173159, 11718975359045, 27396158092395, 2890661221457, 598654402935, 352370463877, 91622717163, 5721785569, 4514356007, 3646329413, 311506539, 112289105, 18175607, 3473541, 2118891, 355809, 198695, 2117, 6251, 1105, 375, 133, 43, 1, 3],
  [211, 196778781124611839378, 55237397728489811274, 4188911231086626014, 2930342123421214866, 81627786442836706, 237189597544229050, 20275037980329294, 12007392087288018, 2437227869440658, 724115690976330, 22338522202334, 54792316497042, 5781326899426, 1472186712762, 704740666446, 183261952210, 11782998418, 8827318858, 2997429470, 623016082, 153324258, 54175930, 6948174, 43218, 690834, 152650, 20702, 8338, 2274, 698, 78, 18, 2, 2],
  [503, 98409657069871131173, 30923211639374564228, 2617718812893518060, 1537228673081759012, 163255572613043604, 276220811484157220, 40550080322738828, 6000398566774004, 370857186317604, 322332485987460, 44677244421612, 38116359363876, 12662148322708, 2944368973092, 310037863564, 91328328180, 23297562148, 1212687492, 1632783852, 189052196, 38229396, 41243940, 13900428, 87284, 349476, 44164, 42476, 4388, 404, 292, 140, 52, 4, 0],
  [1727, 196819314139741214026, 42246757697413879305, 5235438450417607880, 3078961220735908616, 38280837522275944, 210168068472220232, 9042635125695560, 12000792838584744, 741710059584328, 644663898228744, 93751460777672, 5863974284808, 7732110360168, 391180073544, 620004419656, 183919911592, 49866702152, 2425702664, 2191888072, 394866184, 76463720, 15395400, 11019336, 178600, 703304, 83976, 24264, 12808, 616, 584, 72, 40, 8, 0],
  [2155, 98490723100129602257, 15318225117347395671, 10452861680711911889, 1546235049409847888, 76561332520905936, 132105417212118160, 18085202609854864, 5987118448194128, 1483420187584208, 163427889365072, 187501853052368, 16125995059536, 11066174187728, 782376903824, 140162716048, 94031205712, 30828374736, 5992251984, 1162759376, 722618704, 136079568, 30786704, 5249424, 340560, 354000, 163920, 60880, 9552, 1232, 144, 144, 16, 0, 0],
  [4243, 196981446200259204322, 16801392191488029930, 2458975989242320610, 3074455700259886305, 153122666115550688, 264210766761728288, 36170473955979808, 11974236900566176, 2966840173907168, 326855862554848, 75940841741024, 32251985990624, 4540095156448, 1564837697824, 280598061600, 183763250080, 61456471264, 16346518752, 2661079264, 304386784, 70815968, 44734752, 10564128, 681120, 707808, 20704, 51936, 3040, 2272, 288, 32, 32, 0, 0],
  [8311, 98814987221182364885, 33602784386985818260, 4990008459807225988, 1537229776028481671, 306245602797260417, 240191156298003008, 283352783496512, 5934144799722816, 1430080380639424, 653694465488000, 151881666962560, 46912070887040, 9080190313600, 3129860007744, 561175156032, 88097773120, 36677790912, 10883704960, 691643520, 608773248, 209003904, 22357824, 4613440, 1363264, 301248, 46208, 38016, 5760, 1152, 832, 64, 0, 0, 0],
  [255, 197629974442364710394, 67205568721626637625, 9980016915386851592, 3146517145289564447, 612495603691375874, 192151936444293313, 566430621911680, 11868561524562816, 2860160828122240, 181505934785856, 92656010873088, 23456471337216, 568177805568, 1861690216128, 22905858944, 193392195712, 21832747392, 4650718528, 1449348352, 209864960, 149573120, 45764544, 8966016, 2726784, 599168, 81216, 14592, 14592, 2304, 704, 128, 0, 0, 0],
  [235, 100112043704302914273, 60624161148683443751, 1225059449834226245, 1681330680234136171, 72091693008542225, 96073496736859335, 1132860237256001, 5722725680490240, 1216657873061888, 363016164519616, 185329267675712, 46917237641728, 1136372389376, 3723380431040, 46147244864, 60366812416, 60913517056, 9565678272, 3100806720, 155488768, 93620224, 20221632, 1416768, 1253888, 149504, 143040, 8768, 8704, 1536, 192, 64, 0, 0, 0],
  [211, 200224087412900795794, 47461346276337036618, 2450118898392274142, 3074430914254927250, 144161395515761954, 192146997768685770, 2265721816968834, 11445445925161537, 2433572101739520, 726053539880128, 89166378775936, 23444323378240, 2268449811712, 3047355392192, 365829956224, 51678587456, 35860599808, 894522560, 1688558976, 42824768, 170459392, 37309632, 3107200, 2249792, 315648, 23744, 17792, 5184, 3328, 192, 128, 0, 0, 0],
  [503, 105300269646448781861, 21135715986179443588, 6053159301458766060, 1537246247547158308, 288305181665348180, 96068034612040916, 4531442559999300, 4875463622432199, 364644155125057, 326464871020992, 178281222404672, 46888646756544, 4554079492672, 597152646336, 731659978048, 35711702464, 24208125248, 5278792128, 3377199680, 85895360, 72499776, 6543552, 4952640, 1370304, 844352, 47296, 35392, 10432, 2624, 192, 64, 0, 0, 0],
  [1727, 210600539275716646218, 42271430597969614345, 12106318603723085000, 4227695474681997832, 576610311791346856, 192140398551115960, 9063141743181448, 9751820867485599, 728189067235202, 651812965331841, 75087468078208, 23408549335168, 13574924969088, 1177125423232, 363809377920, 92898242432, 47610597248, 10557240192, 3264652416, 170676352, 144737408, 9629824, 9839744, 2936960, 623744, 77952, 5248, 4224, 1152, 128, 128, 0, 0, 0],
  [2155, 126053173389264530129, 10755884901099976791, 1154207115291224529, 3843423525748982864, 299118975868240, 96032828764476784, 18121614857677124, 1488967273054059, 1451979818487313, 181093346337287, 150174985702657, 46817098687744, 9832541801728, 2354250847488, 796338227456, 202976349952, 9322913280, 2860868096, 2502774016, 340370688, 21302528, 19244288, 8195328, 632064, 199936, 140544, 11520, 9472, 3328, 256, 0, 0, 0, 0],
  [4243, 252106346778512282850, 21511769802136253674, 2308414226304321250, 3074035133146958049, 950012957421280, 192048065342910368, 36242113023050632, 2978758101871251, 2903958562179362, 383970766786570, 23341961218818, 23265453248001, 1798019649024, 35577277952, 424445346304, 45179701760, 22936594688, 5721718784, 710839040, 684871168, 42601984, 34491904, 11406848, 1199616, 396800, 85504, 19968, 3584, 3584, 512, 0, 0, 0, 0],
  [8311, 209064788377671744725, 43023539604272232596, 4616828456971438212, 1536384247866217607, 2181775773583745, 95865823253585728, 444292913693268, 5958615715632503, 1304317497005909, 838035399865620, 68605435250436, 50929020898567, 2496527665153, 71154554880, 848873915392, 90355209216, 45889967872, 11447633152, 1420629760, 296078592, 88426496, 903168, 5851136, 2476032, 608256, 182272, 34816, 2048, 2048, 0, 0, 0, 0, 0],
  [255, 122981671575990644218, 12260102913973904697, 9233656913871585544, 3072769599539030303, 2956451520217602, 191731715226643345, 959023289991400, 11912902104492799, 2327160017649402, 463034596376121, 66567247384072, 9499333237279, 6092566975746, 1241820733441, 598219426816, 180693641216, 23010131712, 5715398144, 2840489472, 575654400, 181376256, 2068480, 10719232, 757760, 233472, 36864, 20480, 4096, 0, 0, 0, 0, 0, 0],
  [235, 245963343151980235489, 24520205827964919335, 20569736853750341, 1538355680834573931, 4785628727543121, 95233054322546295, 2128809219326085, 5811336978715883, 1558095291133409, 856799960119335, 115541235042373, 1405138313323, 12185134017297, 2483641468167, 96927226881, 86777810944, 45751823104, 11414079744, 1388894208, 76451840, 93203200, 3024128, 5382144, 1187840, 401408, 8192, 40960, 8192, 0, 0, 0, 0, 0, 0],
  [211, 196778781124611839378, 49040411655879175498, 41139473707173086, 3094722444735457426, 10697157362977506, 190464734305888442, 3131718549636430, 11622467799263442, 4242090488040082, 583301966885962, 231079249121502, 2810276890002, 6779155927842, 569236425226, 193854449922, 173824057345, 22717305600, 5715400192, 2776936704, 156050432, 185090816, 5790208, 11814144, 2375680, 802816, 16384, 16384, 0, 0, 0, 0, 0, 0, 0],
  [503, 98409657069871131173, 24293847017187527556, 82283413161122028, 1559744472262464804, 21398712566945172, 97201592512894244, 5138636632758924, 5230605813503220, 2872273627927844, 40704026913924, 180683520221676, 5620552469284, 13561532887636, 1139546608916, 387708901124, 71695418631, 45165127425, 11430799616, 1309238016, 316295424, 102007552, 10528000, 3967744, 558336, 557056, 32768, 32768, 0, 0, 0, 0, 0, 0, 0],
  [1727, 196819314139741214026, 48587711622468507145, 164566827124401352, 3047427021159971592, 42797425399185000, 212418683046898248, 10277273195258952, 10460936761948584, 1258539814533960, 81408054872072, 79892063732424, 11241109411336, 9544837244072, 2283388255032, 775417806344, 142313950751, 21609733634, 5681730049, 2618475008, 631542272, 204296704, 21322240, 7148032, 1382912, 66816, 65536, 0, 0, 0, 0, 0, 0, 0, 0],
  [2155, 98490723100129602257, 23388446950103005271, 329133379438004689, 1555243211475460688, 85594850546707664, 118592591432598672, 20554546658957712, 2908574522880592, 2446710884886224, 162816105566288, 159784145294800, 22434990959696, 1411589933392, 151550108528, 451328179524, 14050216043, 44293203985, 11363460103, 946181121, 189346816, 139371520, 47113216, 9315328, 3040256, 133888, 132352, 0, 0, 0, 0, 0, 0, 0, 0],
  [4243, 196981446200259204322, 46776893900470252778, 658337123656586978, 3398786887885411553, 171172108991253984, 165127587753531680, 59119093793485344, 5821547107984544, 319453398273248, 325632227860704, 38076217899744, 44577974470880, 2818884965088, 285920088992, 902673181576, 32395400339, 19866931234, 4473310218, 1888167938, 378697729, 9193472, 25806848, 4802560, 1693696, 283392, 6656, 1280, 0, 0, 0, 0, 0, 0, 0],
  [8311, 98814987221182364885, 19766530029766637716, 1316323501979793540, 1897587012430772359, 342361815184936577, 42042392548028992, 64199390105019712, 11643094161444160, 920381706082496, 651264455640192, 76152117015680, 19061747126400, 5981368104320, 640559653696, 705817937492, 47594089847, 39733863509, 10020359188, 2706772996, 761573383, 17338369, 34770944, 9670656, 2618368, 845568, 9472, 2816, 1280, 0, 0, 0, 0, 0, 0],
  [255, 197629974442364710394, 39533904479363048761, 2632647002684776712, 2641972143447417119, 972954006437711106, 84155159544488129, 56363177495120512, 5276187595938688, 2122238388610176, 176629004717376, 152305290979584, 39497929924864, 11962736208384, 1349839831952, 312073717992, 77991594751, 32223086842, 2860861497, 1135355912, 445195295, 34938882, 20258817, 6430720, 768000, 560896, 24064, 4608, 6656, 1280, 0, 0, 0, 0, 0],
  [235, 100112043704302914273, 5285336264857378343, 5265571082233627205, 672539743444161131, 1081216863012641297, 168222357286323399, 40598386907649345, 10530385244792576, 3118577138878464, 353258009452224, 23135521428032, 7527604045312, 4958896837952, 2424868865648, 624231075972, 155983271147, 47266370017, 1426755623, 2270777413, 894655595, 69878801, 40517639, 13713409, 1532928, 19200, 108800, 9216, 9216, 2816, 256, 0, 0, 0, 0],
  [211, 200224087408605828498, 10584183327527316810, 10530016264626410718, 1345356563550107026, 721281831307748642, 47862477251741898, 9121584035884674, 2958410696772161, 607654743610368, 706516018851008, 46271043118464, 9557733837120, 9917793675904, 177149905056, 423828432200, 37105101011, 8633328274, 2853445706, 263364830, 715636114, 139757602, 9733130, 14848002, 2856961, 37632, 218624, 19712, 6144, 768, 512, 0, 0, 0, 0],
  [503, 105300269642153814565, 21168366653981150084, 2613306048870426860, 2690713127369686820, 289642158008388180, 96006433775162580, 18524643047234884, 5987190136411591, 1215309487942977, 287132131051968, 92542087028288, 23513514185408, 7739600491840, 354028229952, 847321258644, 74144142583, 17266656549, 5706891396, 459363820, 340486948, 27854164, 19487764, 13710340, 1516551, 272129, 178432, 35584, 12544, 1792, 256, 0, 0, 0, 0],
  [1727, 210600539284306580810, 42336733307962562057, 5226612100693890248, 769757829575895560, 580410199012443304, 193138745982331064, 37049281795243656, 12255855249538975, 2430618975948674, 574264256795521, 185084174068864, 69017260925056, 11085449443968, 708039682704, 595130098728, 148489550271, 34532264778, 11413786633, 583183048, 680690184, 55708328, 38971704, 10631176, 3819551, 614146, 94721, 20992, 8704, 2560, 512, 0, 0, 0, 0],
  [2155, 126053173389264530129, 10886490321085872215, 10453153829404371409, 1535012054151578704, 2269392810106192, 96921215906108784, 915069645433156, 6215837017079659, 357638324522513, 22628611138055, 88693368278273, 50090771481856, 4578779952448, 1411796977008, 90752768068, 23174935147, 345069265, 5648773207, 1167414737, 355796048, 111416656, 10835824, 1405252, 3441771, 191249, 255239, 41985, 5120, 1024, 0, 0, 0, 0, 0],
  [4243, 252106346778512282850, 21772980642108044522, 2477577970740610786, 3083464538424314081, 5664684457586400, 194968332792803232, 1830139291108232, 11305774144072339, 715276665833762, 45257226539018, 177318013881090, 12220612742657, 9157559889792, 2840824155040, 181522330760, 45280388243, 690220258, 11293417706, 2335881954, 712640737, 155725536, 21933984, 2794376, 2640019, 54050, 166410, 2306, 10241, 2048, 0, 0, 0, 0, 0],
  [8311, 209064788377671744725, 43618018878253742228, 4955437412230793348, 1555243075600798855, 12455268826139009, 106209893356232512, 2534379750163028, 5723049601619319, 1430553315153749, 90514432177428, 73161046787844, 24372506020103, 791384776449, 1283534705216, 362960694612, 91617397111, 1396938965, 5406885012, 372585604, 346292359, 41961857, 43867968, 5587540, 1086839, 112469, 87316, 5892, 4359, 1, 0, 0, 0, 0, 0],
  [255, 122981671575990644218, 13521119055974851897, 9838817230352367880, 3110767626178308383, 20406938003603970, 194405383903816593, 1691064073715944, 11446099202190079, 2861106630049530, 181028931206713, 146596967484936, 48745012040223, 1582769564162, 2498349932689, 725939473128, 183218820095, 2726781178, 10813525305, 741042440, 692588831, 89166338, 19573649, 11174120, 2173695, 147194, 179769, 11784, 8735, 258, 1, 0, 0, 0, 0],
  [235, 245963343151980235489, 27042238111966813735, 1517994863240053317, 1609849233997387371, 40813893187339601, 82565993163216503, 3382128147431557, 6003695506773227, 1218613364272609, 362057879173159, 11718975359045, 27396158092395, 2890661221457, 598654402935, 352370463877, 91622717163, 5721785569, 4514356007, 1498845765, 311506539, 179397969, 39147127, 5570693, 480491, 339425, 96295, 18501, 107, 1809, 263, 1, 0, 0, 0],
  [211, 196778781124611839378, 55237397728489811274, 4188911231086626014, 2930342123421214866, 81627786442836706, 237189597544229050, 20275037980329294, 12007392087288018, 2437227869440658, 724115690976330, 22338522202334, 54792316497042, 5781326899426, 1472186712762, 704740666446, 183261952210, 11782998418, 8827318858, 2997429470, 623016082, 86215394, 12232890, 12453198, 960722, 920210, 242762, 37086, 5522, 2850, 522, 2, 1, 0, 0],
  [503, 98409657069871131173, 30923211639374564228, 2617718812893518060, 1537228673081759012, 163255572613043604, 276220811484157220, 40550080322738828, 6000398566774004, 370857186317604, 322332485987460, 44677244421612, 38116359363876, 12662148322708, 2944368973092, 310037863564, 91328328180, 23297562148, 1212687492, 1632783852, 189052196, 172447124, 19223844, 8133260, 611572, 546084, 208004, 8684, 11044, 596, 276, 4, 7, 1, 0],
  [1727, 196819314139741214026, 42246757697413879305, 5235438450417607880, 3078961220735908616, 38280837522275944, 210168068472220232, 9042635125695560, 12000792838584744, 741710059584328, 644663898228744, 93751460777672, 5863974284808, 7732110360168, 391180073544, 620004419656, 183919911592, 49866702152, 2425702664, 2191888072, 394866184, 76463720, 34269768, 11019336, 1227176, 310088, 215048, 17096, 5640, 1192, 824, 8, 31, 2, 1],
  [2155, 98490723100129602257, 15318225117347395671, 10452861680711911889, 1546235049409847888, 76561332520905936, 132105417212118160, 18085202609854864, 5987118448194128, 1483420187584208, 163427889365072, 187501853052368, 16125995059536, 11066174187728, 782376903824, 140162716048, 94031205712, 30828374736, 5992251984, 1162759376, 722618704, 152856784, 1426576, 5249424, 2437712, 616144, 184400, 38352, 11344, 2384, 880, 68, 43, 1, 3],
  [4243, 196981446200259204322, 16801392191488029930, 2458975989242320610, 3074455700259886305, 153122666115550688, 264210766761728288, 36170473955979808, 11974236900566176, 2966840173907168, 326855862554848, 75940841741024, 32251985990624, 4540095156448, 1564837697824, 280598061600, 183763250080, 61456471264, 16346518752, 2661079264, 304386784, 104370400, 2791712, 10564128, 681120, 232672, 57568, 15072, 2272, 736, 928, 136, 19, 2, 2],
  [8311, 98814987221182364885, 33602784386985818260, 4990008459807225988, 1537229776028481671, 306245602797260417, 240191156298003008, 283352783496512, 5934144799722816, 1430080380639424, 653694465488000, 151881666962560, 46912070887040, 9080190313600, 3129860007744, 561175156032, 88097773120, 36677790912, 10883704960, 691643520, 608773248, 209003904, 5580608, 4613440, 1363264, 415936, 33920, 13440, 4224, 1408, 832, 84, 55, 5, 0],
  [255, 197629974442364710394, 67205568721626637625, 9980016915386851592, 3146517145289564447, 612495603691375874, 192151936444293313, 566430621911680, 11868561524562816, 2860160828122240, 181505934785856, 92656010873088, 23456471337216, 568177805568, 1861690216128, 22905858944, 193392195712, 21832747392, 4650718528, 1449348352, 209864960, 149573120, 12210112, 8966016, 2661248, 631936, 68928, 10496, 8448, 2560, 912, 232, 63, 10, 1]
]



/-! ## Certificate: frames `0..166`, and `frame 166 = frame 102` -/

private def chain : List (List ℕ) → Bool
  | a :: b :: r => (stepF a == b) && chain (b :: r)
  | _ => true

lemma chain_get : ∀ (l : List (List ℕ)), chain l = true → ∀ i, i + 1 < l.length →
    stepF (l.getD i []) = l.getD (i + 1) []
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | a :: b :: r, h, i, hi => by
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at h
    rcases i with _ | i
    · simpa using h.1
    · have := chain_get (b :: r) h.2 i (by simp at hi ⊢; omega)
      simpa using this

lemma chain_frames : chain frames = true := by decide +kernel

lemma frames_len : frames.length = 167 := by decide +kernel

lemma frames_zero : frames.getD 0 [] = [1] := by decide +kernel

lemma frames_per : frames.getD 166 [] = frames.getD 102 [] := by decide +kernel

lemma Fr_frames : ∀ t, t ≤ 166 → Fr t = frames.getD t []
  | 0, _ => frames_zero.symm
  | t + 1, h => by
    rw [Fr, Fr_frames t (by omega)]
    exact chain_get frames chain_frames t (by rw [frames_len]; omega)

lemma Fr_per (n : ℕ) : Fr (102 + n + 64) = Fr (102 + n) := by
  induction n with
  | zero => rw [Fr_frames _ (by norm_num), Fr_frames _ (by norm_num)]; exact frames_per
  | succ n ih =>
    rw [show 102 + (n + 1) + 64 = (102 + n + 64) + 1 by ring, Fr, ih]; rfl

private def frameAt (t : ℕ) : List ℕ := frames.getD (if t < 166 then t else 102 + (t - 102) % 64) []

lemma Fr_frameAt : ∀ t, Fr t = frameAt t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : t < 166
    · rw [Fr_frames t (by omega), frameAt, if_pos h]
    · have e1 : Fr t = Fr (t - 64) := by
        have := Fr_per (t - 64 - 102)
        rw [show 102 + (t - 64 - 102) + 64 = t by omega,
          show 102 + (t - 64 - 102) = t - 64 by omega] at this
        exact this
      rw [e1, ih (t - 64) (by omega), frameAt, frameAt, if_neg h]
      congr 1
      split_ifs with h2
      · omega
      · omega

lemma row_eq (t y : ℕ) : row t y = (frameAt t).getD y 0 := by rw [row, Fr_frameAt]

/-! ## The static orbit of rows 0..2 -/

private def oTab : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, 1 => 3
  | 0, 2 => 3
  | 0, 3 => 1
  | 1, 0 => 28266325898314098989465955668
  | 1, 1 => 28266325898314098989465955669
  | 1, 2 => 28266325898314098989465955671
  | 1, 3 => 28266325898314098989465955670
  | 2, 0 => 50923151247967980363293299362
  | 2, 1 => 50923151247967980363293299362
  | 2, 2 => 50923151247967980363293299362
  | 2, 3 => 50923151247967980363293299362
  | _, _ => 0
private def offM : ℕ := 19852075075323772566009086280
private def onM : ℕ := 295147905248073351168

private def red (x : ℕ) : ℕ := if x < 96 then x else 64 + (x - 64) % 32

private def O (x y ph : ℕ) : Bool := (oTab y ph).testBit (red x)

lemma red_sub (x : ℕ) (h : 96 + 32 ≤ x) : red x = red (x - 32) := by
  unfold red; split_ifs <;> omega

lemma red_sub64 (x : ℕ) (h : 96 + 64 ≤ x) : red x = red (x - 64) := by
  unfold red; split_ifs <;> omega

lemma frameAt_sub (t : ℕ) (h : 230 ≤ t) : frameAt t = frameAt (t - 64) := by
  unfold frameAt
  rw [if_neg (by omega), if_neg (by omega),
    show (t - 64 - 102) % 64 = (t - 102) % 64 by omega]

/-- Depths 64 and 65 of the trapezoid carry the static orbit. -/
lemma trapO_small : ∀ t < 260, ∀ y < 3, ∀ j < 2, 64 + j + y ≤ t →
    ((frameAt t).getD y 0).testBit (64 + j) = O (t - (64 + j) - y) y (t % 4) := by
  decide +kernel

lemma trapO (t y j : ℕ) (hy : y < 3) (hj : j < 2) (ht : 64 + j + y ≤ t) :
    (row t y).testBit (64 + j) = O (t - (64 + j) - y) y (t % 4) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : t < 260
    · rw [row_eq]; exact trapO_small t h y hy j hj ht
    · have e1 : row t y = row (t - 64) y := by
        rw [row_eq, row_eq, frameAt_sub t (by omega)]
      rw [e1, ih (t - 64) (by omega) (by omega), O, O, red_sub64 (t - (64 + j) - y) (by omega)]
      congr 2
      · omega
      · omega

private def admissible (x : ℕ) (v : Bool) : Bool :=
  !((offM.testBit (red x)) && v) && !((onM.testBit (red x)) && !v)

private def localOK (x y ph : ℕ) (v : Bool) : Bool :=
  rule782 (O x y ph) (O (x + 1) y ph) (if x = 0 then O 1 y ph else O (x - 1) y ph)
    (if y < 2 then O x (y + 1) ph else if x ≤ 2 then O 3 x ph else v)
    (if y = 0 then O x 1 ph else O x (y - 1) ph) == O x y ((ph + 1) % 4)

private def localAll : Bool :=
  (List.range 129).all fun x => (List.range 3).all fun y => (List.range 4).all fun ph =>
    [false, true].all fun v => (decide (y = 2 ∧ 3 ≤ x) && !admissible x v) || localOK x y ph v

lemma localAll_true : localAll = true := by decide +kernel

lemma local_small : ∀ x < 129, ∀ y < 3, ∀ ph < 4, ∀ v : Bool,
    (y = 2 ∧ 3 ≤ x → admissible x v = true) → localOK x y ph v = true := by
  intro x hx y hy ph hph v ha
  have h := localAll_true
  simp only [localAll, List.all_eq_true, List.mem_range, List.mem_cons, List.mem_nil_iff,
    or_false] at h
  have h' := h x hx y hy ph hph v (by cases v <;> simp)
  by_cases hp : y = 2 ∧ 3 ≤ x
  · have := ha hp
    simpa [hp, this] using h'
  · simpa [hp] using h'

lemma local_all (x y ph : ℕ) (v : Bool) (hy : y < 3) (hph : ph < 4)
    (ha : y = 2 ∧ 3 ≤ x → admissible x v = true) : localOK x y ph v = true := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x < 129
    · exact local_small x h y hy ph hph v ha
    · have r0 := red_sub x (by omega)
      have r1 := red_sub (x + 1) (by omega)
      have r2 := red_sub (x - 1) (by omega)
      have := ih (x - 32) (by omega) (by
        intro h'; have := ha ⟨h'.1, by omega⟩
        simpa [admissible, r0] using this)
      simp only [localOK, O] at this ⊢
      rw [if_neg (show ¬ x = 0 by omega), if_neg (show ¬ x ≤ 2 by omega), r0, r1, r2]
      rw [if_neg (show ¬ x - 32 = 0 by omega), if_neg (show ¬ x - 32 ≤ 2 by omega)] at this
      rw [show x - 32 + 1 = x + 1 - 32 by omega, show x - 32 - 1 = x - 1 - 32 by omega] at this
      exact this

/-! ## The wake invariant -/

private def Inv (t : ℕ) : Prop :=
  ∀ x y : ℕ, y ≤ 2 → x + y + 64 ≤ t → cell 782 t x y = O x y (t % 4)

theorem inv_all (hQ : ∀ t x : ℕ, 3 ≤ x → x + 67 ≤ t → admissible x (cell 782 t x 3) = true) :
    ∀ t, Inv t := by
  intro t
  induction t with
  | zero => intro x y _ h; omega
  | succ t ih =>
    intro x y hy hxy
    by_cases hk : x + y + 66 ≤ t + 1
    · rw [cell_succ]
      have hc := ih x y hy (by omega)
      have he : cell 782 t ((x : ℤ) + 1) y = O (x + 1) y (t % 4) := by
        have := ih (x + 1) y hy (by omega); push_cast at this; exact this
      have hw : cell 782 t ((x : ℤ) - 1) y =
          (if x = 0 then O 1 y (t % 4) else O (x - 1) y (t % 4)) := by
        split_ifs with h0
        · subst h0
          rw [show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, cell_neg_i]
          exact ih 1 y hy (by omega)
        · rw [show ((x : ℤ) - 1) = ((x - 1 : ℕ) : ℤ) by omega]
          exact ih (x - 1) y hy (by omega)
      have hn : cell 782 t (x : ℤ) ((y : ℤ) + 1) =
          (if y < 2 then O x (y + 1) (t % 4) else if x ≤ 2 then O 3 x (t % 4)
            else cell 782 t x 3) := by
        split_ifs with h1 h2
        · have := ih x (y + 1) (by omega) (by omega); push_cast at this; exact this
        · rw [show (y : ℤ) + 1 = ((3 : ℕ) : ℤ) by omega, ← cell_swap]
          exact ih 3 x (by omega) (by omega)
        · rw [show (y : ℤ) + 1 = 3 by omega]
      have hs : cell 782 t (x : ℤ) ((y : ℤ) - 1) =
          (if y = 0 then O x 1 (t % 4) else O x (y - 1) (t % 4)) := by
        split_ifs with h0
        · subst h0
          rw [show ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) by norm_num, cell_neg_j]
          exact ih x 1 (by omega) (by omega)
        · rw [show ((y : ℤ) - 1) = ((y - 1 : ℕ) : ℤ) by omega]
          exact ih x (y - 1) (by omega) (by omega)
      rw [hc, he, hw, hn, hs]
      have hl := local_all x y (t % 4) (cell 782 t x 3) (by omega) (Nat.mod_lt _ (by norm_num))
        (fun h => hQ t x h.2 (by omega))
      simp only [localOK, beq_iff_eq] at hl
      rw [hl, show (t % 4 + 1) % 4 = (t + 1) % 4 by omega]
    · have := trap (t + 1) (t + 1 - x - y) y (by unfold CC; omega)
      rw [show (((t + 1 : ℕ) : ℤ) - ((t + 1 - x - y : ℕ) : ℤ) - (y : ℤ)) = (x : ℤ) by omega] at this
      rw [this]
      have := trapO (t + 1) y (t + 1 - x - y - 64) (by omega) (by omega) (by omega)
      rw [show 64 + (t + 1 - x - y - 64) = t + 1 - x - y by omega,
        show t + 1 - (t + 1 - x - y) - y = x by omega] at this
      exact this

/-! ## Readable form of the row-3 condition -/

/-- Row-3 positions that must be OFF. -/
private def row3Off (x : ℕ) : Prop :=
  x = 3 ∨ x = 6 ∨ x = 8 ∨ x = 16 ∨ x = 19 ∨ x = 21 ∨ x = 30 ∨
    (33 ≤ x ∧ (x % 32 = 1 ∨ x % 32 = 3 ∨ x % 32 = 5 ∨ x % 32 = 6 ∨ x % 32 = 14 ∨
      x % 32 = 16 ∨ x % 32 = 18 ∨ x % 32 = 21 ∨ x % 32 = 30))

/-- Row-3 positions that must be ON. -/
private def row3On (x : ℕ) : Prop := x = 20 ∨ (36 ≤ x ∧ x % 32 = 4)

private instance (x : ℕ) : Decidable (row3Off x) := by unfold row3Off; infer_instance
private instance (x : ℕ) : Decidable (row3On x) := by unfold row3On; infer_instance

lemma masks_small : ∀ x < 96, (offM.testBit x = true ↔ row3Off x) ∧
    (onM.testBit x = true ↔ row3On x) := by decide +kernel

lemma masks (x : ℕ) : (offM.testBit (red x) = true ↔ row3Off x) ∧
    (onM.testBit (red x) = true ↔ row3On x) := by
  by_cases h : x < 96
  · rw [red, if_pos h]; exact masks_small x h
  · rw [red, if_neg h]
    have := masks_small (64 + (x - 64) % 32) (by omega)
    rw [this.1, this.2]
    constructor
    · unfold row3Off; omega
    · unfold row3On; omega

/-- **Main theorem.** The static row-3 condition, at depth `≥ 64` behind the front,
implies that `(2,1)` is ON at every time `t ≥ 21`. -/
theorem c21_of_row3
    (h : ∀ t x : ℕ, x + 67 ≤ t →
      (row3Off x → cell 782 t x 3 = false) ∧ (row3On x → cell 782 t x 3 = true)) :
    ∀ t : ℕ, 21 ≤ t → cell 782 t 2 1 = true := by
  have hQ : ∀ t x : ℕ, 3 ≤ x → x + 67 ≤ t → admissible x (cell 782 t x 3) = true := by
    intro t x _ hx
    have hm := masks x
    have hh := h t x hx
    unfold admissible
    cases hv : cell 782 t x 3
    · by_cases hon : row3On x
      · have := hh.2 hon; rw [hv] at this; exact absurd this (by decide)
      · have : onM.testBit (red x) = false := by
          by_contra hc; exact hon (hm.2.1 (by simpa using hc))
        simp [this]
    · by_cases hoff : row3Off x
      · have := hh.1 hoff; rw [hv] at this; exact absurd this (by decide)
      · have : offM.testBit (red x) = false := by
          by_contra hc; exact hoff (hm.1.1 (by simpa using hc))
        simp [this]
  intro t ht
  by_cases h67 : 67 ≤ t
  · have := inv_all hQ t 2 1 (by norm_num) (by omega)
    have hO : ∀ ph < 4, O 2 1 ph = true := by decide +kernel
    have e : cell 782 t ((2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = cell 782 t 2 1 := by norm_num
    rw [← e, this]
    exact hO _ (Nat.mod_lt _ (by norm_num))
  · have := trap t (t - 3) 1 (by unfold CC; omega)
    rw [show ((t : ℤ) - ((t - 3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = 2 by omega] at this
    have hc : ∀ t < 67, 21 ≤ t → ((frames.getD t []).getD 1 0).testBit (t - 3) = true := by
      decide +kernel
    rw [show ((1 : ℕ) : ℤ) = 1 by norm_num] at this
    rw [this, row, Fr_frames t (by omega)]
    exact hc t (by omega) ht

end OMA.R_oeis_a284024_R3.O



namespace OMA.R_oeis_a284024_R3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284024.main := by
  intro h1 h2
  have c21 := O.c21_of_row3 (fun t x hx => ⟨fun hx' => h1 t x hx hx', fun hx' => h2 t x hx hx'⟩)
  have hh := M.H1_and_H2_iff_c21.2 c21
  exact R1code.iff_clock.mpr ⟨hh.1, hh.2⟩

end OMA.R_oeis_a284024_R3
