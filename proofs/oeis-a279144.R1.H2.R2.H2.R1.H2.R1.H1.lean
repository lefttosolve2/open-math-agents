import OMAReductions.R_oeis_a279144_R1_H2_R2_H2_R1_H2_R1

-- Credit: @caolvchong218
-- Base window for the reduction by @bobcy2015.
-- The following finite grid lemmas through cell_eq_gridVal are adapted from
-- @qu1r0ra's ancestor reduction (PR #37879), where they are private.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/29447412a07d032b4be146b73cb69a3ba8e25192/reductions/oeis-a279144.R1.lean
-- We recheck the grid against the original cell recurrence in the kernel.
open OMA.S_oeis_a279144

private def rule137 (c e w n s : Bool) : Bool :=
  if c then decide ((e.toNat + w.toNat + n.toNat + s.toNat) % 2 = 1)
  else !(e || w || n || s)

private lemma rule137_eq (c e w n s : Bool) :
    (137 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) =
      rule137 c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

private lemma cell_succ (t : ℕ) (i j : ℤ) :
    cell 137 (t + 1) i j =
      rule137 (cell 137 t i j) (cell 137 t (i + 1) j) (cell 137 t (i - 1) j)
        (cell 137 t i (j + 1)) (cell 137 t i (j - 1)) := by
  exact rule137_eq _ _ _ _ _

private lemma negLeft (i : ℤ) : -i + 1 = -(i - 1) := by omega
private lemma negRight (i : ℤ) : -i - 1 = -(i + 1) := by omega

private lemma cell_neg_i (t : ℕ) (i j : ℤ) : cell 137 t (-i) j = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft i, negRight i, ih i j, ih (i - 1) j, ih (i + 1) j,
        ih i (j + 1), ih i (j - 1)]
    congr 1
    omega

private lemma cell_neg_j (t : ℕ) (i j : ℤ) : cell 137 t i (-j) = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [negLeft j, negRight j, ih i j, ih (i + 1) j, ih (i - 1) j,
        ih i (j - 1), ih i (j + 1)]
    congr 1
    omega

private lemma cell_swap (t : ℕ) (i j : ℤ) : cell 137 t j i = cell 137 t i j := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih i (j + 1), ih i (j - 1), ih (i + 1) j, ih (i - 1) j]
    congr 1
    omega

private lemma cell_natAbs (t : ℕ) (i j : ℤ) :
    cell 137 t i j = cell 137 t (i.natAbs : ℤ) (j.natAbs : ℤ) := by
  rcases Int.natAbs_eq i with hi | hi <;> rcases Int.natAbs_eq j with hj | hj
  · conv_lhs => rw [hi, hj]
  · conv_lhs => rw [hi, hj]
    exact cell_neg_j t _ _
  · conv_lhs => rw [hi, hj]
    exact cell_neg_i t _ _
  · conv_lhs => rw [hi, hj]
    rw [cell_neg_i, cell_neg_j]

private lemma cell_outside (t : ℕ) (i j : ℤ) (h : t < i.natAbs + j.natAbs) :
    cell 137 t i j = decide (t % 2 = 1) := by
  induction t generalizing i j with
  | zero =>
    simp only [cell]
    have hne : ¬(i = 0 ∧ j = 0) := by omega
    simp [hne]
  | succ t ih =>
    rw [cell_succ, ih i j (by omega), ih (i + 1) j (by omega),
        ih (i - 1) j (by omega), ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases hmod with hm | hm
    · have hm1 : (t + 1) % 2 = 1 := by omega
      simp [hm, hm1, rule137]
    · have hm1 : (t + 1) % 2 ≠ 1 := by omega
      simp [hm, hm1, rule137]

private def bit137 (m k : ℕ) : Bool := (m / 2 ^ k) % 2 == 1

private def gridRow : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 2, 0 => 5
  | 3, 1 => 2
  | 4, 0 => 21
  | 5, 1 => 10 | 5, 2 => 12
  | 6, 0 => 85 | 6, 1 => 8 | 6, 2 => 16
  | 7, 1 => 34 | 7, 2 => 4 | 7, 3 => 8
  | 8, 0 => 349 | 8, 1 => 8 | 8, 2 => 16
  | 9, 0 => 20 | 9, 1 => 170 | 9, 2 => 196 | 9, 3 => 104 | 9, 4 => 48
  | 10, 0 => 1345 | 10, 1 => 128 | 10, 2 => 272
  | 11, 0 => 28 | 11, 1 => 558 | 11, 2 => 68 | 11, 3 => 232 | 11, 4 => 240 | 11, 5 => 96
  | 12, 0 => 5589 | 12, 1 => 128 | 12, 2 => 336 | 12, 4 => 256
  | 13, 0 => 320 | 13, 1 => 2730 | 13, 2 => 3076 | 13, 3 => 1704 | 13, 4 => 112 | 13, 5 => 224 | 13, 6 => 192
  | 14, 0 => 21525 | 14, 1 => 2048 | 14, 2 => 4432 | 14, 3 => 544 | 14, 4 => 1280 | 14, 6 => 256
  | 15, 0 => 448 | 15, 1 => 8874 | 15, 2 => 1028 | 15, 3 => 2184 | 15, 4 => 80 | 15, 5 => 736 | 15, 6 => 64 | 15, 7 => 128
  | 16, 0 => 89429 | 16, 1 => 2176 | 16, 2 => 4432 | 16, 3 => 544 | 16, 4 => 1344 | 16, 5 => 128 | 16, 6 => 256
  | 17, 0 => 5120 | 17, 1 => 43562 | 17, 2 => 50180 | 17, 3 => 26760 | 17, 4 => 12304 | 17, 5 => 6688 | 17, 6 => 3136 | 17, 7 => 1664 | 17, 8 => 768
  | 18, 0 => 344533 | 18, 1 => 32896 | 18, 2 => 69968 | 18, 3 => 544 | 18, 4 => 1344 | 18, 5 => 128 | 18, 6 => 256
  | 19, 0 => 7488 | 19, 1 => 143018 | 19, 2 => 17412 | 19, 3 => 59528 | 19, 4 => 61456 | 19, 5 => 31264 | 19, 6 => 15424 | 19, 7 => 7808 | 19, 8 => 3840 | 19, 9 => 1536
  | 20, 0 => 1430549 | 20, 1 => 33280 | 20, 2 => 87376 | 20, 3 => 544 | 20, 4 => 66880 | 20, 5 => 128 | 20, 6 => 256
  | _, _ => 0

private def gridVal (t i j : ℕ) : Bool :=
  if t < i + j then decide (t % 2 = 1) else bit137 (gridRow t (min i j)) (max i j)

private lemma gridVal_symm (t i j : ℕ) : gridVal t j i = gridVal t i j := by
  simp only [gridVal, Nat.add_comm j i, min_comm j i, max_comm j i]

private def stepGridVal (t i j : ℕ) : Bool :=
  rule137
    (gridVal t i j)
    (gridVal t (i + 1) j)
    (gridVal t (if i = 0 then 1 else i - 1) j)
    (gridVal t i (j + 1))
    (gridVal t i (if j = 0 then 1 else j - 1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
private lemma gridVal_step_ok :
    ∀ t : Fin 20, ∀ i : Fin 21, ∀ j : Fin 21,
      i.val + j.val ≤ t.val + 1 → j.val ≤ i.val →
      stepGridVal t.val i.val j.val = gridVal (t.val + 1) i.val j.val := by
  decide +kernel

private lemma natAbs_sub_one (k : ℕ) :
    ((k : ℤ) - 1).natAbs = if k = 0 then 1 else k - 1 := by
  cases k with
  | zero => rfl
  | succ k => simp

private lemma cell_eq_gridVal (t : ℕ) (ht : t ≤ 20) (i j : ℤ) :
    cell 137 t i j = gridVal t i.natAbs j.natAbs := by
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
          cell 137 (t + 1) (u : ℤ) (v : ℤ) = gridVal (t + 1) u v by
        rcases le_total y x with hyx | hxy
        · exact step x y hle hyx
        · rw [← cell_swap, ← gridVal_symm]
          exact step y x (by omega) hxy
      intro u v huv hvu
      rw [cell_succ, ih (by omega), ih (by omega), ih (by omega), ih (by omega), ih (by omega)]
      have hu1 : ((u : ℤ) + 1).natAbs = u + 1 := by omega
      have hv1 : ((v : ℤ) + 1).natAbs = v + 1 := by omega
      simp only [Int.natAbs_natCast, hu1, hv1, natAbs_sub_one]
      exact gridVal_step_ok ⟨t, by omega⟩ ⟨u, by omega⟩ ⟨v, by omega⟩ huv hvu

/-- In the base interval even the individual cells vanish. -/
private lemma three_dark (t : ℕ) (hl : 12 ≤ t) (hu : t ≤ 20) :
    cell 137 t 6 1 = false ∧ cell 137 t 8 1 = false ∧ cell 137 t 7 2 = false := by
  rw [cell_eq_gridVal t hu, cell_eq_gridVal t hu, cell_eq_gridVal t hu]
  have cert : ∀ s : Fin 21, 12 ≤ s.val →
      gridVal s.val 6 1 = false ∧ gridVal s.val 8 1 = false ∧
      gridVal s.val 7 2 = false := by decide +kernel
  exact cert ⟨t, by omega⟩ hl

theorem OMA.solution : OMA.R_oeis_a279144_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro t hl hu
  obtain ⟨ha, hb, hc⟩ := three_dark t (by omega) (by omega)
  rw [ha, hb, hc]
  rfl
