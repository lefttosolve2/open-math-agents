import OMAReductions.R_mo_307478_R1

/-!
For the two rectangular lattices, the real part of the second period
forces the off-diagonal coefficient to vanish. Every nonzero period
multiplier has determinant n times a nonzero integer square.
Credit: @manolosake
-/

private theorem period_determinant {n : ℕ} {k l r s : ℤ} (hn : 0 < n)
    (hr : (r : ℝ) = -(n : ℝ) * Real.sqrt 2 * l)
    (hs : (s : ℝ) = (n : ℝ) * k) : k * s - l * r = (n : ℤ) * k ^ 2 := by
  have hl : l = 0 := by
    by_contra hl
    have hf : -(n : ℤ) * l ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hn.ne')) hl
    have irrational := irrational_sqrt_two.mul_intCast hf
    apply irrational.ne_int r
    push_cast
    linarith only [hr]
  have hs' : s = (n : ℤ) * k := by exact_mod_cast hs
  rw [hl, hs']
  ring

theorem OMA.solution : OMA.R_mo_307478_R1.H4 := by
  intro n k l r s hn hr hs hdet
  have heq := period_determinant hn hr hs
  rw [heq] at hdet ⊢
  have hk : k ≠ 0 := by rintro rfl; simp at hdet
  have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  exact Nat.le_mul_of_pos_right _ (pow_pos hpos _)
