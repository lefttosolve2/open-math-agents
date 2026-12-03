import OMAStatements.S_mo_235369

open OMA.S_mo_235369 in
theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hH : ∀ k z, H (k + 2) z = 2 * z * H (k + 1) z - 2 * ((k : ℝ) + 1) * H k z :=
    fun k z => rfl
  induction n with
  | zero =>
    have h0 : ∀ z, H 0 z = 1 := fun z => rfl
    have h1 : ∀ z, H 1 z = 2 * z := fun z => rfl
    have h2 : ∀ z, H 2 z = 2 * z * (2 * z) - 2 * 1 * 1 := fun z => by
      rw [show (2 : ℕ) = 0 + 2 from rfl, hH, h1, h0]; push_cast; ring
    simp only [Finset.sum_range_one, zero_add, h0, h1, h2]
    simp
    field_simp
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have A3 : ∀ z, H (n + 1 + 2) z = 2 * z * H (n + 2) z - 2 * ((n : ℝ) + 2) * H (n + 1) z :=
      fun z => by rw [hH]; push_cast; ring
    rw [show n + 1 + 1 = n + 2 from rfl, A3, A3, hH n x, hH n y, Nat.factorial_succ (n + 1)]
    push_cast
    have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring
