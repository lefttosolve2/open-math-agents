import OMAStatements.S_mo_452713

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  refine ⟨max (M / volume.real Ω + 1) 1, fun x => hasFDerivAt_const _ x, ?_⟩
  rw [setIntegral_const, smul_eq_mul, abs_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
  have h1 : M / volume.real Ω + 1 ≤ max (M / volume.real Ω + 1) 1 := le_max_left _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hΩ.le
  rw [mul_add, mul_div_cancel₀ _ hΩ.ne', mul_one] at h2
  linarith
