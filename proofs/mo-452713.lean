import OMAStatements.S_mo_452713

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  let C : ℝ := max (M / volume.real Ω + 1) 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, fun x => hasFDerivAt_const C x, ?_⟩
  rw [setIntegral_const, smul_eq_mul, abs_of_pos hCpos]
  have hle : M / volume.real Ω + 1 ≤ C := le_max_left _ _
  have h1 : M + volume.real Ω ≤ volume.real Ω * C := by
    have := mul_le_mul_of_nonneg_left hle hΩ.le
    have hmul : volume.real Ω * (M / volume.real Ω + 1) = M + volume.real Ω := by
      field_simp [hΩ.ne']
    linarith
  linarith
