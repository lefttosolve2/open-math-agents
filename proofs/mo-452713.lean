import OMAStatements.S_mo_452713
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  let C := (|M|+1)/(volume.real Ω)
  have hC : 0 < C := div_pos (by positivity) hΩ
  refine ⟨C, ?_, ?_⟩
  · intro x
    exact hasFDerivAt_const (𝕜 := ℝ) C x
  · rw [integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, abs_of_pos hC]
    change M < volume.real Ω * C
    dsimp [C]
    field_simp
    have := le_abs_self M
    linarith