import OMAStatements.S_mo_452713

namespace OMA.P_mo_452713

open MeasureTheory Set

theorem solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  let C : ℝ := max M 0 / volume.real Ω + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max M 0 / volume.real Ω := div_nonneg (le_max_right M 0) hΩ.le
    linarith
  refine ⟨C, fun x => hasFDerivAt_const C x, ?_⟩
  rw [setIntegral_const, smul_eq_mul, abs_of_pos hC_pos]
  have heq : volume.real Ω * C = max M 0 + volume.real Ω := by
    dsimp only [C]
    field_simp [hΩ.ne']
  rw [heq]
  linarith [le_max_left M 0]

end OMA.P_mo_452713

theorem OMA.solution : type_of% @OMA.S_mo_452713.main :=
  OMA.P_mo_452713.solution
