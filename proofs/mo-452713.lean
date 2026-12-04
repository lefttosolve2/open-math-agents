import OMAStatements.S_mo_452713

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  let C := (|M| + 1) / volume.real Ω
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, fun x => hasFDerivAt_const C x, ?_⟩
  rw [setIntegral_const, abs_of_pos hC, smul_eq_mul]
  dsimp [C]
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hΩ.ne']
  linarith [le_abs_self M]
