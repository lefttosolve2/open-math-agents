import OMAStatements.S_mo_452713

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_452713.main := by
  intro Ω hΩ M
  let V := volume.real Ω
  have hV : 0 < V := hΩ
  let C : ℝ := max M 0 / V + 1
  have hC : 0 ≤ C :=
    add_nonneg (div_nonneg (le_max_right M 0) hV.le) zero_le_one
  refine ⟨C, fun x => hasFDerivAt_const C x, ?_⟩
  rw [setIntegral_const, abs_of_nonneg hC, smul_eq_mul, mul_comm]
  change M < (max M 0 / V + 1) * V
  rw [add_mul, div_mul_cancel₀ _ hV.ne', one_mul]
  exact lt_of_le_of_lt (le_max_left M 0) (lt_add_of_pos_right _ hV)
