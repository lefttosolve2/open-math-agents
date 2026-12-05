import OMAStatements.S_mo_420110

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, fun x => ?_⟩
  conv_lhs => rw [Matrix.matrix_eq_sum_single (F x)]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]
