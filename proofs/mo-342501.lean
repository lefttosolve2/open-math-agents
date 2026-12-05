import OMAStatements.S_mo_342501

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨x₀, hx₀⟩ := hf 1
  let g : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) x₀
  refine ⟨g, fun r => ?_, g.uniformContinuous⟩
  change f (r • x₀) = r
  rw [map_smul, hx₀, smul_eq_mul, mul_one]
