import OMAStatements.S_mo_429443

-- Problem: mo-429443
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  show (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)).toTopologicalSpace = (inferInstance : UniformSpace ℝ).toTopologicalSpace ∧ UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ) ≠ (inferInstance : UniformSpace ℝ)
  constructor
  · exact (Real.exp_strictMono.isEmbedding_of_ordConnected (by rw [Real.range_exp]; exact Set.ordConnected_Ioi)).eq_induced.symm
  · intro heq
    have h0 : @UniformContinuous ℝ ℝ (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)) (inferInstance : UniformSpace ℝ) Real.exp := uniformContinuous_comap
    rw [heq] at h0
    have h : UniformContinuous Real.exp := h0
    rw [Metric.uniformContinuous_iff] at h
    obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have h2δ : 0 < 2 / δ := div_pos two_pos hδ
    have hd2 := @hd (Real.log (2 / δ) + δ / 2) (Real.log (2 / δ)) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ2]; linarith)
    rw [Real.dist_eq, Real.exp_add, Real.exp_log h2δ] at hd2
    have h1 : δ / 2 + 1 ≤ Real.exp (δ / 2) := Real.add_one_le_exp _
    have h3 : 2 / δ * (δ / 2 + 1) ≤ 2 / δ * Real.exp (δ / 2) := mul_le_mul_of_nonneg_left h1 (le_of_lt h2δ)
    have h4 : 2 / δ * (δ / 2 + 1) = 1 + 2 / δ := by field_simp
    have h5 := abs_lt.mp hd2
    linarith [h5.2]
