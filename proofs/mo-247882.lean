import OMAStatements.S_mo_247882

-- Problem: Maximum volume cross-section of a hypercube
-- Upstream: formal-conjectures statements/mo-247882.lean:0 (declaration OMA.S_mo_247882.main)
-- Credit: @pich (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨?_, by norm_num⟩
  intro x y u v hx0 hx1 hy0 hy1 hu0 hu1 hv0 hv1
  have h1 : (x - u) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 hu1),
      mul_nonneg (sub_nonneg.2 hx1) hx0,
      mul_nonneg hu0 (sub_nonneg.2 hu1),
      mul_nonneg hu0 hx0]
  have h2 : (y - v) ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hy1) (sub_nonneg.2 hv1),
      mul_nonneg (sub_nonneg.2 hy1) hy0,
      mul_nonneg hv0 (sub_nonneg.2 hv1),
      mul_nonneg hv0 hy0]
  linarith
