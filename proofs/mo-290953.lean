import OMAStatements.S_mo_290953

-- Problem: mo-290953
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_290953.main := by
  intro I J _ r q α h0 h1 hr hq hsr hsq i
  refine ⟨fun j => add_nonneg (mul_nonneg h0 (hr j)) (mul_nonneg (by linarith) (hq i j)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsr, hsq i]
  ring
