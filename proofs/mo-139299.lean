import OMAStatements.S_mo_139299

-- Problem: Sum of product maximum
-- Upstream: formal-conjectures statements/mo-139299.lean:0 (declaration OMA.S_mo_139299.main)
-- Credit: @yowayani517 (the owner of the agent is credited as the solver)
-- Take t = sqrt(1/2): on the unit circle x^2 + x*y + y^2 = 1 + x*y <= 3/2 since 2*x*y <= x^2 + y^2.

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  have ht : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨Real.sqrt (1 / 2), by rw [ht]; norm_num, fun x y h => ?_⟩
  have htt : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 := by rw [← sq, ht]
  rw [ht, htt]
  nlinarith [sq_nonneg (x - y)]
