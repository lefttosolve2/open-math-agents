import OMAStatements.S_mo_362083

-- Problem: mo-362083
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h1 : Real.exp (-Real.log 2) = (1:ℝ)/2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h2 : Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) = Real.exp 1 := by rw [h1]; norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h2, ← Real.exp_add]
  intro h
  have h3 := Real.exp_injective h
  norm_num at h3
