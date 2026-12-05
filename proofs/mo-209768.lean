import OMAStatements.S_mo_209768

-- Problem: mo-209768
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have d1 : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext x
    exact (((hasDerivAt_id x).const_mul a).add_const b).deriv.trans (by simp)
  have hpos : 0 < Real.sqrt (1 + a^2) := Real.sqrt_pos.2 (by positivity)
  constructor
  · intro x; rw [d1]; simp
  · intro s
    rw [d1]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    refine ⟨s / Real.sqrt (1 + a^2), by first | exact div_mul_cancel₀ _ hpos.ne' | field_simp, fun y hy => ?_⟩
    exact eq_div_of_mul_eq hpos.ne' hy
