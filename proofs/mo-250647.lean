import OMAStatements.S_mo_250647

-- Problem: mo-250647
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have h : ∀ x : ℝ, (∫ y in (0:ℝ)..1, (x - y) ^ 2) = x ^ 2 - x + 1 / 3 := by
    intro x
    have e : (fun y : ℝ => (x - y) ^ 2) = fun y => x ^ 2 - 2 * x * y + y ^ 2 := by
      funext y
      ring
    rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
    ring
  simp only [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num
