import OMAStatements.S_mo_250647

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have h : ∀ x : ℝ, ∫ y in (0:ℝ)..1, (x - y)^2 = x^2 - x + 1/3 := by
    intro x
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^2)]
    simp only [integral_pow]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [integral_pow, integral_id, intervalIntegral.integral_const]
  norm_num
