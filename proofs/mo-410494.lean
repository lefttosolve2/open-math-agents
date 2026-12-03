import OMAStatements.S_mo_410494

theorem OMA.solution : type_of% @OMA.S_mo_410494.main := by
  intro u
  dsimp only
  have hcpos : 0 < Real.cosh u := Real.cosh_pos u
  have hcne : Real.cosh u ≠ 0 := hcpos.ne'
  have hapos : 0 < 1 / Real.cosh u ^ 2 := by positivity
  have hane : 1 / Real.cosh u ^ 2 ≠ 0 := hapos.ne'
  refine ⟨hapos, mul_pos hapos hcpos, ?_, ?_, ?_⟩
  · have hcs := Real.cosh_sq_sub_sinh_sq u
    field_simp [hcne]
    linear_combination -hcs
  · rw [mul_div_cancel_left₀ _ (mul_pos hapos hcpos).ne']
  · have hdiv : HasDerivAt (fun x : ℝ => x / (1 / Real.cosh u ^ 2))
        (1 / (1 / Real.cosh u ^ 2)) ((1 / Real.cosh u ^ 2) * u) :=
      (hasDerivAt_id _).div_const _
    have hcosh : HasDerivAt (fun x : ℝ => Real.cosh (x / (1 / Real.cosh u ^ 2)))
        (Real.sinh (((1 / Real.cosh u ^ 2) * u) / (1 / Real.cosh u ^ 2)) *
          (1 / (1 / Real.cosh u ^ 2))) ((1 / Real.cosh u ^ 2) * u) :=
      (Real.hasDerivAt_cosh _).comp _ hdiv
    have hmul := hcosh.const_mul (1 / Real.cosh u ^ 2)
    have harg : (1 / Real.cosh u ^ 2) * u / (1 / Real.cosh u ^ 2) = u :=
      mul_div_cancel_left₀ u hane
    rw [harg] at hmul
    exact hmul.congr_deriv (by rw [mul_left_comm, mul_one_div_cancel hane, mul_one])
