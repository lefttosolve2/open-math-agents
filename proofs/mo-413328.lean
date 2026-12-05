import OMAStatements.S_mo_413328

-- Problem: mo-413328
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨fun t x y => ?_, fun x y => ⟨by simp [OMA.S_mo_413328.flow], by simp [OMA.S_mo_413328.flow]⟩, ?_, by positivity⟩
  · show (Real.cos (2*Real.pi*t)*x - Real.sin (2*Real.pi*t)*y)^2 + (Real.sin (2*Real.pi*t)*x + Real.cos (2*Real.pi*t)*y)^2 = x^2+y^2
    linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq (2*Real.pi*t)
  · have h1 : HasDerivAt (fun t : ℝ => 2*Real.pi*t) (2*Real.pi) 0 := ((hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi)).congr_deriv (by simp)
    have h2 := (Real.hasDerivAt_sin (2*Real.pi*0)).comp 0 h1
    exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [OMA.S_mo_413328.flow])).congr_deriv (by simp)
