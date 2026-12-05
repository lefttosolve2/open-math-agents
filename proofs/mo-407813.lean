import OMAStatements.S_mo_407813

-- Problem: mo-407813
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_407813.main := by
  intro x
  have hc := (Real.cosh_pos x).ne'
  have h0 : HasDerivAt (fun y : ℝ => Real.sinh y / Real.cosh y) (1 - Real.tanh x ^ 2) x :=
    ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc).congr_deriv (by rw [Real.tanh_eq_sinh_div_cosh]; field_simp)
  have h1 : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x :=
    h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => Real.tanh_eq_sinh_div_cosh y)
  exact ⟨h1, ((h1.pow 2).const_sub 1).congr_deriv (by norm_num)⟩
