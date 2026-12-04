import OMAStatements.S_mo_419667

-- Problem: mo-419667
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_419667.main := by
  intro u v h1 h4
  have s4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [Real.sqrt_one] at h1
  rw [s4] at h4
  have hu : u^2 = 0 := by norm_num at h1 h4; linarith
  have hu0 : u = 0 := (pow_eq_zero_iff two_ne_zero).1 hu
  refine ⟨hu0, ?_⟩
  rw [hu] at h1
  norm_num at h1
  linarith
