import OMAStatements.S_mo_457190

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_457190.main := by
  intro a ha
  refine ⟨Real.exp_strictMono.comp (strictMono_mul_left_of_pos ha), ?_⟩
  intro x y
  rw [mul_add, Real.exp_add]
