import OMAStatements.S_mo_194272

-- Problem: mo-194272
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  constructor
  · intro v hv
    exact (abs_eq (by norm_num : (0:ℤ) ≤ 1)).1 hv
  · intro a b
    rw [Real.volume_Icc, max_sub_min_eq_abs]
    congr 1
    rw [abs_eq_abs]
    left
    ring
