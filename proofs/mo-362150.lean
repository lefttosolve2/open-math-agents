import OMAStatements.S_mo_362150

-- Problem: mo-362150
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_362150.main := by
  have e1 : {x : ℝ | |x| ≤ 1} = Set.Icc (-1) 1 := by ext x; simp [abs_le]
  have e2 : {x : ℝ | |2*x| ≤ 1} = Set.Icc (-1/2) (1/2) := by
    ext x; simp only [Set.mem_setOf_eq, abs_le, Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  rw [e1, e2, Real.volume_Icc, Real.volume_Icc]
  norm_num
