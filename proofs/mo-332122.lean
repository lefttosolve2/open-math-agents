import OMAStatements.S_mo_332122

-- Problem: mo-332122
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    show (max (x + 1 - (y + 1) - 1) 0) ^ 2 = (max (x - y - 1) 0) ^ 2
    have e : x + 1 - (y + 1) - 1 = x - y - 1 := by ring
    rw [e]
  · intro x y hx0 hx1 hy0 hy1
    show (max (x - y - 1) 0) ^ 2 = 0
    rw [max_eq_right (by linarith)]; norm_num
  · show (max ((2:ℝ) - 0 - 1) 0) ^ 2 = 1
    norm_num
