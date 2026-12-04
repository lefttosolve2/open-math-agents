import OMAStatements.S_mo_332122

-- Problem: mo-332122
-- Upstream: formal-conjectures statements/mo-332122.lean (declaration OMA.S_mo_332122.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Shift invariance; x - y - 1 <= 0 on the unit square; f(2, 0) = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := by
  dsimp only
  refine ⟨fun x y => ?_, fun x y hx hx1 hy hy1 => ?_, ?_⟩
  · rw [show x + 1 - (y + 1) - 1 = x - y - 1 by ring]
  · rw [max_eq_right (by linarith)]
    norm_num
  · norm_num [max_def]
