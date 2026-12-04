import OMAStatements.S_mo_432121

-- Problem: mo-432121
-- Upstream: formal-conjectures statements/mo-432121.lean (declaration OMA.S_mo_432121.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det M is a unit of Z, so it is 1 or -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432121.main := by
  intro M hM hpos
  have h := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rcases Int.isUnit_iff.mp h with h1 | h1
  · exact h1
  · omega
