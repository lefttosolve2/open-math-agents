import OMAStatements.S_mo_318757

-- Problem: mo-318757
-- Upstream: formal-conjectures statements/mo-318757.lean (declaration OMA.S_mo_318757.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. q v = 0 and q (J v) = 0 would put v and J v in L, forcing v = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_318757.main := by
  intro E _ _ J L q hq hqL hJ v hv
  rcases (hq v).lt_or_eq with h | h
  · linarith [hq (J v)]
  · rcases (hq (J v)).lt_or_eq with h' | h'
    · linarith
    · exact absurd (hJ v ((hqL v).1 h.symm) ((hqL (J v)).1 h'.symm)) hv
