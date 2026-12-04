import OMAStatements.S_mo_221884

-- Problem: mo-221884
-- Upstream: formal-conjectures statements/mo-221884.lean (declaration OMA.S_mo_221884.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Ring identities; x^2 + y^2 > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_221884.main := by
  intro x y
  refine ⟨by ring, by ring, fun h => ?_⟩
  have hpos : 0 < x ^ 2 + y ^ 2 := by
    rcases h with h | h
    · have := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg y]
    · have := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg x]
  nlinarith
