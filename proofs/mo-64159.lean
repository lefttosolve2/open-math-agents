import OMAStatements.S_mo_64159

-- Problem: mo-64159
-- Upstream: formal-conjectures statements/mo-64159.lean (declaration OMA.S_mo_64159.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x = 1 forces y^2 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y h1 h2
  have hx : x = 1 := by linear_combination h2
  subst hx
  have hy : y ^ 2 = 0 := by linear_combination h1
  have hy' : y = 0 := (pow_eq_zero_iff two_ne_zero).mp hy
  subst hy'
  exact ⟨rfl, rfl, by ring⟩
