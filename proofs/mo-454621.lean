import OMAStatements.S_mo_454621

-- Problem: mo-454621
-- Upstream: formal-conjectures statements/mo-454621.lean (declaration OMA.S_mo_454621.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (sqrt 2 - 1)(sqrt 2 + 1) = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  dsimp only
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : 1 < Real.sqrt 2 := by nlinarith
  have h2 : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨by linarith, by linarith, ?_, by ring⟩
  rw [eq_div_iff (by linarith)]
  linear_combination hs
