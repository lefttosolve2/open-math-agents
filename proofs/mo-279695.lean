import OMAStatements.S_mo_279695

-- Problem: mo-279695
-- Upstream: formal-conjectures statements/mo-279695.lean (declaration OMA.S_mo_279695.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The numerator is -c (yP - xQ) = -(x^2 + y^2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by
  intro x y P Q h1 h2
  dsimp only
  have e : (x ^ 2 + y ^ 2) / (y * P - x * Q) * (y * P - x * Q) = x ^ 2 + y ^ 2 := div_mul_cancel₀ _ h2
  rw [div_eq_iff h1]
  linear_combination -e
