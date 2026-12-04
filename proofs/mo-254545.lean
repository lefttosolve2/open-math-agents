import OMAStatements.S_mo_254545

-- Problem: mo-254545
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have h1 : 0 ≤ -a * ξ^2 := mul_nonneg (by linarith) (sq_nonneg ξ)
  have h2 : τ^2 = 0 := by nlinarith [sq_nonneg τ]
  have h3 : a * ξ^2 = 0 := by linarith
  have h4 : ξ^2 = 0 := by
    rcases mul_eq_zero.1 h3 with h' | h'
    · linarith
    · exact h'
  exact ⟨(pow_eq_zero_iff two_ne_zero).1 h2, (pow_eq_zero_iff two_ne_zero).1 h4⟩
