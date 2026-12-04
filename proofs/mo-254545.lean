import OMAStatements.S_mo_254545
theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have h1 : 0 ≤ τ ^ 2 := sq_nonneg τ
  have h2 : 0 ≤ -a * ξ ^ 2 := mul_nonneg (by linarith) (sq_nonneg ξ)
  have h3 : τ ^ 2 = 0 := by nlinarith
  have h4 : -a * ξ ^ 2 = 0 := by nlinarith
  refine ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h3, ?_⟩
  rcases mul_eq_zero.mp h4 with h5 | h5
  · linarith
  · exact pow_eq_zero_iff (two_ne_zero) |>.mp h5
