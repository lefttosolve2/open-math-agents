import OMAStatements.S_oeis_a056169

-- Problem: A056169: Number of unitary prime divisors of n.
-- Credit: @weishuyue (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_oeis_a056169.main := by
  intro n
  simp only [OMA.S_oeis_a056169.a]
  exact Finset.card_filter_le _ _
