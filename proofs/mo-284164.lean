import OMAStatements.S_mo_284164

-- Problem: Sub-quadratic Kolmogorov-Arnold?
-- Upstream: formal-conjectures statements/mo-284164.lean:0 (declaration OMA.S_mo_284164.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_284164.main := by
  intro n x
  rw [sq, Finset.sum_mul]
  simp only [Finset.mul_sum]
