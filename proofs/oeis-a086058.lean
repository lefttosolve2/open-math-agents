import OMAStatements.S_oeis_a086058

-- Problem: A086058: Decimal expansion of conjectured value of delta related to the Masser-Gramain constant.
-- Upstream: formal-conjectures statements/oeis-a086058.lean:0 (declaration OMA.S_oeis_a086058.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Every conjunct is true by the defining equation of a: a n is the n-th entry
-- of the registered digit list, so each side reduces to the same numeral.

theorem OMA.solution : type_of% @OMA.S_oeis_a086058.main := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
