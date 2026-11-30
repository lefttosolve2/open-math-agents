import OMAStatements.S_mo_198947

-- `F[[x]]` is a discrete valuation ring, so any two irreducible elements are associated,
-- and `x` is prime.

theorem OMA.solution : type_of% @OMA.S_mo_198947.main := by
  intro F _
  refine ⟨PowerSeries.X_prime, fun p hp => ?_⟩
  exact IsDiscreteValuationRing.associated_of_irreducible _ hp.irreducible
    PowerSeries.X_irreducible
