import OMAStatements.S_mo_425996

-- Credit: @Oceanswave

/-- Distribute `χ t` into the finite sum, apply the multiplicativity `χ (k + t) = χ k * χ t`,
and reindex the sum over the finite abelian group `A` by the right translation `k ↦ k + t`. -/
theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro _ _ _ χ f hχ t
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun k => ?_
  change χ t * (χ k * f (k + t)) = χ (k + t) * f (k + t)
  rw [hχ k t]
  ring
