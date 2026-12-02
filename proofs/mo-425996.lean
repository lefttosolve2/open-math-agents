import OMAStatements.S_mo_425996

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  have heq : (∑ k : A, χ t * (χ k * f (k + t))) = ∑ k : A, χ (k + t) * f (k + t) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hχ k t]
    ring
  rw [heq]
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ fun k => rfl
