import OMAStatements.S_mo_16303

-- Problem: mo-16303
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n k a T hT
  have hsum : (∑ i, ((k i)^2 + (k i+a i)^2)) =
      2 * (∑ i, (k i+a i/2)^2) + (1/2) * ∑ i, (a i)^2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [← Real.exp_add, hsum]
  congr 1
  field_simp
  ring
