import OMAStatements.S_oeis_a308047

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a308047.main := by
  intro n _
  unfold OMA.S_oeis_a308047.a
  have h : ∑ d ∈ n.divisors, (2 * (n / d) + (n / d) ^ 2)
      = ∑ d ∈ n.divisors, (2 * d + d ^ 2) :=
    Nat.sum_div_divisors n (fun d => 2 * d + d ^ 2)
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
