import OMAStatements.S_mo_243149

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_243149.main := by
  constructor
  · intro s
    unfold OMA.S_mo_243149.sigma
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    induction s with
    | zero => norm_num
    | succ s ih =>
      rw [Finset.sum_range_succ, ih]
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega
  · have hsig : ∀ n : ℕ, OMA.S_mo_243149.sigma n = ArithmeticFunction.sigma 1 n := fun n => by
      simp [OMA.S_mo_243149.sigma, ArithmeticFunction.sigma_apply]
    have hmul : ∀ a b : ℕ, Nat.Coprime a b →
        OMA.S_mo_243149.sigma (a * b) = OMA.S_mo_243149.sigma a * OMA.S_mo_243149.sigma b := by
      intro a b hcop
      simp only [hsig]
      exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
    rw [hmul (3 * 7 * 11) 13 (by decide), hmul (3 * 7) 11 (by decide), hmul 3 7 (by decide)]
    decide
