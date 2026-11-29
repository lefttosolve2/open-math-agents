import OMAStatements.S_mo_243149

open OMA.S_mo_243149

theorem OMA.solution : type_of% @OMA.S_mo_243149.main := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [sigma, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    induction s with
    | zero => decide
    | succ s ih => simp only [Finset.sum_range_succ, Function.Embedding.coeFn_mk] at ih ⊢; omega
  · have h : ∀ n, sigma n = ArithmeticFunction.sigma 1 n := fun n => by
      simp [sigma, ArithmeticFunction.sigma_apply]
    rw [h]
    have hm := ArithmeticFunction.isMultiplicative_sigma (k := 1)
    rw [hm.map_mul_of_coprime (by decide), hm.map_mul_of_coprime (by decide),
        hm.map_mul_of_coprime (by decide)]
    simp only [ArithmeticFunction.sigma_apply]
    decide
