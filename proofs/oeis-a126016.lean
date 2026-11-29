import OMAStatements.S_oeis_a126016

open OMA.S_oeis_a126016 ArithmeticFunction in
theorem OMA.solution : type_of% @OMA.S_oeis_a126016.main := by
  intro n hn _ p q hp hq hpq hsum
  refine ⟨Nat.mul_pos hp.pos hq.pos, fun k => ?_⟩
  cases k with
  | zero => simp [hp.ne_one]
  | succ k =>
    have := hn.1
    have : (p + 1) * (q + 1) = p * q + (p + q + 1) := by ring
    rw [Function.iterate_succ_apply, s, isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_primes hp hq).2 hpq), sigma_one_apply, sigma_one_apply, hp.sum_divisors,
      hq.sum_divisors, show (p + 1) * (q + 1) - p * q = n by omega]
    exact hn.2 k
