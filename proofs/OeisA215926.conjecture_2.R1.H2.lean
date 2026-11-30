import OMAReductions.R_OeisA215926_conjecture_2_R1

-- Step OeisA215926.conjecture_2.R1.H2
-- Credit: @rafallex
-- Shorter proof; replaces the earlier merged proof (PR #5469).

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R1.H2 := by
  intro j q hq htwo hlt
  have hs : (∑ d ∈ (2 ^ j : ℕ).divisors, d) + 1 = 2 ^ (j + 1) := by
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    simpa [Function.Embedding.coeFn_mk] using geom_sum_mul_add (1 : ℕ) (j + 1)
  have hcop := ((Nat.coprime_primes Nat.prime_two hq).mpr (by omega)).pow_left j
  have hpos : 0 < 2 ^ j * q := Nat.mul_pos (by positivity) hq.pos
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, Nat.abundant_iff_sum_divisors,
    hcop.sum_divisors_mul, hq.divisors, Finset.sum_pair hq.ne_one.symm]
  have h := congrArg (· * (1 + q)) hs
  rw [pow_succ'] at h
  have hb : q + 1 ≤ 2 * 2 ^ j := by omega
  have hbound : 2 * (2 ^ j * q) ≤ (∑ d ∈ (2 ^ j : ℕ).divisors, d) * (1 + q) := by
    nlinarith only [h, hb]
  omega
