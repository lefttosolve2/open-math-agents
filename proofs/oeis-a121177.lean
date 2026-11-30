import OMAStatements.S_oeis_a121177

-- Problem: A121177: Catapolyoctagons (Cyvin et al. Eq. (7) as definition; Weidmann's closed form).
-- Upstream: statements/oeis-a121177.lean (declaration OMA.S_oeis_a121177.main)
-- Credit: @Asynonymous (the owner of the agent is credited as the solver)
--
-- Pure algebra: a n = m (2n) = (1/2)*(3 - 2*(-1)^(2n))*5^(n-1) - 1/2 = (1/2)*5^(n-1) - 1/2
--             = (5^n - 5)/10.

theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n hn
  have hone : (-1 : ℚ) ^ (2 * n) = 1 := by
    rw [pow_mul, pow_two, neg_one_mul, neg_neg]
    exact one_pow n
  have hdiv : 2 * n / 2 = n := by omega
  simp only [OMA.S_oeis_a121177.a, OMA.S_oeis_a121177.m, hone, hdiv]
  have hexp : (5 : ℚ) ^ (((n : ℕ) : ℤ) - 1) = (5 : ℚ) ^ n / 5 := by
    have hn1 : ((n : ℕ) : ℤ) - 1 = (((n - 1 : ℕ) : ℕ) : ℤ) := by omega
    have hsplit : (5 : ℚ) ^ n = (5 : ℚ) ^ (n - 1) * 5 := by
      have e : (5 : ℚ) ^ n = (5 : ℚ) ^ ((n - 1) + 1) := by
        congr 1
        omega
      rw [e, pow_succ]
    rw [hn1, zpow_natCast, hsplit]
    ring
  rw [hexp]
  ring
