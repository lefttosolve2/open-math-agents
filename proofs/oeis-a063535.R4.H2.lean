import OMAReductions.R_oeis_a063535_R4

-- Credit: @phigrosgame
-- H2 fails at k = 3: the primes 7 and 11 give (11 - 7) ^ 2 = 16, which is not below 2 * 7 = 14.
theorem OMA.disproof : ¬ OMA.R_oeis_a063535_R4.H2 := by
  intro h
  have h3 := h 3
  rw [Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven] at h3
  norm_num at h3
