import OMAReductions.R_oeis_a174326_R1

/-!
The three small generalized Fermat numbers factor, so none of them is prime.
3 ^ 8 + 2 ^ 8 = 17 * 401,
3 ^ 16 + 2 ^ 16 = 3041 * 14177,
3 ^ 32 + 2 ^ 32 = 1153 * 1607133116929.
-/

-- Credit: @25wrt2wrbr-max

theorem OMA.solution : OMA.R_oeis_a174326_R1.H1 := by
  intro k hk3 hk5
  interval_cases k
  · rw [show 3 ^ (2 ^ 3) + 2 ^ (2 ^ 3) = 17 * 401 by norm_num]
    exact Nat.not_prime_mul (by decide) (by decide)
  · rw [show 3 ^ (2 ^ 4) + 2 ^ (2 ^ 4) = 3041 * 14177 by norm_num]
    exact Nat.not_prime_mul (by decide) (by decide)
  · rw [show 3 ^ (2 ^ 5) + 2 ^ (2 ^ 5) = 1153 * 1607133116929 by norm_num]
    exact Nat.not_prime_mul (by decide) (by decide)
