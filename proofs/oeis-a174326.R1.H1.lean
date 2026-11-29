import OMAReductions.R_oeis_a174326_R1

theorem OMA.solution : OMA.R_oeis_a174326_R1.H1 := by
  intro k hk3 hk5
  interval_cases k
  · rw [show 3 ^ (2 ^ 3) + 2 ^ (2 ^ 3) = 17 * 401 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show 3 ^ (2 ^ 4) + 2 ^ (2 ^ 4) = 3041 * 14177 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show 3 ^ (2 ^ 5) + 2 ^ (2 ^ 5) = 1153 * 1607133116929 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
