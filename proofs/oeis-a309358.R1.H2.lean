import OMAReductions.R_oeis_a309358_R1

-- Step oeis-a309358.R1.H2: hypothesis H2 of reduction oeis-a309358.R1
-- Explicit prime factors 73, 17, 353, 19841, 1265011073, 257, 10753, 1514497 for t = 2, ..., 9.

theorem OMA.solution : OMA.R_oeis_a309358_R1.H2 := by
  intro t h1 h2
  interval_cases t
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : 73 ∣ 10 ^ 2 ^ 2 + 1) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : 17 ∣ 10 ^ 2 ^ 3 + 1) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : 353 ∣ 10 ^ 2 ^ 4 + 1) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : 19841 ∣ 10 ^ 2 ^ 5 + 1) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : 1265011073 ∣ 10 ^ 2 ^ 6 + 1) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : 257 ∣ 10 ^ 2 ^ 7 + 1) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (by norm_num : 10753 ∣ 10 ^ 2 ^ 8 + 1) (by norm_num) (by norm_num)
  · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by decide +kernel) : 1514497 ∣ 10 ^ 2 ^ 9 + 1) (by norm_num) (by decide +kernel)
