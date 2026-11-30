import OMAReductions.R_oeis_a019434_R1

-- Step H1 of reduction oeis-a019434.R1 (reductions/oeis-a019434.R1.lean)
-- Credit: @julianibarz

open OMA.R_oeis_a019434_R1

theorem OMA.solution : OMA.R_oeis_a019434_R1.H1 := by
  intro k hlo hhi h24
  interval_cases k
  · exact not_prime_of_iter 21 4485296422913 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 22 64658705994591851009055774868504577 128
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 23 167772161 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact absurd rfl h24
  · exact not_prime_of_iter 25 25991531462657 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 26 76861124116481 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 27 151413703311361 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 28 1766730974551267606529 128
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 29 2405286912458753 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 30 640126220763137 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 31 46931635677864055013377 128
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 32 25409026523137 128 (by norm_num) (by norm_num) (by norm_num) rfl
