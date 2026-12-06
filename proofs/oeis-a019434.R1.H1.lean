import OMAReductions.R_oeis_a019434_R1

/-!
# Step `oeis-a019434.R1.H1`

Repeated modular squaring via `OMA.R_oeis_a019434_R1.not_prime_of_iter` certifies explicit proper
factors of `F_21, F_22, F_23` and `F_25, ..., F_32`.
-/

open OMA.R_oeis_a019434_R1 in
theorem OMA.solution : OMA.R_oeis_a019434_R1.H1 := by
  intro k hlo hhi hne24
  interval_cases k
  · exact not_prime_of_iter 21 4485296422913 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 22 64658705994591851009055774868504577 128
      (by norm_num) (by norm_num) (by norm_num) rfl
  · exact not_prime_of_iter 23 167772161 128 (by norm_num) (by norm_num) (by norm_num) rfl
  · exact absurd rfl hne24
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
