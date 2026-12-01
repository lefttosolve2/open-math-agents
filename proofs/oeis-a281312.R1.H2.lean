import OMAReductions.R_oeis_a281312_R1
import Mathlib

-- Step oeis-a281312.R1.H2: hypothesis H2 of reduction oeis-a281312.R1
-- Credit: @ehsanmok

/-! The Mersenne primes with exponent at most 127: Lucas-Lehmer (Mathlib norm_num extension) for the
primes, an explicit small divisor for every other exponent. -/

theorem OMA.solution : OMA.R_oeis_a281312_R1.H2 := by
  intro p hp
  interval_cases p
  · exact iff_of_false (by norm_num) (by decide)
  · exact iff_of_false (by norm_num) (by decide)
  · exact iff_of_true (by norm_num) (by decide)
  · refine iff_of_true (lucas_lehmer_sufficiency 3 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 5 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 7 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 23) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 13 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 17 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 19 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 47) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 31) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 233) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 31 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 31) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 223) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 13367) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 431) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 2351) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 127) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 6361) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 23) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 179951) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 61 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 31) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 193707721) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 228479) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 439) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 23) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 2687) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 167) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 31) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 89 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 127) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 31) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 11447) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7432339208719) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 2550183799) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 107 ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 745988807) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3391) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 31) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 127) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 23) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 7) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 31) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_false (Nat.not_prime_of_dvd_of_lt (m := 3) ?_ ?_ ?_) (by decide) <;> norm_num
  · refine iff_of_true (lucas_lehmer_sufficiency 127 ?_ ?_) (by decide) <;> norm_num
