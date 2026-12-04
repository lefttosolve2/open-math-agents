import OMAReductions.R_oeis_a059917_R1
import Mathlib

/-! Step H1 of oeis-a059917.R1: for `6 < n ≤ 11`, `(3 ^ 2 ^ n + 1) / 2` has a proper divisor
(`257`, `12289`, `134382593`, `59393`, `790529`), checked by the kernel. -/

namespace OMA.A059917H1

open OMA.S_oeis_a059917

theorem step : OMA.R_oeis_a059917_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Nat.not_prime_of_dvd_of_lt (m := 257) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 12289) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 134382593) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 59393) (by decide +kernel) (by norm_num)
      (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 790529) (by decide +kernel) (by norm_num)
      (by decide +kernel)

end OMA.A059917H1

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := OMA.A059917H1.step
