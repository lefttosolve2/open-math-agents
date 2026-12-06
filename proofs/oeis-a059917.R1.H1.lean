import OMAReductions.R_oeis_a059917_R1
import Mathlib

open OMA.S_oeis_a059917 in
theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n h1 h2
  have key : ∀ p : ℕ, 1 < p → p < (3 ^ 2 ^ n + 1) / 2 → p ∣ (3 ^ 2 ^ n + 1) / 2 → ¬ ((3 ^ 2 ^ n + 1) / 2).Prime := by
    intro p hp hlt hd hpr
    have := (Nat.dvd_prime hpr).1 hd
    omega
  show ¬ ((3 ^ 2 ^ n + 1) / 2).Prime
  interval_cases n
  · exact key 257 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact key 12289 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact key 134382593 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact key 59393 (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact key 790529 (by norm_num) (by decide +kernel) (by decide +kernel)
