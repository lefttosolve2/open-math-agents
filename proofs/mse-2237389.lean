import OMAStatements.S_mse_2237389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2237389.main := by
  intro a n k hk hd h
  have h1 : Nat.gcd (a ^ k) n = 1 := by
    rw [h.gcd_eq]
    simp
  have h2 : Nat.gcd a n ∣ Nat.gcd (a ^ k) n := Nat.gcd_dvd_gcd_of_dvd_left n (dvd_pow_self a hk.ne')
  rw [h1] at h2
  have h3 := Nat.le_of_dvd one_pos h2
  omega
