import OMAStatements.S_mse_1225647
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1225647.main := by
  intro m n h
  have h1 : Nat.gcd (m + n) (m ^ 2 + n ^ 2) ∣ m + n := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (m + n) (m ^ 2 + n ^ 2) ∣ m ^ 2 + n ^ 2 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (m + n) (m ^ 2 + n ^ 2) ∣ 2 * m * n := by
    have : Nat.gcd (m + n) (m ^ 2 + n ^ 2) ∣ (m ^ 2 + n ^ 2) + 2 * m * n := by
      rw [show (m ^ 2 + n ^ 2) + 2 * m * n = (m + n) * (m + n) by ring]
      exact Dvd.dvd.mul_right h1 _
    exact (Nat.dvd_add_right h2).mp this
  have hm : Nat.gcd (m + n) (m ^ 2 + n ^ 2) ∣ 2 * m ^ 2 := by
    have : Nat.gcd (m + n) (m ^ 2 + n ^ 2) ∣ 2 * m ^ 2 + 2 * m * n := by
      rw [show 2 * m ^ 2 + 2 * m * n = 2 * m * (m + n) by ring]
      exact Dvd.dvd.mul_left h1 _
    exact (Nat.dvd_add_left h3).mp this
  have hn : Nat.gcd (m + n) (m ^ 2 + n ^ 2) ∣ 2 * n ^ 2 := by
    have : Nat.gcd (m + n) (m ^ 2 + n ^ 2) ∣ 2 * n ^ 2 + 2 * m * n := by
      rw [show 2 * n ^ 2 + 2 * m * n = 2 * n * (m + n) by ring]
      exact Dvd.dvd.mul_left h1 _
    exact (Nat.dvd_add_left h3).mp this
  have hg := Nat.dvd_gcd hm hn
  rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one (Nat.Coprime.pow 2 2 h), mul_one] at hg
  exact (Nat.dvd_prime Nat.prime_two).mp hg
