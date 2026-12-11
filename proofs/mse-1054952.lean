import OMAStatements.S_mse_1054952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1054952.main := by
  intro n
  have h : ((Int.gcd (6 * n - 1) (2 * n - 4) : ℕ) : ℤ) ∣ 11 := by
    have h1 : ((Int.gcd (6 * n - 1) (2 * n - 4) : ℕ) : ℤ) ∣ 6 * n - 1 := Int.gcd_dvd_left ..
    have h2 : ((Int.gcd (6 * n - 1) (2 * n - 4) : ℕ) : ℤ) ∣ 2 * n - 4 := Int.gcd_dvd_right ..
    have e : (11 : ℤ) = (6 * n - 1) - 3 * (2 * n - 4) := by ring
    rw [e]
    exact dvd_sub h1 (Dvd.dvd.mul_left h2 3)
  have h' : Int.gcd (6 * n - 1) (2 * n - 4) ∣ 11 := by exact_mod_cast h
  have hp : Nat.Prime 11 := by norm_num
  exact (Nat.dvd_prime hp).mp h'
