import OMAStatements.S_mse_32737
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_32737.main := by
  intro a b h
  have ha := @Int.gcd_dvd_left (a + b) (a - b)
  have hb := @Int.gcd_dvd_right (a + b) (a - b)
  have h1 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * a := by
    have e : 2 * a = (a + b) + (a - b) := by ring
    rw [e]
    exact dvd_add ha hb
  have h2 : ((Int.gcd (a + b) (a - b) : ℕ) : ℤ) ∣ 2 * b := by
    have e : 2 * b = (a + b) - (a - b) := by ring
    rw [e]
    exact dvd_sub ha hb
  have h3 := Int.dvd_gcd h1 h2
  rw [Int.gcd_mul_left, h] at h3
  have h4 : Int.gcd (a + b) (a - b) ∣ 2 := by exact_mod_cast h3
  exact (Nat.dvd_prime Nat.prime_two).mp h4
