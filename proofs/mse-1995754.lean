import OMAStatements.S_mse_1995754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1995754.main := by
  intro a b h
  have h1 : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ a + b := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ a ^ 2 + b ^ 2 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ (a ^ 2 + b ^ 2) + 2 * a * b := by
    rw [show (a ^ 2 + b ^ 2) + 2 * a * b = (a + b) * (a + b) by ring]
    exact Dvd.dvd.mul_right h1 _
  have hab : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 * a * b := by
    have := Nat.dvd_sub h3 h2
    rwa [Nat.add_sub_cancel_left] at this
  have ha : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 * a ^ 2 := by
    have h4 : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 * a ^ 2 + 2 * a * b := by
      rw [show 2 * a ^ 2 + 2 * a * b = (2 * a) * (a + b) by ring]
      exact Dvd.dvd.mul_left h1 _
    have := Nat.dvd_sub h4 hab
    rwa [Nat.add_sub_cancel] at this
  have hb : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 * b ^ 2 := by
    have h4 : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 * b ^ 2 + 2 * a * b := by
      rw [show 2 * b ^ 2 + 2 * a * b = (2 * b) * (a + b) by ring]
      exact Dvd.dvd.mul_left h1 _
    have := Nat.dvd_sub h4 hab
    rwa [Nat.add_sub_cancel] at this
  have hg : Nat.gcd (2 * a ^ 2) (2 * b ^ 2) = 2 := by
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one (Nat.Coprime.pow 2 2 h), mul_one]
  have h2d : Nat.gcd (a + b) (a ^ 2 + b ^ 2) ∣ 2 := by
    have := Nat.dvd_gcd ha hb
    rwa [hg] at this
  exact (Nat.dvd_prime Nat.prime_two).mp h2d
