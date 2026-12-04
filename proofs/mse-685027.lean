import OMAStatements.S_mse_685027
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_685027.main := by
  intro a b hab
  have h1 : ((Int.gcd (a - b) (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) ∣ a - b := by apply Int.gcd_dvd_left
  have h2 : ((Int.gcd (a - b) (a ^ 2 + a * b + b ^ 2) : ℕ) : ℤ) ∣ a ^ 2 + a * b + b ^ 2 := by apply Int.gcd_dvd_right
  generalize Int.gcd (a - b) (a ^ 2 + a * b + b ^ 2) = d at h1 h2 ⊢
  obtain ⟨u, v, huv⟩ := hab
  have ca : IsCoprime (a - b) a := ⟨-v, u + v, by linear_combination huv⟩
  have cb : IsCoprime (a - b) b := ⟨u, u + v, by linear_combination huv⟩
  have cab : IsCoprime (d : ℤ) (a * b) := (IsCoprime.mul_right ca cb).of_isCoprime_of_dvd_left h1
  have h3 : (d : ℤ) ∣ 3 * (a * b) := by
    have e : 3 * (a * b) = (a ^ 2 + a * b + b ^ 2) - (a - b) * (a - b) := by ring
    rw [e]
    exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  have h4 : (d : ℤ) ∣ 3 := cab.dvd_of_dvd_mul_right h3
  have h5 : d ∣ 3 := Int.natCast_dvd_natCast.mp (by exact_mod_cast h4)
  exact (Nat.dvd_prime Nat.prime_three).mp h5
