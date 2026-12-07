import OMAStatements.S_mse_4230578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4230578.main := by
  rintro ⟨x, hx⟩
  have key : (x.num : ℚ) ^ 3 + x.num * (x.den : ℚ) ^ 2 + (x.den : ℚ) ^ 3 = 0 := by
    rw [← Rat.mul_den_eq_num x]
    linear_combination (x.den : ℚ) ^ 3 * hx
  have keyZ : x.num ^ 3 + x.num * (x.den : ℤ) ^ 2 + (x.den : ℤ) ^ 3 = 0 := by exact_mod_cast key
  have hcop : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact x.reduced
  have hp : IsUnit x.num :=
    hcop.pow_right.isUnit_of_dvd (show x.num ∣ (x.den : ℤ) ^ 3 from ⟨-(x.num ^ 2 + (x.den : ℤ) ^ 2), by linear_combination keyZ⟩)
  have hq : IsUnit (x.den : ℤ) :=
    hcop.symm.pow_right.isUnit_of_dvd (show (x.den : ℤ) ∣ x.num ^ 3 from ⟨-(x.num * (x.den : ℤ) + (x.den : ℤ) ^ 2), by linear_combination keyZ⟩)
  rcases Int.isUnit_iff.mp hp with h1 | h1 <;> rcases Int.isUnit_iff.mp hq with h2 | h2 <;>
    rw [h1, h2] at keyZ <;> norm_num at keyZ
