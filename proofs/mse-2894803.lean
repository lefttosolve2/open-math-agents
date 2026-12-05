import OMAStatements.S_mse_2894803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2894803.main := by
  intro a b c h1 h2
  have h3 : a ^ 4 ∣ b ^ 2 := by
    rw [show a ^ 4 = (a ^ 2) ^ 2 by ring]
    exact pow_dvd_pow_of_dvd h1 2
  have h4 : a ^ 4 * b ^ 5 ∣ b ^ 7 := by
    rw [show b ^ 7 = b ^ 2 * b ^ 5 by ring]
    exact mul_dvd_mul_right h3 _
  have h5 : b ^ 7 ∣ b ^ 9 := pow_dvd_pow b (by norm_num)
  have h6 : b ^ 9 ∣ c ^ 3 := by
    rw [show b ^ 9 = (b ^ 3) ^ 3 by ring]
    exact pow_dvd_pow_of_dvd h2 3
  exact h4.trans (h5.trans h6)
