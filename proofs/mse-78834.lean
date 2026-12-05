import OMAStatements.S_mse_78834
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_78834.main := by
  intro n hn
  have h1 : (3 : ℤ) ∣ 5 ^ n - 2 ^ n := by
    have := sub_dvd_pow_sub_pow (5 : ℤ) 2 n
    rwa [show (5 : ℤ) - 2 = 3 by norm_num] at this
  have h2 : (3 : ℤ) ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  have e : (2 : ℤ) ^ n + 3 ^ n - 5 ^ n = 3 ^ n - (5 ^ n - 2 ^ n) := by ring
  rw [e]
  exact dvd_sub h2 h1
