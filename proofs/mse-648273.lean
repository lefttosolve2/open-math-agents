import OMAStatements.S_mse_648273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_648273.main := by
  intro n _
  have h := Nat.sub_dvd_pow_sub_pow 4 1 n
  rw [one_pow] at h
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  exact (show 3 ∣ 4 - 1 by norm_num).trans h
