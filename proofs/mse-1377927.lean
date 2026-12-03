import OMAStatements.S_mse_1377927
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1377927.main := by
  intro x y n
  rw [pow_mul, pow_mul]
  have h : x + y ∣ x ^ 2 - y ^ 2 := ⟨x - y, by ring⟩
  exact dvd_trans h (sub_dvd_pow_sub_pow _ _ _)
