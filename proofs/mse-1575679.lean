import OMAStatements.S_mse_1575679
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1575679.main := by
  intro a ha n
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -a by linarith) n
  have e : 1 + (n : ℝ) * -a = 1 - n * a := by ring
  rw [e, ← sub_eq_add_neg] at h
  exact h
