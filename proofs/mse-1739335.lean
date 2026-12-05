import OMAStatements.S_mse_1739335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1739335.main := by
  intro m n hmn
  have h1 : Real.sqrt (m : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (Nat.cast_nonneg m) (by exact_mod_cast hmn)
  have h0 := Real.sqrt_nonneg (m : ℝ)
  have h0' := Real.sqrt_nonneg (n : ℝ)
  show Real.sqrt (m : ℝ) / (1 + Real.sqrt (m : ℝ)) < Real.sqrt (n : ℝ) / (1 + Real.sqrt (n : ℝ))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith
