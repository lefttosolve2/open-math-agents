import OMAStatements.S_mse_2463164
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2463164.main := by
  intro a b c d h
  have hI := h Complex.I
  have hJ := h (-Complex.I)
  have hj : Complex.I ^ 2 = -1 := Complex.I_sq
  have e : ∀ r : ℂ, r ^ 2 + 1 = (Complex.I - r) * (-Complex.I - r) := fun r => by
    linear_combination hj
  have key : ((Complex.I - a) * (Complex.I - b) * (Complex.I - c) * (Complex.I - d)) *
      ((-Complex.I - a) * (-Complex.I - b) * (-Complex.I - c) * (-Complex.I - d)) = 58 := by
    rw [← hI, ← hJ]
    linear_combination (Complex.I ^ 6 - 3 * Complex.I ^ 4 - 6 * Complex.I ^ 2 - 9) * hj
  rw [e a, e b, e c, e d]
  linear_combination key
