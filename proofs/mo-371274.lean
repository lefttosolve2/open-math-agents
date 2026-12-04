import OMAStatements.S_mo_371274
import Mathlib

open Matrix

 theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  have hA : (X + W) * B * ((X + W).transpose * (X + W)) = X + W := by
    calc
      (X + W) * B * ((X + W).transpose * (X + W)) =
          (X + W) * (B * ((X + W).transpose * (X + W))) := by
            simp [Matrix.mul_assoc]
      _ = (X + W) * (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [h]
      _ = X + W := by rw [Matrix.mul_one]
  calc
    ((X + W) * B * (X + W).transpose) * X =
        ((X + W) * B * (X + W).transpose) * ((X + W) - W) := by
          congr 1
          abel
    _ = ((X + W) * B * (X + W).transpose) * (X + W) -
        ((X + W) * B * (X + W).transpose) * W := by
          exact Matrix.mul_sub ((X + W) * B * (X + W)ᵀ) (X + W) W
    _ = X + W - ((X + W) * B * (X + W).transpose) * W := by
          have hh : ((X + W) * B * (X + W).transpose) * (X + W) = X + W := by
            simpa [Matrix.mul_assoc] using hA
          rw [hh]
