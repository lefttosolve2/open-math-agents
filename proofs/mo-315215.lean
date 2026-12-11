import OMAStatements.S_mo_315215
import Mathlib

/-!
# Simultaneous similarity preserves commutation (MathOverflow 315215)

Uses `V * W = 1` and `W * V = 1` to rewrite `(V * A * W) * (V * B * W) = V * (A * B) * W`
and cancels `V` on the left and `W` on the right via multiplication by `W` and `V`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W hVW hWV
  have h1 : (V * A * W) * (V * B * W) = V * (A * B) * W := by
    calc (V * A * W) * (V * B * W)
        = V * A * (W * V) * B * W := by simp only [Matrix.mul_assoc]
      _ = V * (A * B) * W := by rw [hWV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (V * B * W) * (V * A * W) = V * (B * A) * W := by
    calc (V * B * W) * (V * A * W)
        = V * B * (W * V) * A * W := by simp only [Matrix.mul_assoc]
      _ = V * (B * A) * W := by rw [hWV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, h2]
  constructor
  · intro h
    have h' := congrArg (fun M => W * M * V) h
    calc A * B = (W * V) * (A * B) * (W * V) := by rw [hWV, Matrix.one_mul, Matrix.mul_one]
      _ = W * (V * (A * B) * W) * V := by simp only [Matrix.mul_assoc]
      _ = W * (V * (B * A) * W) * V := h'
      _ = (W * V) * (B * A) * (W * V) := by simp only [Matrix.mul_assoc]
      _ = B * A := by rw [hWV, Matrix.one_mul, Matrix.mul_one]
  · intro h
    rw [h]
