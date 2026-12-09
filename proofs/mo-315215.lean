import OMAStatements.S_mo_315215
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W hVW hWV
  constructor
  · intro h
    have e : (V * A * W) * (V * B * W) = V * (A * B) * W := by
      calc (V * A * W) * (V * B * W) = V * A * (W * V) * B * W := by simp only [Matrix.mul_assoc]
        _ = V * (A * B) * W := by rw [hWV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have e' : (V * B * W) * (V * A * W) = V * (B * A) * W := by
      calc (V * B * W) * (V * A * W) = V * B * (W * V) * A * W := by simp only [Matrix.mul_assoc]
        _ = V * (B * A) * W := by rw [hWV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [e, e'] at h
    have k : ∀ X : Matrix (Fin n) (Fin n) ℂ, X = W * (V * X * W) * V := by
      intro X
      calc X = (W * V) * X * (W * V) := by rw [hWV]; simp
        _ = W * (V * X * W) * V := by simp only [Matrix.mul_assoc]
    calc A * B = W * (V * (A * B) * W) * V := k _
      _ = W * (V * (B * A) * W) * V := by rw [h]
      _ = B * A := (k _).symm
  · intro h
    have e : (V * A * W) * (V * B * W) = V * (A * B) * W := by
      calc (V * A * W) * (V * B * W) = V * A * (W * V) * B * W := by simp only [Matrix.mul_assoc]
        _ = V * (A * B) * W := by rw [hWV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have e' : (V * B * W) * (V * A * W) = V * (B * A) * W := by
      calc (V * B * W) * (V * A * W) = V * B * (W * V) * A * W := by simp only [Matrix.mul_assoc]
        _ = V * (B * A) * W := by rw [hWV]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [e, e', h]
