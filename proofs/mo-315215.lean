import OMAStatements.S_mo_315215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W h1 h2
  have e1 : (V * A * W) * (V * B * W) = V * (A * B) * W := by
    calc (V * A * W) * (V * B * W) = V * A * (W * V) * B * W := by simp only [mul_assoc]
      _ = V * (A * B) * W := by rw [h2]; simp only [mul_one, mul_assoc]
  have e2 : (V * B * W) * (V * A * W) = V * (B * A) * W := by
    calc (V * B * W) * (V * A * W) = V * B * (W * V) * A * W := by simp only [mul_assoc]
      _ = V * (B * A) * W := by rw [h2]; simp only [mul_one, mul_assoc]
  rw [e1, e2]
  constructor
  · intro h
    calc A * B = (W * V) * (A * B) * (W * V) := by rw [h2, one_mul, mul_one]
      _ = W * (V * (A * B) * W) * V := by simp only [mul_assoc]
      _ = W * (V * (B * A) * W) * V := by rw [h]
      _ = (W * V) * (B * A) * (W * V) := by simp only [mul_assoc]
      _ = B * A := by rw [h2, one_mul, mul_one]
  · intro h
    rw [h]
