import OMAStatements.S_mse_2221143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2221143.main := by
  intro R _ hcen a b hab
  have he : (b * a) * (b * a) = b * a := by
    rw [mul_assoc, ← mul_assoc a, hab, one_mul]
  have hc := hcen (b * a) he a
  have h1 : a * (b * a) = a := by rw [← mul_assoc, hab, one_mul]
  calc b * a = b * a * (a * b) := by rw [hab, mul_one]
    _ = (b * a * a) * b := by simp only [mul_assoc]
    _ = a * (b * a) * b := by rw [hc]
    _ = a * b := by rw [h1]
    _ = 1 := hab
