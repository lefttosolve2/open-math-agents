import OMAStatements.S_mse_1923437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1923437.main := by
  intro S f hS hf x hx
  have h2x := hS x hx x hx
  obtain ⟨a1, a2⟩ := hf x hx x hx
  obtain ⟨b1, b2⟩ := hf (x + x) h2x (x + x) h2x
  have e1 : f x * f x = f x + f x := by rw [a1, a2]
  have e2 : f (x + x) * f (x + x) = f (x + x) + f (x + x) := by rw [b1, b2]
  rw [← a2] at e2
  nlinarith [e1, e2]
