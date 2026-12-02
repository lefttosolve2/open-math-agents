import OMAStatements.S_mse_2671667
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2671667.main := by
  intro G _ h a b
  have inv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (h x)
  calc a * b = (a * b)⁻¹ := (inv _).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [inv a, inv b]
