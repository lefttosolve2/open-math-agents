import OMAStatements.S_mse_1392057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1392057.main := by
  intro R _ e he huniq a
  have h1 : ∀ b, (e + a * e - a) * b = b := by
    intro b
    rw [sub_mul, add_mul, he, mul_assoc, he]
    abel
  have h2 := huniq _ h1
  calc a * e = (e + a * e - a) - e + a := by abel
    _ = e - e + a := by rw [h2]
    _ = a := by abel
