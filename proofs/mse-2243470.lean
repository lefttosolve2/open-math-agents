import OMAStatements.S_mse_2243470
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2243470.main := by
  intro n A h
  have h1 : (1 + A) * (1 - A) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, ← sq, h]
    abel
  have h2 : (1 - A) * (1 + A) = 1 := mul_eq_one_comm.mp h1
  exact ⟨⟨⟨1 + A, 1 - A, h1, h2⟩, rfl⟩, Matrix.inv_eq_right_inv h1⟩
