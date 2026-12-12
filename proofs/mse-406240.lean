import OMAStatements.S_mse_406240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_406240.main := by
  intro n A h
  have h1 : (1 - A) * (1 + A + A ^ 2) = 1 := by
    have e : (1 - A) * (1 + A + A ^ 2) = 1 - A ^ 3 := by noncomm_ring
    rw [e, h, sub_zero]
  have h2 : (1 + A + A ^ 2) * (1 - A) = 1 := by
    have e : (1 + A + A ^ 2) * (1 - A) = 1 - A ^ 3 := by noncomm_ring
    rw [e, h, sub_zero]
  exact ⟨⟨⟨_, _, h1, h2⟩, rfl⟩, Matrix.inv_eq_right_inv h1⟩
