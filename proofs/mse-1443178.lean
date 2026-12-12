import OMAStatements.S_mse_1443178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1443178.main := by
  intro G _ a ha huniq g
  have h1 : orderOf (g * a * g⁻¹) = 2 := by
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact ha
  have h2 := huniq _ h1
  calc g * a = g * a * g⁻¹ * g := by group
    _ = a * g := by rw [h2]
