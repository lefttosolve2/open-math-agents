import OMAStatements.S_mse_821309
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_821309.main := by
  intro G _ x hx huniq g
  have h1 : orderOf (g * x * g⁻¹) = 2 := by
    rw [← hx]
    have h := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective x
    simpa using h
  have h2 := huniq _ h1
  exact mul_inv_eq_iff_eq_mul.mp h2
