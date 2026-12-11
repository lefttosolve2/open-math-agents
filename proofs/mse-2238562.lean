import OMAStatements.S_mse_2238562
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2238562.main := by
  intro G _ a b c
  have key : ∀ x y : G, orderOf (y * x) = orderOf (x * y) := by
    intro x y
    have e : y * x = MulAut.conj x⁻¹ (x * y) := by
      simp [MulAut.conj_apply, mul_assoc]
    rw [e]
    exact MulEquiv.orderOf_eq (MulAut.conj x⁻¹) (x * y)
  constructor
  · rw [mul_assoc a b c, key]
  · rw [mul_assoc b c a, key]
