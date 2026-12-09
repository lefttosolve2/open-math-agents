import OMAStatements.S_mse_3986585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3986585.main := by
  intro G _ a b h
  have e : b ^ 3 * a ^ 3 = b⁻¹ * b⁻¹ * (a * b) := by
    rw [h]
    group
  have s1 : SemiconjBy b⁻¹ (b⁻¹ * a) (b ^ 3 * a ^ 3) := by
    unfold SemiconjBy
    rw [e]
    group
  have s2 : SemiconjBy a (b⁻¹ * a)⁻¹ (b * a⁻¹) := by
    unfold SemiconjBy
    group
  rw [← s2.orderOf_eq, orderOf_inv, s1.orderOf_eq]
