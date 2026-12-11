import OMAStatements.S_mse_2195047
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2195047.main := by
  intro a b ha hx k
  obtain ⟨x0, hx0⟩ := hx
  have haa : dotProduct a a ≠ 0 := fun h => ha (dotProduct_self_eq_zero.mp h)
  have hba : dotProduct b a = 0 := by
    rw [← hx0, dotProduct_comm]
    exact dot_self_cross a x0
  rw [map_add, map_smul, map_smul, cross_self, smul_zero, add_zero, cross_cross_eq_smul_sub_smul', hba, zero_smul, sub_zero, smul_smul, one_div, inv_mul_cancel₀ haa, one_smul]
