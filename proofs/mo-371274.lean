import OMAStatements.S_mo_371274

namespace OMA.P_mo_371274

open OMA.S_mo_371274
open Matrix

theorem solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B hB
  apply eq_sub_of_add_eq
  rw [← Matrix.mul_add]
  calc
    ((X + W) * B * (X + W).transpose) * (X + W)
      = (X + W) * (B * ((X + W).transpose * (X + W))) := by simp only [Matrix.mul_assoc]
    _ = (X + W) * (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hB]
    _ = X + W := Matrix.mul_one _


end OMA.P_mo_371274

theorem OMA.solution : type_of% @OMA.S_mo_371274.main :=
  OMA.P_mo_371274.solution
