import OMAStatements.S_mse_2703000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2703000.main := by
  intro m n A x y b t hx hy
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy, ← add_smul]
  simp
