import OMAStatements.S_mse_509380
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_509380.main := by
  intro m n A B b x y hBA hx hy
  calc x = Matrix.mulVec (B * A) x := by rw [hBA, Matrix.one_mulVec]
    _ = Matrix.mulVec B b := by rw [← Matrix.mulVec_mulVec, hx]
    _ = Matrix.mulVec (B * A) y := by rw [← Matrix.mulVec_mulVec, hy]
    _ = y := by rw [hBA, Matrix.one_mulVec]
