import OMAStatements.S_mse_1823943
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1823943.main := by
  intro n k A B h x y hxy
  apply h
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
