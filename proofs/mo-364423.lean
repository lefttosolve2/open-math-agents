import OMAStatements.S_mo_364423
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A h x y
  calc
    dotProduct (A.mulVec x) (A.mulVec y)
        = dotProduct (A.mulVec y) (A.mulVec x) := by
          rw [dotProduct_comm]
      _ = dotProduct x (A.transpose.mulVec (A.mulVec y)) := by
          rw [dotProduct_transpose_mulVec]
      _ = dotProduct x ((A.transpose * A).mulVec y) := by
          rw [mulVec_mulVec]
      _ = dotProduct x ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec y) := by
          rw [h]
      _ = dotProduct x y := by
          rw [one_mulVec]
