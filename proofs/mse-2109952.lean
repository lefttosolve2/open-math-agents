import OMAStatements.S_mse_2109952
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2109952.main := by
  intro m n A x y hx hy
  have h : dotProduct x x = 0 := by
    calc dotProduct x x = dotProduct (Matrix.vecMul y A) x := by
          nth_rewrite 1 [hy]
          rw [Matrix.mulVec_transpose]
      _ = dotProduct y (A.mulVec x) := (Matrix.dotProduct_mulVec y A x).symm
      _ = 0 := by rw [hx, dotProduct_zero]
  exact dotProduct_self_eq_zero.mp h
