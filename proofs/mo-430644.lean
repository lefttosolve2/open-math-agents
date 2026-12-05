import OMAStatements.S_mo_430644
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  let left : Matrix (Fin 3) (Fin 3) R := Matrix.of fun i => ![a i, c i, 0]
  let right : Matrix (Fin 3) (Fin 3) R := Matrix.of (![b, d, 0])
  have factorization :
      Matrix.of (fun i j : Fin 3 => a i * b j + c i * d j) = left * right := by
    ext i j
    simp [left, right, Matrix.mul_apply, Fin.sum_univ_succ]
  have right_det : right.det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 2 (fun _ => rfl)
  rw [factorization, Matrix.det_mul, right_det, mul_zero]
