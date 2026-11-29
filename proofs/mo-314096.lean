import OMAStatements.S_mo_314096
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314096.main) := by
  intro hall
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  have hnormal : A.transpose * A = A * A.transpose := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ]
  have hsymmetriczero : A + A.transpose = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.transpose_apply]
  have hpsd : (A + A.transpose).PosSemidef := by
    rw [hsymmetriczero]
    exact Matrix.PosSemidef.zero
  have hP2 : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.mul_apply, Fin.sum_univ_succ]
  have hPt : P.transpose = P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Matrix.transpose_apply]
  have hAP := hall 2 A hnormal hpsd P hP2 hPt
  have hneg := hAP.dotProduct_mulVec_nonneg ![(1 : ℝ), 1]
  norm_num [A, P, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Fin.sum_univ_succ, Matrix.transpose_apply] at hneg
