import OMAStatements.S_mse_261617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_261617.main := by
  intro A hA
  subst hA
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
  · norm_num [Matrix.det_fin_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.vecMulVec_apply, Matrix.one_apply]
  · rw [Matrix.trace_fin_three_of, Real.cos_pi]
    norm_num
