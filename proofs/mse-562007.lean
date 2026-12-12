import OMAStatements.S_mse_562007
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_562007.main := by
  intro h
  have hu := h !![-1, 0; 0, 0] (by
      intro e
      have := congrFun (congrFun e 0) 0
      simp at this) (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  simp [Matrix.det_fin_two] at hu
