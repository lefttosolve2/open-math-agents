import OMAStatements.S_mse_2397794
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2397794.main := by
  intro h
  have hB : IsUnit (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, isUnit_iff_ne_zero]
    norm_num
  have hABA : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] * !![1, 0; 0, 0] = 0 := by
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 := h 2 !![1, 0; 0, 0] !![0, 1; 1, 0] hB hABA
  rw [sq, Matrix.mul_fin_two] at h1
  have h2 := congrFun (congrFun h1 0) 0
  simp at h2
