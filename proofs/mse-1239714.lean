import OMAStatements.S_mse_1239714
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1239714.main := by
  constructor
  · intro A hA hN
    have h00 : A 0 1 * A 0 1 = A 1 0 * A 1 0 := by
      have h := congrFun (congrFun hN 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h
      linarith
    have hb : A 0 1 = A 1 0 := by
      have h1 := hA 0 1
      have h2 := hA 1 0
      nlinarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, hb]
  · intro h
    have hP := h (!![0, 1, 0; 0, 0, 1; 1, 0, 0]) (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp) (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    have h01 := congrFun (congrFun hP 0) 1
    simp at h01
