import OMAStatements.S_mse_175561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_175561.main := by
  have hR : (!![1235, 2344, 1234, 1990; 2124, 4123, 1990, 3026; 1230, 1234, 9095, 1230; 1262, 2312, 2324, 3907] : Matrix (Fin 4) (Fin 4) ℝ).det = (((!![1235, 2344, 1234, 1990; 2124, 4123, 1990, 3026; 1230, 1234, 9095, 1230; 1262, 2312, 2324, 3907] : Matrix (Fin 4) (Fin 4) ℤ).det : ℤ) : ℝ) := by
    rw [Int.cast_det]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have h2 : (!![1235, 2344, 1234, 1990; 2124, 4123, 1990, 3026; 1230, 1234, 9095, 1230; 1262, 2312, 2324, 3907] : Matrix (Fin 4) (Fin 4) ℤ).map (fun x : ℤ => (x : ZMod 2)) = 1 := by
    decide
  have hz : (((!![1235, 2344, 1234, 1990; 2124, 4123, 1990, 3026; 1230, 1234, 9095, 1230; 1262, 2312, 2324, 3907] : Matrix (Fin 4) (Fin 4) ℤ).det : ℤ) : ZMod 2) = 1 := by
    rw [Int.cast_det, h2, Matrix.det_one]
  rw [hR]
  intro h
  rw [Int.cast_eq_zero] at h
  rw [h, Int.cast_zero] at hz
  exact zero_ne_one hz
