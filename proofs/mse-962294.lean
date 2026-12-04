import OMAStatements.S_mse_962294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_962294.main := by
  have key : ∀ k : ℕ, (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) ^ k = !![1, 0; -(k : ℝ), 1] := by
    intro k
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.mul_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
  constructor
  · rw [key 2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · rw [key 50]
    norm_num
