import OMAStatements.S_mse_499646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_499646.main := by
  intro n
  induction n with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
