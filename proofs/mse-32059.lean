import OMAStatements.S_mse_32059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_32059.main := by
  have key : ∀ n : ℕ, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ n = !![1, (n : ℤ); 0, 1] := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Matrix.one_fin_two]
      simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  intro n hn h
  rw [key] at h
  have h01 := congrFun (congrFun h 0) 1
  simp at h01 <;> omega
