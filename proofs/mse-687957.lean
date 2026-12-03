import OMAStatements.S_mse_687957
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_687957.main := by
  intro n
  induction n with
  | zero => simp [Nat.fib_two]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring
