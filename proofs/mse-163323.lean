import OMAStatements.S_mse_163323
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_163323.main := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, pow_succ, mul_two, Finset.sum_range_add, mul_add, mul_one, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
