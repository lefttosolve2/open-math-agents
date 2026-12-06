import OMAStatements.S_mse_1825825
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1825825.main := by
  intro q n hq
  have hq' : (1 - q) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hq))
  rw [eq_div_iff hq']
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    ring
