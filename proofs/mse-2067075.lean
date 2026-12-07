import OMAStatements.S_mse_2067075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2067075.main := by
  intro x n hx
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  rw [eq_div_iff h1]
  induction n with
  | zero =>
    simp only [Finset.prod_range_one, pow_zero, pow_one, zero_add]
    ring
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, pow_succ 2 (m + 1), pow_mul]
    ring
