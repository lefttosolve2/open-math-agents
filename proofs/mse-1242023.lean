import OMAStatements.S_mse_1242023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1242023.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
    push_cast
    rw [show ((m : ℚ) + 1 - 1) = m by ring]
    have h1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : (m : ℚ) + 1 ≠ 0 := by positivity
    rw [div_add_div _ _ h1 (mul_ne_zero h1 h2), div_eq_div_iff (mul_ne_zero h1 (mul_ne_zero h1 h2)) h2]
    ring
