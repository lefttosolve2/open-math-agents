import OMAStatements.S_mse_710452
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_710452.main := by
  intro n
  induction n with
  | zero => simp [Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    have e2 : (m + 1 + 1).choose 2 = (m + 1).choose 1 + (m + 1).choose 2 := Nat.choose_succ_succ (m + 1) 1
    have e3 : (m + 1 + 1).choose 3 = (m + 1).choose 2 + (m + 1).choose 3 := Nat.choose_succ_succ (m + 1) 2
    have hc : (m + 1) * m = (m + 1).choose 2 * 2 := by
      have := Nat.add_one_mul_choose_eq m 1
      simpa using this
    rw [Finset.sum_Icc_succ_top (by omega), ih, e2, e3, Nat.choose_one_right]
    nlinarith [hc]
