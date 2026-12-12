import OMAStatements.S_mse_3604289
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3604289.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 * (m + 1) ^ 3 ≤ 6 * m ^ 3 := by nlinarith [hm, mul_le_mul hm hm (by norm_num) (by omega)]
    rw [pow_succ]
    nlinarith [ih, h1]
