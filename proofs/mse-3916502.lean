import OMAStatements.S_mse_3916502
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3916502.main := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hx : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have key : (1 : ℚ) / ((m : ℚ) + 1) ^ 2 + 1 / ((m : ℚ) + 1) ≤ 1 / m := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hx]
      nlinarith
    push_cast
    linarith
