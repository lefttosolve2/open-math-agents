import OMAStatements.S_mse_2518804
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2518804.main := by
  intro k l hk hkl
  induction l, hkl using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have key : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hm0.ne' (by positivity), div_le_div_iff₀ (by positivity) (mul_pos hm0 (by positivity))]
      nlinarith
    linarith
