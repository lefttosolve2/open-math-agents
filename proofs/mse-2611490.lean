import OMAStatements.S_mse_2611490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2611490.main := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), hc]
    exact ⟨c + 4 * 7 ^ (4 * n + 1), by ring⟩
