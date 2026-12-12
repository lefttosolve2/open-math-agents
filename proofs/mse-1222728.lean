import OMAStatements.S_mse_1222728
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1222728.main := by
  intro a b n hn
  clear hn
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨k, l, h⟩ := ih
    refine ⟨k * a + 2 * l * b, k * b + l * a, ?_⟩
    rw [pow_succ, h]
    push_cast
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linear_combination ((l : ℝ) * b) * hs
