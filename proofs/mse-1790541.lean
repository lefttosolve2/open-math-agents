import OMAStatements.S_mse_1790541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1790541.main := by
  intro a b c ha hb hc hs
  have key : ∀ t : ℝ, 0 < t → t < 1 → 9 / 8 * (3 * t - 1) ≤ 1 / (1 - t) - 2 / (1 + t) := by
    intro t h0 h1
    have h1' : 0 < 1 - t := by linarith
    have h2' : 0 < 1 + t := by linarith
    rw [div_sub_div _ _ h1'.ne' h2'.ne', le_div_iff₀ (mul_pos h1' h2')]
    nlinarith [mul_nonneg (sq_nonneg (3 * t - 1)) (le_of_lt (show 0 < 3 * t + 1 by linarith))]
  have ka := key a ha (by linarith)
  have kb := key b hb (by linarith)
  have kc := key c hc (by linarith)
  linarith
