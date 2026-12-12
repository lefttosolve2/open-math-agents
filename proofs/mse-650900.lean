import OMAStatements.S_mse_650900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_650900.main := by
  have key : ∀ x : ℝ, 0 < x → x < 5 → 1 / (11 + x ^ 2) ≤ (7 - x) / 72 := by
    intro x hx hx5
    have hp : (0 : ℝ) < 11 + x ^ 2 := by positivity
    rw [div_le_div_iff₀ hp (by norm_num)]
    nlinarith [mul_nonneg (sq_nonneg (x - 1)) (sub_nonneg.2 hx5.le)]
  intro a b c d ha hb hc hd hs
  have h1 := key a ha (by linarith)
  have h2 := key b hb (by linarith)
  have h3 := key c hc (by linarith)
  have h4 := key d hd (by linarith)
  linarith
