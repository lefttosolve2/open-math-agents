import OMAStatements.S_mse_222934
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_222934.main := by
  intro a b c ha hb hc
  have t : ∀ x y : ℝ, 0 < x → 0 < y → (5 * x ^ 2 - y ^ 2) / 8 ≤ x ^ 3 / (x + y) := by
    intro x y hx hy
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg (x - y)) (by linarith : (0 : ℝ) ≤ 3 * x + y)]
  have h1 := t a b ha hb
  have h2 := t b c hb hc
  have h3 := t c a hc ha
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
