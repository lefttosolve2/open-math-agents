import OMAStatements.S_mse_3636462
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3636462.main := by
  intro a b c ha hb hc
  have t : ∀ x y : ℝ, 0 < x → 0 < y → 2 * x ^ 2 - x * y ≤ x ^ 3 / y := by
    intro x y hx hy
    rw [le_div_iff₀ hy]
    nlinarith [mul_nonneg hx.le (sq_nonneg (x - y))]
  have h1 := t a b ha hb
  have h2 := t b c hb hc
  have h3 := t c a hc ha
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
