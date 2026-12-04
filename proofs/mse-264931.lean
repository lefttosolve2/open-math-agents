import OMAStatements.S_mse_264931
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_264931.main := by
  intro a b c ha hb hc
  have key : ∀ x y : ℝ, 0 < x → 0 < y → (3 * x - y) / 4 ≤ x ^ 2 / (x + y) := by
    intro x y hx hy
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (x - y)]
  linarith [key a b ha hb, key b c hb hc, key c a hc ha]
