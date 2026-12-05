import OMAStatements.S_mse_1908774
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1908774.main := by
  intro a b c ha hb hc
  have key : ∀ x y : ℝ, 0 < x → 0 < y → 2 / (x + y) ≤ (1 / x + 1 / y) / 2 := by
    intro x y hx hy
    have e : (1 / x + 1 / y) / 2 - 2 / (x + y) = (x - y) ^ 2 / (2 * x * y * (x + y)) := by
      first | (field_simp; ring) | field_simp
    have : 0 ≤ (x - y) ^ 2 / (2 * x * y * (x + y)) := by positivity
    linarith
  linarith [key b c hb hc, key c a hc ha, key a b ha hb]
