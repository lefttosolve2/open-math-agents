import OMAStatements.S_mse_1913873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1913873.main := by
  intro a b c d e ha hb hc hd he
  have t : ∀ x y : ℝ, 1 < y → 4 * x - 4 * (y - 1) ≤ x ^ 2 / (y - 1) := by
    intro x y hy
    rw [le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (x - 2 * (y - 1))]
  have t1 := t a b hb
  have t2 := t b c hc
  have t3 := t d e he
  have t4 := t c a ha
  have t5 := t e d hd
  linarith
