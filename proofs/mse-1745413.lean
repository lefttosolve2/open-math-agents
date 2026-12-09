import OMAStatements.S_mse_1745413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1745413.main := by
  intro a b c ha hb hc
  have k : ∀ x y : ℝ, 0 < x → 0 < y → x * y / (x + y) ≤ (x + y) / 4 := by
    intro x y hx hy
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [sq_nonneg (x - y)]
  have h1 := k b c hb hc
  have h2 := k a c ha hc
  have h3 := k a b ha hb
  linarith
