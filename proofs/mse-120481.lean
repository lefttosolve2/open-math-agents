import OMAStatements.S_mse_120481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_120481.main := by
  intro a b c ha hb hc
  have hS : 0 < a + b + c + 1 := by linarith
  have t1 : a / (a + b + c + 1) ≤ a / (a + 1) := by
    rw [div_le_div_iff₀ hS (by linarith)]
    nlinarith [mul_pos ha hb, mul_pos ha hc]
  have t2 : b / (a + b + c + 1) ≤ b / (b + 1) := by
    rw [div_le_div_iff₀ hS (by linarith)]
    nlinarith [mul_pos hb ha, mul_pos hb hc]
  have t3 : c / (a + b + c + 1) ≤ c / (c + 1) := by
    rw [div_le_div_iff₀ hS (by linarith)]
    nlinarith [mul_pos hc ha, mul_pos hc hb]
  have e : a / (a + b + c + 1) + b / (a + b + c + 1) + c / (a + b + c + 1) + 1 / (a + b + c + 1) = 1 := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_self hS.ne'
  linarith
