import OMAStatements.S_mse_424367
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_424367.main := by
  intro a b c ha hb hc h1 h2 h3
  have hS : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hS]
    nlinarith [mul_pos ha (show 0 < b + c - a by linarith), mul_pos hb (show 0 < c + a - b by linarith),
      mul_pos hc (show 0 < a + b - c by linarith)]
  · rw [div_le_one hS]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
