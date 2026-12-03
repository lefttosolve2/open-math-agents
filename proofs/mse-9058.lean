import OMAStatements.S_mse_9058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_9058.main := by
  intro a b h
  have h0 := h 0
  have h1 := h 1
  have hb : b ^ 2 = 144 := by nlinarith
  have ha : a = 2 * b := by nlinarith
  have hf : (b - 12) * (b + 12) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h2 | h2
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith
