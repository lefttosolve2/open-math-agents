import OMAStatements.S_mse_1856052
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1856052.main := by
  intro f b c hf h
  have g : ∀ x : ℝ, (x ^ 2 + b * x + c) * ((b - 784) * x + (c + b - 438)) = 0 := by
    intro x
    have := h x
    rw [hf (f x + x), hf x] at this
    linear_combination this
  have h0 := g 0
  have h1 := g 1
  have hm := g (-1)
  have h2 := g 2
  have hL : b - 784 = 0 := by linear_combination (h2 - 3 * h1 + 3 * h0 - hm) / 6
  have hE : c + b - 438 = 0 := by linear_combination (h1 - 2 * h0 + hm) / 2 - b * hL
  rw [hf]
  linear_combination 2 * hL + hE
