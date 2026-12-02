import OMAStatements.S_mse_369533
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_369533.main := by
  intro R _ _ S e he hne h
  have h1 : e * e = e := h e he
  exact mul_left_cancel₀ hne (by rw [mul_one]; exact h1)
