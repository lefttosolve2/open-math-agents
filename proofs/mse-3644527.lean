import OMAStatements.S_mse_3644527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3644527.main := by
  intro f h1 h2 x
  have a := h2 0 0
  rw [add_zero] at a
  have b := h1 0
  have c := h2 x (-x)
  have e : x + -x = 0 := by ring
  rw [e] at c
  have d := h1 (-x)
  have g := h1 x
  linarith
