import OMAStatements.S_mse_3181993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3181993.main := by
  intro x
  constructor
  · intro h
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    nlinarith [mul_pos (show (0 : ℝ) < x + 1 / 2 by linarith) (show (0 : ℝ) < 4 - x by linarith)]
