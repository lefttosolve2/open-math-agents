import OMAStatements.S_mse_2344577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2344577.main := by
  intro x h
  rw [abs_lt] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · nlinarith [sq_nonneg (x - 2)]
  · nlinarith [mul_pos (show (0 : ℝ) < x by linarith) (show (0 : ℝ) < 2 - x by linarith)]
