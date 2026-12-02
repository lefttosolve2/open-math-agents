import OMAStatements.S_mse_4256538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4256538.main := by
  intro f g hg x hx
  have h := hg x
  rw [hx] at h
  rw [h, hx]
