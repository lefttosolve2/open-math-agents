import OMAStatements.S_mse_530197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_530197.main := by
  intro a b ha
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  have h3 : a ∣ 1 := (dvd_add_right h1).mp h2
  have := Int.le_of_dvd one_pos h3
  linarith
