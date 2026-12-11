import OMAStatements.S_mse_900315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_900315.main := by
  intro a b c
  by_contra h
  push_neg at h
  obtain ⟨h1, h2, h3⟩ := h
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
