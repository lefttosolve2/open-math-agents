import OMAStatements.S_mse_373169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_373169.main := by
  intro a b h
  obtain ⟨x, hx, h1, h2⟩ := exists_irrational_btwn h
  exact ⟨x, ⟨h1.le, h2.le⟩, hx⟩
