import OMAStatements.S_mse_956595
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_956595.main := by
  intro G _ _ _ h
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  obtain ⟨x, hx⟩ := h g (Fintype.card G) Fintype.card_pos
  rw [card_nsmul_eq_zero] at hx
  exact hg hx.symm
