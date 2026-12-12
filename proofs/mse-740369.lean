import OMAStatements.S_mse_740369
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_740369.main := by
  intro A B C h
  obtain ⟨c, hc⟩ := h 0
  obtain ⟨p, hp⟩ := h 1
  obtain ⟨q, hq⟩ := h (-1)
  push_cast at hc hp hq
  refine ⟨⟨p + q - 2 * c, ?_⟩, ⟨p - c, ?_⟩, ⟨c, ?_⟩⟩ <;> push_cast <;> nlinarith [hc, hp, hq]
