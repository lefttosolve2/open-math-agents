import OMAStatements.S_oeis_a002294
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002294.main) := by
  intro h
  have h0 := h 2
  revert h0
  decide
