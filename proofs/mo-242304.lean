import OMAStatements.S_mo_242304
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := by
  intro m n M hr hc
  constructor
  · simpa using Fintype.card_le_of_injective M hr
  · simpa using Fintype.card_le_of_injective (fun j i => M i j) hc