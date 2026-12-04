import OMAStatements.S_mo_337202
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  nlinarith [sq_nonneg (a * d - b * c)]
