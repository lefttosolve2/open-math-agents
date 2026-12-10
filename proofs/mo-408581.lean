import OMAStatements.S_mo_408581
import Mathlib

open OMA.S_mo_408581 in
theorem OMA.solution : type_of% @OMA.S_mo_408581.main := by
  intro k x h1 h2 h3
  interval_cases k <;> interval_cases x <;> decide +kernel
