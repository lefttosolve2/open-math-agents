import OMAStatements.S_oeis_a212958
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a212958.main) := by
  intro h
  have h2 := (h 2 le_rfl).2
  revert h2
  decide +kernel
