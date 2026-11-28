import OMAStatements.S_oeis_a254835
import Mathlib

/-!
The statement as formalized fails at the instance n = 23.
The file instantiates the statement there and the kernel evaluates the closed proposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a254835.main) := by
  intro h
  have h' := h.1 23
  revert h'
  decide +kernel
