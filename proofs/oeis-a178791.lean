import OMAStatements.S_oeis_a178791
import Mathlib

/-!
The statement as formalized fails at the instance p = 5.
The file instantiates the statement there and the kernel evaluates the closed proposition.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178791.main) := by
  intro h
  have h' := h.2.1 5
  revert h'
  decide +kernel
