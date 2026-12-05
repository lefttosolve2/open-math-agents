import OMAStatements.S_mo_457010
import Mathlib

/-!
`ZMod 5` is finite and has decidable equality, so the identity is checked for all five values
of `x` by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457010.main := by
  decide
