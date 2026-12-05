import OMAStatements.S_mo_467091
import Mathlib

/-!
A finite computation: among the 27 maps Fin 3 → Fin 3, the six injective ones have
1, 2, 2, 1 of them with 0, 1, 2, 3 inversions. The kernel checks all cases.
-/

theorem OMA.solution : type_of% @OMA.S_mo_467091.main := by
  decide +kernel
