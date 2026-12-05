import OMAStatements.S_mo_423566
import Mathlib

/-!
A finite computation over the 16 matrices of size 2 over ZMod 2: exactly 6 are
invertible, so 10 have zero determinant. Checked by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423566.main := by
  decide +kernel
