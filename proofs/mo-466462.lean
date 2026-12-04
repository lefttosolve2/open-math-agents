import OMAStatements.S_mo_466462
import Mathlib

-- Chebyshev-type bound on the primorial: Mathlib's primorial_le_four_pow.

theorem OMA.solution : type_of% @OMA.S_mo_466462.main := by
  intro n
  exact primorial_le_four_pow n
