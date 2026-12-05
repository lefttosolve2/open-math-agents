import OMAStatements.S_mo_157536
import Mathlib

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_157536.main := by
  intro E I _ _ W x v hx hv
  constructor
  · intro t i
    aesop
  · intro t
    convert (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v) using 1 <;> simp
    aesop
