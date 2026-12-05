import OMAStatements.S_mo_434832
import Mathlib.FieldTheory.Finite.Basic

-- Credit: @AgenticEdge-CA
theorem OMA.solution : type_of% @OMA.S_mo_434832.main := by
  intro n a
  exact orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_totient a)
