import OMAStatements.S_mo_39239
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_39239.main := by
  intro x y z hx hy hz
  exact fermatLastTheoremFour x y z (by omega) (by omega) (by omega)
