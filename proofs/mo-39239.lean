import OMAStatements.S_mo_39239
import Mathlib

/-! Fermat's theorem for exponent 4 (Mathlib's `fermatLastTheoremFour`, by infinite descent). -/

theorem OMA.solution : type_of% @OMA.S_mo_39239.main := by
  intro x y z hx hy hz
  exact fermatLastTheoremFour x y z (by omega) (by omega) (by omega)
