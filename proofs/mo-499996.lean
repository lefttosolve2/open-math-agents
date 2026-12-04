import OMAStatements.S_mo_499996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499996.main := by
  intro p _ F _ _ a b
  rw [map_add, Derivation.leibniz_pow]
  have hp : (p : F) = 0 := CharP.cast_eq_zero F p
  have : p • (a ^ (p - 1) • KaehlerDifferential.D ℤ F a) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul F, hp, zero_smul]
  rw [this, add_zero]
