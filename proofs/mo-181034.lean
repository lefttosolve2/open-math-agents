import OMAStatements.S_mo_181034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hfin hbound g
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply Nat.dvd_factorial (hfin g).orderOf_pos
  rw [← Nat.card_zpowers]
  exact hbound _ (hfin g).finite_zpowers
