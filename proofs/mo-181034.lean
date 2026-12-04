import OMAStatements.S_mo_181034
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M hfin hH g
  have h1 : orderOf g ≤ M := by
    have h2 := hH (Subgroup.zpowers g) (hfin g).finite_zpowers
    rwa [Nat.card_zpowers] at h2
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial (hfin g).orderOf_pos h1)
