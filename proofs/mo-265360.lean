import OMAStatements.S_mo_265360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x hq hc hx
  constructor
  · intro h
    have h2 : q ∣ x :=
      hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h)
    exact Nat.eq_zero_of_dvd_of_lt h2 hx
  · rintro rfl
    simp
