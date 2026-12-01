import OMAStatements.S_mo_265360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x _ h hx
  constructor
  · intro hm
    have hd : q ∣ x := h.symm.dvd_mul_left.mp (Nat.dvd_of_mod_eq_zero hm)
    simpa only [Nat.mod_eq_of_lt hx] using Nat.mod_eq_zero_of_dvd hd
  · rintro rfl
    simp
