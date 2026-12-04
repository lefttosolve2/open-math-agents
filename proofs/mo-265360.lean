import OMAStatements.S_mo_265360
import Mathlib

-- If q divides a*x with a coprime to q then q divides x, and x < q forces x = 0.

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x hq hc hx
  constructor
  · intro h
    have h1 : q ∣ a * x := Nat.dvd_of_mod_eq_zero h
    have h2 : q ∣ x := (Nat.Coprime.symm hc).dvd_of_dvd_mul_left h1
    exact Nat.eq_zero_of_dvd_of_lt h2 hx
  · rintro rfl
    simp
