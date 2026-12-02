import OMAStatements.S_mo_265360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265360.main := by
  intro q a x hq hc hx
  constructor
  · intro h
    have h1 : q ∣ a * x := Nat.dvd_of_mod_eq_zero h
    have h2 : q ∣ x := (Nat.Coprime.symm hc).dvd_of_dvd_mul_left h1
    rcases h2 with ⟨c, rfl⟩
    rcases c with _ | c
    · simp
    · exfalso
      have : q * 1 ≤ q * (c + 1) := Nat.mul_le_mul_left q (by omega)
      omega
  · rintro rfl
    simp
