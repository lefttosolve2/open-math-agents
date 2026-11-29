import OMAStatements.S_mo_85966
import Mathlib

open OMA.S_mo_85966

theorem OMA.solution : type_of% @OMA.S_mo_85966.main := by
  intro p _ f x n hunit hdvd
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f x (-(f.eval x * ↑(hunit.unit⁻¹)))
  rw [sub_eq_add_neg, hk]
  have hu : f.derivative.eval x * ↑(hunit.unit⁻¹) = 1 := by
    have := hunit.unit.mul_inv
    simpa using this
  have e : f.eval x + f.derivative.eval x * -(f.eval x * ↑(hunit.unit⁻¹)) = 0 := by
    have : f.derivative.eval x * -(f.eval x * ↑(hunit.unit⁻¹)) =
        -(f.eval x * (f.derivative.eval x * ↑(hunit.unit⁻¹))) := by ring
    rw [this, hu]; ring
  rw [e, zero_add]
  apply Dvd.dvd.mul_left
  rw [pow_mul', neg_pow, mul_pow]
  apply Dvd.dvd.mul_left
  apply Dvd.dvd.mul_right
  exact pow_dvd_pow_of_dvd hdvd 2
