import OMAStatements.S_mo_312627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312627.main := by
  intro K _ I x
  constructor
  · intro h
    have h2 : Ideal.Quotient.mk I (Polynomial.X ^ 2) = 0 := by
      rw [map_pow]; exact h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
    have h3 := (pow_dvd_pow_iff (Polynomial.X_ne_zero (R := K)) Polynomial.not_isUnit_X).1 h2
    omega
  · have h1 : x * x ^ 2 = Ideal.Quotient.mk I (Polynomial.X ^ 3) := by
      rw [map_pow]; ring
    rw [h1, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
