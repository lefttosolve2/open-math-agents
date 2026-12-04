import OMAStatements.S_mo_219262
import Mathlib

open MeasureTheory CategoryTheory Matrix Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have h1 : ∀ k, ζ ^ (d * k) = (ζ ^ d) ^ k := fun k => pow_mul ζ d k
  simp_rw [h1]
  have h2 : (ζ ^ d) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  have h3 : ζ ^ d - 1 ≠ 0 := sub_ne_zero.mpr hd
  rw [geom_sum_eq hd, h2, sub_self, zero_div]
