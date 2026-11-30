import FormalConjectures.OEIS.«158110»

/-! Simplifies the existing coefficient calculation for OEIS A158110. -/

open OeisA158110 PowerSeries

theorem OMA.solution : type_of% @OeisA158110.a_1 := by
  rw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_single _ 1] <;>
    simp_all [coeff_one_pow, logSeries, zero_pow_eq]
  omega
