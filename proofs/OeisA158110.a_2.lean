import FormalConjectures.OEIS.«158110»

/-! The quadratic coefficient of the substituted exponential series is 130. -/

open PowerSeries OeisA158110

theorem OMA.solution : type_of% @OeisA158110.a_2 := by
  rw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0, 1, 2})]
  · norm_num [sq, coeff_mul, logSeries]
    decide +kernel
  · intro d
    contrapose!
    intro h
    simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 rfl : X ∣ logSeries 2 3) d) 2 (by grind)]
