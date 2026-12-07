import FormalConjectures.OEIS.«183129»

/-! The logarithm has constant coefficient zero, so its fifth and higher
powers make no contribution in degree four. The four remaining
contributions are 1475/4, 107/24, 3/4, and 1/24. -/

open PowerSeries OeisA183129

theorem OMA.solution : type_of% @OeisA183129.a_4 := by
  erw [a, coeff_subst' ⟨1, rfl⟩, finsum_eq_sum_of_support_subset _ (s := {0, 1, 2, 3, 4}) ?_]
  · simp [pow_succ, coeff_mul, hannaLog]
    decide +kernel
  · intro d h
    contrapose! h
    simp [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 rfl : X ∣ hannaLog _) d) 4 (by simp at h; omega)]
