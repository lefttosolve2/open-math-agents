import OMAStatements.S_mo_198947

theorem OMA.solution : type_of% @OMA.S_mo_198947.main := by
  intro F _
  refine ⟨PowerSeries.X_prime, fun p hp => ?_⟩
  have hconst : PowerSeries.constantCoeff p = 0 := by
    by_contra hne
    have hu : IsUnit p := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne)
    exact hp.not_unit hu
  have hdvd : PowerSeries.X ∣ p := PowerSeries.X_dvd_iff.mpr hconst
  obtain ⟨q, hq⟩ := hdvd
  have hunit : IsUnit q := by
    rcases hp.irreducible.isUnit_or_isUnit hq with hXu | hqu
    · exact (PowerSeries.X_prime.not_unit hXu).elim
    · exact hqu
  obtain ⟨u, rfl⟩ := hunit
  exact ⟨u⁻¹, by rw [hq, mul_assoc, Units.mul_inv, mul_one]⟩
