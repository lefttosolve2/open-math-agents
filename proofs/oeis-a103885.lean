import OMAStatements.S_oeis_a103885

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a103885.main := by
  intro G hG n hn1 hn4
  obtain ⟨h0, h1, h2, h3, h4⟩ := hG
  have hc : PowerSeries.constantCoeff G ≠ 0 := by rw [h0]; norm_num
  have hGH : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G hc
  have g0 : PowerSeries.coeff 0 G = 1 := by simpa using h0
  have e0 : PowerSeries.coeff 0 G⁻¹ = 1 := by
    have := congrArg (PowerSeries.coeff 0) hGH
    simpa [PowerSeries.coeff_mul, g0] using this
  have e1 : PowerSeries.coeff 1 G⁻¹ = -2 := by
    have := congrArg (PowerSeries.coeff 1) hGH
    simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, g0, h1, e0] at this
    linarith
  have e2 : PowerSeries.coeff 2 G⁻¹ = -10 := by
    have := congrArg (PowerSeries.coeff 2) hGH
    simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, g0, h1, h2, e0, e1] at this
    linarith
  have e3 : PowerSeries.coeff 3 G⁻¹ = -86 := by
    have := congrArg (PowerSeries.coeff 3) hGH
    simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, g0, h1, h2, h3, e0, e1, e2] at this
    linarith
  have e4 : PowerSeries.coeff 4 G⁻¹ = -902 := by
    have := congrArg (PowerSeries.coeff 4) hGH
    simp [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, g0, h1, h2, h3, h4, e0, e1, e2, e3] at this
    linarith
  interval_cases n <;>
    norm_num [OMA.S_oeis_a103885.a, pow_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.choose, e0, e1, e2, e3, e4, g0, h1, h2, h3, h4] <;>
    linarith
