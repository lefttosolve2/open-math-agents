import OMAStatements.S_mo_416285

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have hX : (OMA.S_mo_416285.X) ≠ 0 := by
    intro h
    have := congrArg (MvPowerSeries.coeff (Finsupp.single false 1)) h
    simp [OMA.S_mo_416285.X, MvPowerSeries.coeff_X] at this
  have hY : (OMA.S_mo_416285.Y) ≠ 0 := by
    intro h
    have := congrArg (MvPowerSeries.coeff (Finsupp.single true 1)) h
    simp [OMA.S_mo_416285.Y, MvPowerSeries.coeff_X] at this
  have hnu : ∀ f : OMA.S_mo_416285.S, MvPowerSeries.constantCoeff f = 0 → ¬ IsUnit f := by
    intro f hf hu
    have := hu.map MvPowerSeries.constantCoeff
    rw [hf] at this
    exact not_isUnit_zero this
  have pXX : MvPowerSeries.pderiv ℚ false OMA.S_mo_416285.X = 1 := MvPowerSeries.pderiv_X_self
  have pYX : MvPowerSeries.pderiv ℚ true OMA.S_mo_416285.X = 0 :=
    MvPowerSeries.pderiv_X_of_ne (by decide)
  have pXY : MvPowerSeries.pderiv ℚ false OMA.S_mo_416285.Y = 0 :=
    MvPowerSeries.pderiv_X_of_ne (by decide)
  have pYY : MvPowerSeries.pderiv ℚ true OMA.S_mo_416285.Y = 1 := MvPowerSeries.pderiv_X_self
  refine ⟨⟨hX, hnu _ (by simp [OMA.S_mo_416285.X]), ?_⟩, ⟨hY, hnu _ (by simp [OMA.S_mo_416285.Y]), ?_⟩,
    ⟨mul_ne_zero hX hY, hnu _ (by simp [OMA.S_mo_416285.X, OMA.S_mo_416285.Y]), ?_⟩⟩
  · refine ⟨OMA.S_mo_416285.Y + OMA.S_mo_416285.X ^ 2, ?_⟩
    simp only [OMA.S_mo_416285.D, pXX, pYX]; ring
  · refine ⟨OMA.S_mo_416285.Y * (1 + OMA.S_mo_416285.Y), ?_⟩
    simp only [OMA.S_mo_416285.D, pXY, pYY]; ring
  · refine ⟨(OMA.S_mo_416285.Y + OMA.S_mo_416285.X ^ 2) +
      OMA.S_mo_416285.Y * (1 + OMA.S_mo_416285.Y), ?_⟩
    simp only [OMA.S_mo_416285.D, Derivation.leibniz, pXX, pYX, pXY, pYY, smul_eq_mul]
    ring
