import OMAStatements.S_mo_416285

open OMA.S_mo_416285

namespace OMA.P_mo_416285

theorem pXX : MvPowerSeries.pderiv ℚ false X = 1 := MvPowerSeries.pderiv_X_self
theorem pYY : MvPowerSeries.pderiv ℚ true Y = 1 := MvPowerSeries.pderiv_X_self
theorem pXY : MvPowerSeries.pderiv ℚ false Y = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)
theorem pYX : MvPowerSeries.pderiv ℚ true X = 0 := MvPowerSeries.pderiv_X_of_ne (by decide)

theorem X_ne : (X : S) ≠ 0 := by
  intro h
  have := pXX
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem Y_ne : (Y : S) ≠ 0 := by
  intro h
  have := pYY
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem nuX : ¬ IsUnit (X : S) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp [X, MvPowerSeries.constantCoeff_X]

theorem nuY : ¬ IsUnit (Y : S) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp [Y, MvPowerSeries.constantCoeff_X]

end OMA.P_mo_416285

open OMA.P_mo_416285 in
theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  refine ⟨⟨X_ne, nuX, ?_⟩, ⟨Y_ne, nuY, ?_⟩, ⟨mul_ne_zero X_ne Y_ne, ?_, ?_⟩⟩
  · refine ⟨Y + X ^ 2, ?_⟩
    simp only [D, pXX, pYX]
    ring
  · refine ⟨Y * (1 + Y), ?_⟩
    simp only [D, pXY, pYY]
    ring
  · intro h
    exact nuX (isUnit_of_mul_isUnit_left h)
  · refine ⟨Y + X ^ 2 + Y * (1 + Y), ?_⟩
    simp only [D, Derivation.leibniz, pXX, pYX, pXY, pYY, smul_eq_mul]
    ring
