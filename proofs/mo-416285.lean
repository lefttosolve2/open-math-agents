import OMAStatements.S_mo_416285

open OMA.S_mo_416285

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have hx : X ≠ 0 := by
    intro h
    have hd := congrArg (MvPowerSeries.pderiv ℚ false) h
    simp [X] at hd
  have hy : Y ≠ 0 := by
    intro h
    have hd := congrArg (MvPowerSeries.pderiv ℚ true) h
    simp [Y] at hd
  have hux : ¬ IsUnit X := by
    intro h
    have hc := MvPowerSeries.isUnit_constantCoeff X h
    simpa [X] using hc
  have huy : ¬ IsUnit Y := by
    intro h
    have hc := MvPowerSeries.isUnit_constantCoeff Y h
    simpa [Y] using hc
  constructor
  · refine ⟨hx, hux, ⟨Y+X^2, ?_⟩⟩
    simp [D, X, Y, MvPowerSeries.pderiv_X_of_ne]
  constructor
  · refine ⟨hy, huy, ⟨Y*(1+Y), ?_⟩⟩
    simp [D, X, Y, MvPowerSeries.pderiv_X_of_ne]
    ring
  · refine ⟨mul_ne_zero hx hy, fun h => hux (isUnit_of_mul_isUnit_left h), ⟨Y+X^2+Y*(1+Y), ?_⟩⟩
    simp [D, X, Y, MvPowerSeries.pderiv_X_of_ne, map_mul]
    ring