import OMAStatements.S_mo_416285

namespace OMA.P_mo_416285

open OMA.S_mo_416285

private lemma not_isUnit_of_constantCoeff_eq_zero {f : S}
    (hc : MvPowerSeries.constantCoeff f = 0) : ¬ IsUnit f := by
  intro hu
  have huc := hu.map (MvPowerSeries.constantCoeff (σ := Bool) (R := ℚ))
  rw [hc] at huc
  exact not_isUnit_zero huc

private lemma pderiv_false_X : MvPowerSeries.pderiv ℚ false X = 1 := by simp [X]
private lemma pderiv_true_X : MvPowerSeries.pderiv ℚ true X = 0 := by simp [X]
private lemma pderiv_false_Y : MvPowerSeries.pderiv ℚ false Y = 0 := by simp [Y]
private lemma pderiv_true_Y : MvPowerSeries.pderiv ℚ true Y = 1 := by simp [Y]

private lemma X_ne_zero : X ≠ 0 := by
  intro h
  have hp := congr_arg (MvPowerSeries.pderiv ℚ false) h
  rw [pderiv_false_X, map_zero] at hp
  exact one_ne_zero hp

private lemma Y_ne_zero : Y ≠ 0 := by
  intro h
  have hp := congr_arg (MvPowerSeries.pderiv ℚ true) h
  rw [pderiv_true_Y, map_zero] at hp
  exact one_ne_zero hp

end OMA.P_mo_416285

open OMA.S_mo_416285 OMA.P_mo_416285 in
theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have hcX : ¬ IsUnit X := not_isUnit_of_constantCoeff_eq_zero (by simp [X])
  have hcY : ¬ IsUnit Y := not_isUnit_of_constantCoeff_eq_zero (by simp [Y])
  have hcXY : ¬ IsUnit (X * Y) :=
    not_isUnit_of_constantCoeff_eq_zero (by simp [X, Y, map_mul])
  refine ⟨⟨X_ne_zero, hcX, ?_⟩, ⟨Y_ne_zero, hcY, ?_⟩, ⟨mul_ne_zero X_ne_zero Y_ne_zero, hcXY, ?_⟩⟩
  · refine ⟨Y + X ^ 2, ?_⟩
    simp [D, pderiv_false_X, pderiv_true_X]
  · refine ⟨Y * (1 + Y), ?_⟩
    simp [D, pderiv_false_Y, pderiv_true_Y]
    ring
  · refine ⟨(Y + X ^ 2) + Y * (1 + Y), ?_⟩
    simp only [D, Derivation.leibniz, pderiv_false_X, pderiv_false_Y, pderiv_true_X, pderiv_true_Y]
    ring
