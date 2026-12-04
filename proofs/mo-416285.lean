import OMAStatements.S_mo_416285
import Mathlib

open OMA.S_mo_416285

lemma opus54_X_ne (b : Bool) : (MvPowerSeries.X b : S) ≠ 0 := by
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single b 1)) h
  simp [MvPowerSeries.coeff_X] at this

lemma opus54_not_unit (f : S) (hf : MvPowerSeries.constantCoeff f = 0) : ¬ IsUnit f := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hf]
  exact not_isUnit_zero

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have dXX : MvPowerSeries.pderiv ℚ false X = 1 := by
    simp [X, MvPowerSeries.pderiv_X]
  have dYX : MvPowerSeries.pderiv ℚ true X = 0 := by
    simp [X, MvPowerSeries.pderiv_X]
  have dXY : MvPowerSeries.pderiv ℚ false Y = 0 := by
    simp [Y, MvPowerSeries.pderiv_X]
  have dYY : MvPowerSeries.pderiv ℚ true Y = 1 := by
    simp [Y, MvPowerSeries.pderiv_X]
  refine ⟨⟨opus54_X_ne false, opus54_not_unit _ (by simp [X]), ?_⟩,
    ⟨opus54_X_ne true, opus54_not_unit _ (by simp [Y]), ?_⟩,
    ⟨mul_ne_zero (opus54_X_ne false) (opus54_X_ne true), opus54_not_unit _ (by simp [X, Y]), ?_⟩⟩
  · refine ⟨Y + X ^ 2, ?_⟩
    simp only [D, dXX, dYX]
    ring
  · refine ⟨Y * (1 + Y), ?_⟩
    simp only [D, dXY, dYY]
    ring
  · refine ⟨Y + X ^ 2 + Y * (1 + Y), ?_⟩
    simp only [D, Derivation.leibniz, dXX, dYX, dXY, dYY, smul_eq_mul]
    ring
