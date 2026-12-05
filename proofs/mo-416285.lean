import OMAStatements.S_mo_416285
import Mathlib

lemma OMA.X_ne_zero_aux (b : Bool) : (MvPowerSeries.X b : MvPowerSeries Bool ℚ) ≠ 0 := by
  intro h
  have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single b 1)) h
  simp [MvPowerSeries.coeff_X] at h1

lemma OMA.X_not_unit_aux (b : Bool) : ¬ IsUnit (MvPowerSeries.X b : MvPowerSeries Bool ℚ) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X]
  exact not_isUnit_zero

lemma OMA.XY_not_unit_aux :
    ¬ IsUnit ((MvPowerSeries.X false : MvPowerSeries Bool ℚ) * MvPowerSeries.X true) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_mul, MvPowerSeries.constantCoeff_X, zero_mul]
  exact not_isUnit_zero

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have hX := OMA.X_ne_zero_aux false
  have hY := OMA.X_ne_zero_aux true
  have hft : (false : Bool) ≠ true := by decide
  have htf : (true : Bool) ≠ false := by decide
  refine ⟨⟨hX, OMA.X_not_unit_aux false, ?_⟩, ⟨hY, OMA.X_not_unit_aux true, ?_⟩,
    ⟨mul_ne_zero hX hY, OMA.XY_not_unit_aux, ?_⟩⟩
  · refine Dvd.intro (OMA.S_mo_416285.Y + OMA.S_mo_416285.X ^ 2) ?_
    simp only [OMA.S_mo_416285.D, OMA.S_mo_416285.X, OMA.S_mo_416285.Y]
    rw [MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne hft]
    ring
  · refine Dvd.intro (OMA.S_mo_416285.Y * (1 + OMA.S_mo_416285.Y)) ?_
    simp only [OMA.S_mo_416285.D, OMA.S_mo_416285.X, OMA.S_mo_416285.Y]
    rw [MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne htf]
    ring
  · refine Dvd.intro (OMA.S_mo_416285.Y + OMA.S_mo_416285.X ^ 2
      + OMA.S_mo_416285.Y * (1 + OMA.S_mo_416285.Y)) ?_
    simp only [OMA.S_mo_416285.D, OMA.S_mo_416285.X, OMA.S_mo_416285.Y]
    rw [Derivation.leibniz, Derivation.leibniz, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne hft,
      MvPowerSeries.pderiv_X_of_ne htf]
    simp only [smul_eq_mul]
    ring
