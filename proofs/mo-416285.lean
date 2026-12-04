import OMAStatements.S_mo_416285

namespace OMA.P_mo_416285

open OMA.S_mo_416285

theorem solution : Solution X ∧ Solution Y ∧ Solution (X*Y) := by
  have hX0 : X ≠ 0 := by
    intro h
    have := congr_arg (MvPowerSeries.coeff (Finsupp.single false 1)) h
    simp [X, MvPowerSeries.coeff_X] at this
  have hY0 : Y ≠ 0 := by
    intro h
    have := congr_arg (MvPowerSeries.coeff (Finsupp.single true 1)) h
    simp [Y, MvPowerSeries.coeff_X] at this
  have hXu : ¬ IsUnit X := by
    rintro ⟨u, hu⟩
    have := congr_arg MvPowerSeries.constantCoeff hu
    have h1 : MvPowerSeries.constantCoeff (u : S) * MvPowerSeries.constantCoeff ((u⁻¹ : Sˣ) : S) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp [X] at this
    rw [this, zero_mul] at h1
    exact zero_ne_one h1
  have hYu : ¬ IsUnit Y := by
    rintro ⟨u, hu⟩
    have := congr_arg MvPowerSeries.constantCoeff hu
    have h1 : MvPowerSeries.constantCoeff (u : S) * MvPowerSeries.constantCoeff ((u⁻¹ : Sˣ) : S) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp [Y] at this
    rw [this, zero_mul] at h1
    exact zero_ne_one h1
  have hXYu : ¬ IsUnit (X * Y) := fun h => hXu (isUnit_of_mul_isUnit_left h)
  have hDX : D X = X * (Y + X ^ 2) := by
    simp [D, X]
  have hDY : D Y = Y * (Y * (1 + Y)) := by
    simp [D, Y]
    ring
  have hDXY : D (X * Y) = (X * Y) * (Y + X ^ 2 + Y * (1 + Y)) := by
    unfold D
    rw [Derivation.leibniz, Derivation.leibniz]
    simp [X, Y]
    ring
  refine ⟨⟨hX0, hXu, ⟨Y + X ^ 2, hDX⟩⟩, ⟨hY0, hYu, ⟨Y * (1 + Y), hDY⟩⟩,
    ⟨mul_ne_zero hX0 hY0, hXYu, ⟨Y + X ^ 2 + Y * (1 + Y), hDXY⟩⟩⟩

end OMA.P_mo_416285

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := OMA.P_mo_416285.solution
