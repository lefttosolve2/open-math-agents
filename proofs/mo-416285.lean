import OMAStatements.S_mo_416285
import Mathlib

open OMA.S_mo_416285

theorem OMA.solution : type_of% @OMA.S_mo_416285.main := by
  have h1 : MvPowerSeries.pderiv ℚ false X = 1 := by
    simp [X, MvPowerSeries.pderiv_X_self]
  have h2 : MvPowerSeries.pderiv ℚ true X = 0 := by
    simp [X, MvPowerSeries.pderiv_X_of_ne]
  have h3 : MvPowerSeries.pderiv ℚ false Y = 0 := by
    simp [Y, MvPowerSeries.pderiv_X_of_ne]
  have h4 : MvPowerSeries.pderiv ℚ true Y = 1 := by
    simp [Y, MvPowerSeries.pderiv_X_self]
  have hX : X ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hY : Y ≠ 0 := by
    intro h
    rw [h, map_zero] at h4
    exact zero_ne_one h4
  refine ⟨⟨hX, ?_, ?_⟩, ⟨hY, ?_, ?_⟩, ⟨mul_ne_zero hX hY, ?_, ?_⟩⟩
  · intro h
    have := h.map (MvPowerSeries.constantCoeff (σ := Bool) (R := ℚ))
    simp [X] at this
  · refine Dvd.intro (Y + X^2) ?_
    unfold D
    rw [h1, h2]
    ring
  · intro h
    have := h.map (MvPowerSeries.constantCoeff (σ := Bool) (R := ℚ))
    simp [Y] at this
  · refine Dvd.intro (Y * (1 + Y)) ?_
    unfold D
    rw [h3, h4]
    ring
  · intro h
    have := h.map (MvPowerSeries.constantCoeff (σ := Bool) (R := ℚ))
    simp [X, Y] at this
  · refine Dvd.intro (2 * Y + X^2 + Y^2) ?_
    unfold D
    rw [Derivation.leibniz, Derivation.leibniz, h1, h2, h3, h4]
    simp only [smul_eq_mul]
    ring
