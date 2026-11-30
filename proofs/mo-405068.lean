import OMAStatements.S_mo_405068
import Mathlib

/-!
# Unique division by a power series with unit constant coefficient

A multivariate power series whose constant coefficient is a unit is itself a unit, so
`q * f = g` has the unique solution `q = g * f⁻¹`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_405068.main := by
  intro p m _ f g hf
  obtain ⟨u, rfl⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr hf
  refine ⟨g * ↑u⁻¹, by simp [mul_assoc], fun y hy => ?_⟩
  rw [← hy]
  simp [mul_assoc]
