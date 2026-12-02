import OMAStatements.S_mo_405068
import Mathlib.RingTheory.MvPowerSeries.Inverse

theorem OMA.solution : type_of% @OMA.S_mo_405068.main := by
  intro p m hp f g hf
  obtain ⟨u,rfl⟩ := MvPowerSeries.isUnit_iff_constantCoeff.mpr hf
  refine ⟨g * ↑(u⁻¹),?_,?_⟩
  · simp [mul_assoc]
  · intro q hq
    calc
      q = (q * ↑u) * ↑(u⁻¹) := by simp [mul_assoc]
      _ = g * ↑(u⁻¹) := by rw [hq]
