import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have h1 : HasFDerivAt (Ring.inverse : R → R)
      (-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (Y t) := by
    rw [← hu]
    exact hasFDerivAt_ringInverse u
  have h2 : HasDerivAt (fun s => Ring.inverse (Y s))
      ((-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (B t * Y t)) t :=
    h1.comp_hasDerivAt t hY
  have hprod : HasDerivAt (fun s => X s * Ring.inverse (Y s))
      (A t * X t * Ring.inverse (Y t)
        + X t * (-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (B t * Y t)) t := hX.mul h2
  convert hprod using 1
  have e : (↑u⁻¹ : R) * (B t * ↑u) * ↑u⁻¹ = ↑u⁻¹ * B t := by
    rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  rw [← hu, Ring.inverse_unit, e]
  noncomm_ring
