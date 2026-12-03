import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu'⟩ := hu
  have hc : Y t * Ring.inverse (Y t) = 1 := Ring.mul_inverse_cancel _ ⟨u, hu'⟩
  have hi : Ring.inverse (Y t) = ↑u⁻¹ := by rw [← hu', Ring.inverse_unit]
  have h1 := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu'] at h1
  have hinv := h1.comp_hasDerivAt t hY
  have hm := hX.mul hinv
  refine hm.congr_deriv ?_
  simp only [Function.comp_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply]
  rw [← hi]
  have e : Ring.inverse (Y t) * (B t * Y t) * Ring.inverse (Y t) = Ring.inverse (Y t) * B t := by
    rw [mul_assoc, mul_assoc, hc, mul_one]
  rw [e]
  noncomm_ring
