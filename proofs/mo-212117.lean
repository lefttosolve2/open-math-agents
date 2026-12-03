import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have h1 : HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (Y t) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  have h2 := h1.comp_hasDerivAt t hY
  have h3 := hX.mul h2
  have e : (↑u⁻¹ : R) * (B t * ↑u) * ↑u⁻¹ = ↑u⁻¹ * B t := by
    rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
  convert h3 using 1
  · rfl
  · simp only [Function.comp, neg_apply, ContinuousLinearMap.mulLeftRight_apply, ← hu,
      Ring.inverse_unit]
    rw [e]
    noncomm_ring
