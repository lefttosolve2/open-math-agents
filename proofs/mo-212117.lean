import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY ⟨u, hu⟩
  have hi := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hi
  have di := hi.comp_hasDerivAt t hY
  have hd := hX.mul di
  change HasDerivAt (fun s => X s * Ring.inverse (Y s)) _ t at hd
  have hcancel : Y t * (↑u⁻¹ : R) = 1 := by rw [← hu]; exact Units.mul_inv u
  have he : Ring.inverse (Y t) = (↑u⁻¹ : R) := by rw [← hu, Ring.inverse_unit]
  simpa [ContinuousLinearMap.mulLeftRight_apply, he, mul_assoc, Function.comp_def,
    hcancel, mul_one, mul_neg, sub_eq_add_neg] using hd
