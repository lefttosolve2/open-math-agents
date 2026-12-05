import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have hinv := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hinv
  have hc := hinv.comp_hasDerivAt t hY
  have hp := hX.mul hc
  convert hp using 1
  · rfl
  · rw [Function.comp_apply, ← hu, Ring.inverse_unit]
    simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply]
    simp only [mul_assoc, Units.mul_inv, mul_one, mul_neg, sub_eq_add_neg]
