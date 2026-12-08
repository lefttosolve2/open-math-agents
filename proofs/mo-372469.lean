import OMAStatements.S_mo_372469
import Mathlib

/-!
⟪v, v⟫ = ‖v‖ * ‖v‖ ≠ 0, so the first ratio is 1 and arccos 1 = 0; with -v the inner
product changes sign and the norm does not, so the ratio is -1 and arccos (-1) = π.
-/

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hn : ‖v‖ * ‖v‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hv)
  refine ⟨?_, ?_⟩
  · rw [real_inner_self_eq_norm_mul_norm, div_self hn, Real.arccos_one]
  · rw [inner_neg_right, real_inner_self_eq_norm_mul_norm, norm_neg, neg_div, div_self hn,
      Real.arccos_neg_one]
