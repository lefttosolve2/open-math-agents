import OMAStatements.S_mo_372469
import Mathlib
open scoped InnerProductSpace
theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have h : ‖v‖ * ‖v‖ ≠ 0 := by positivity
  refine ⟨?_, ?_⟩
  · rw [real_inner_self_eq_norm_mul_norm, div_self h, Real.arccos_one]
  · rw [inner_neg_right, real_inner_self_eq_norm_mul_norm, norm_neg, neg_div, div_self h, Real.arccos_neg_one]
