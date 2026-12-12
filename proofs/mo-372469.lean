import OMAStatements.S_mo_372469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hn : ‖v‖ * ‖v‖ ≠ 0 := by positivity
  rw [inner_neg_right, norm_neg, real_inner_self_eq_norm_mul_norm, neg_div, div_self hn]
  simp
