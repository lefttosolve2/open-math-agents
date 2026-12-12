import OMAStatements.S_mo_372469
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [inner_neg_right, norm_neg, real_inner_self_eq_norm_mul_norm, div_self (mul_ne_zero hn hn),
    neg_div, div_self (mul_ne_zero hn hn)]
  exact ⟨Real.arccos_one, Real.arccos_neg_one⟩
