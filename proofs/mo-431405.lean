import OMAStatements.S_mo_431405
import Mathlib

/-!
# Proof of mo-431405

Verifies `(±3)^2 - 2^3 = 1` via `norm_num`, `(1 : ℚ)^a - 0^b = 1` for `b > 1` via
`one_pow` and `zero_pow`, and `0^a - (-1)^b = 1` for `a > 1` and odd `b` via `Odd.neg_one_pow`.
-/

open OMA.S_mo_431405

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b _ hb
    rw [one_pow, zero_pow (by omega), sub_zero]
  · intro a b ha _ hb_odd
    rw [zero_pow (by omega), hb_odd.neg_one_pow, zero_sub, neg_neg]
