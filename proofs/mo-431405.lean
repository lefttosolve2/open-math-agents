import OMAStatements.S_mo_431405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b ha hb
    simp [zero_pow (by omega : b ≠ 0)]
  · intro a b ha hb hodd
    simp [zero_pow (by omega : a ≠ 0), hodd.neg_one_pow]
