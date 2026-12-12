import OMAStatements.S_mo_431405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun a b ha hb => ?_, fun a b ha hb hodd => ?_⟩
  · rw [zero_pow (by omega : b ≠ 0)]; norm_num
  · rw [zero_pow (by omega : a ≠ 0), hodd.neg_one_pow]; norm_num
