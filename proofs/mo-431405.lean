import OMAStatements.S_mo_431405
import Mathlib

open OMA.S_mo_431405

theorem OMA.solution : type_of% @OMA.S_mo_431405.main := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · intro a b _ hb
    rw [one_pow, zero_pow (by omega)]
    norm_num
  · intro a b ha _ hob
    rw [zero_pow (by omega), hob.neg_one_pow]
    norm_num
