import OMAStatements.S_mo_334058
import Mathlib

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  constructor
  · intro x
    simp
  constructor
  · exact MemLp.zero'
  · rw [memLp_const_iff (by norm_num) (by norm_num)]
    simp
