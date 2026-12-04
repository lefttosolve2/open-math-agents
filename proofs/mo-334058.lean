import OMAStatements.S_mo_334058
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp
  · exact MeasureTheory.MemLp.zero'
  · rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)]
    simp
