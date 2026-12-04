import OMAStatements.S_mo_376132
import Mathlib

open OMA.S_mo_376132 in
theorem OMA.solution : type_of% @OMA.S_mo_376132.main := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp
  · intro x _; simp
  · intro x _; simp
  · exact Set.Ioo_subset_Ioo (by norm_num) (by norm_num)
  · intro h
    have : (0:ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    rw [h] at this
    simp at this
