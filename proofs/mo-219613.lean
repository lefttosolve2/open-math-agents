import OMAStatements.S_mo_219613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hc H hH
  haveI := Subgroup.normal_of_index_eq_two hH
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H inferInstance with h | h
  · rw [h, Subgroup.index_bot] at hH
    exact hc hH
  · rw [h, Subgroup.index_top] at hH
    exact absurd hH (by norm_num)
