import OMAStatements.S_mo_219613
import Mathlib

/-!
An index-two subgroup is normal, so in a simple group it is trivial or everything; the
whole group has index 1 and the trivial subgroup has index the order of the group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hG H hH
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H (Subgroup.normal_of_index_eq_two hH) with h | h
  · rw [h, Subgroup.index_bot] at hH
    exact hG hH
  · rw [h, Subgroup.index_top] at hH
    exact absurd hH (by norm_num)
