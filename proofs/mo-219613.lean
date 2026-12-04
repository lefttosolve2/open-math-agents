import OMAStatements.S_mo_219613
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_219613.main := by
  intro G _ _ hcard H hH
  have hN : H.Normal := Subgroup.normal_of_index_eq_two hH
  rcases hN.eq_bot_or_eq_top with h | h
  · subst h
    rw [Subgroup.index_bot] at hH
    exact hcard hH
  · subst h
    rw [Subgroup.index_top] at hH
    exact absurd hH (by decide)
