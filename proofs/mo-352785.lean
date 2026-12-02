import OMAStatements.S_mo_352785
import Mathlib

open OMA.S_mo_352785

theorem OMA.solution : type_of% @OMA.S_mo_352785.main := by
  refine ⟨fun a b c hab hbc hne => ⟨by linarith, by linarith, ?_⟩,
    ⟨0, 1, 3, by norm_num, by norm_num, by norm_num⟩,
    ⟨0, 2, 3, by norm_num, by norm_num, by norm_num⟩⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl h
  · exact Or.inr h
