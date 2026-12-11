import OMAStatements.S_mse_3566870
import Mathlib

open OMA.S_mse_3566870

theorem OMA.solution : type_of% @OMA.S_mse_3566870.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U _ F hmin x hx y hy hxy
    obtain ⟨S, hS, hxS, hSe⟩ := hmin x hx
    by_cases hyS : y ∈ S
    · grind
    · exact ⟨S, hS, Or.inl ⟨hxS, hyS⟩⟩
  · unfold sample; decide
  · unfold separating ground sample; decide
  · unfold minimal ground sample; decide
