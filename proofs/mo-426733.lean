import OMAStatements.S_mo_426733
import Mathlib

open OMA.S_mo_426733

theorem OMA.solution : type_of% @OMA.S_mo_426733.main := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h
  · subst p
    refine ⟨196, 728, 2704, rfl, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, ⟨1379, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨1547, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3029, by norm_num⟩⟩
  · subst p
    refine ⟨735, 2730, 10140, rfl, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, ⟨1631, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨3094, by norm_num⟩⟩
    · exact ⟨by norm_num, by norm_num, ⟨10244, by norm_num⟩⟩
