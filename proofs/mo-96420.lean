import OMAStatements.S_mo_96420
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96420.main := by
  refine ⟨ENNReal, inferInstance, inferInstance, ?_⟩
  refine ⟨rfl, zero_ne_one, ?_, ?_, ?_⟩
  · intro S hS
    rcases S.eq_empty_or_nonempty with h | ⟨b, hb⟩
    · subst h
      simp at hS
    · exact ⟨b, hb, le_top⟩
  · intro a b ha hb
    rcases min_choice a b with h | h
    · show OMA.S_mo_96420.PositiveInValueQuantale (min a b)
      rw [h]; exact ha
    · show OMA.S_mo_96420.PositiveInValueQuantale (min a b)
      rw [h]; exact hb
  · intro a S
    exact ⟨ENNReal.add_sInf, ENNReal.mul_sSup⟩
