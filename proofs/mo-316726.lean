import OMAStatements.S_mo_316726
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316726.main := by
  refine ⟨fun l m => ⟨fun ⟨u, v, hu, _, hvu, h⟩ => ?_, fun h => ⟨1, 1, one_ne_zero, one_ne_zero, rfl, by simp [h]⟩⟩, ?_⟩
  · subst hvu
    have : v * (l - m) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hu
    · exact sub_eq_zero.mp h
  · intro l u v hvu _ hu _
    subst hvu
    have : v * (v - 1) = 0 := by linear_combination hu
    rcases mul_eq_zero.mp this with h | h
    · left; exact ⟨h, h⟩
    · right
      have := sub_eq_zero.mp h
      exact ⟨this, this⟩
