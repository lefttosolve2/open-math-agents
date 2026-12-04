import OMAStatements.S_mo_31560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA hA0
  have h : {z : K | ∃ a ∈ A, a * z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, h⟩
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (hA0 a ha)
      · exact h'
    · rintro rfl
      obtain ⟨a, ha⟩ := hA
      exact ⟨a, ha, mul_zero a⟩
  refine ⟨h, ?_⟩
  rw [h]
  ext z
  simp
