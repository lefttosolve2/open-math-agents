import OMAStatements.S_mo_31560
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A ⟨a0, ha0⟩ hA
  have e : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, h⟩
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h (hA a ha)
      · exact h
    · rintro rfl
      exact ⟨a0, ha0, mul_zero a0⟩
  refine ⟨e, ?_⟩
  rw [e]
  ext z
  simp
