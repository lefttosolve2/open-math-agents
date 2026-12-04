import OMAStatements.S_mo_31560
import Mathlib

open OMA.S_mo_31560


theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA h0
  have e : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, hz⟩; exact (mul_eq_zero.mp hz).resolve_left (h0 a ha)
    · rintro rfl; obtain ⟨a, ha⟩ := hA; exact ⟨a, ha, mul_zero a⟩
  refine ⟨e, ?_⟩
  rw [e]; ext z; simp
