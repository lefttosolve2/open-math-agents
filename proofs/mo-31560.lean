import OMAStatements.S_mo_31560

namespace OMA.P_mo_31560

theorem solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hne hA
  have h1 : {z : K | ∃ a ∈ A, a * z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, h0⟩
      exact (mul_eq_zero.mp h0).resolve_left (hA a ha)
    · rintro rfl
      obtain ⟨a, ha⟩ := hne
      exact ⟨a, ha, mul_zero a⟩
  refine ⟨h1, ?_⟩
  rw [h1]
  ext z
  simp

end OMA.P_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main :=
  OMA.P_mo_31560.solution
