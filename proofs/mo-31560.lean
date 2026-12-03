import OMAStatements.S_mo_31560

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A ⟨a₀, ha₀⟩ hA
  have heq : {z : K | ∃ a ∈ A, a * z = 0} = {0} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, haz⟩
      exact (mul_eq_zero.mp haz).resolve_left (hA a ha)
    · rintro rfl
      exact ⟨a₀, ha₀, mul_zero a₀⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  ext z
  simp
