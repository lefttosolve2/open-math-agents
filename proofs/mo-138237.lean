import OMAStatements.S_mo_138237

open Set

theorem OMA.solution : type_of% @OMA.S_mo_138237.main := by
  intro V E k
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F, fun i => {e | F i ⊆ e.val}, fun x e => ⟨?_, ?_⟩⟩
    · intro hx
      obtain ⟨I, hI⟩ := hF e.val e.property
      rw [hI, mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      rw [mem_iUnion] at hi
      obtain ⟨hi, hxi⟩ := hi
      exact ⟨i, hxi, fun y hy => hI ▸ mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hy⟩⟩⟩
    · rintro ⟨i, hi, he⟩
      exact he hi
  · rintro ⟨L, R, h⟩
    refine ⟨L, ?_⟩
    intro e he
    refine ⟨{i | (⟨e, he⟩ : E) ∈ R i}, ?_⟩
    ext x
    simpa only [mem_iUnion, mem_setOf_eq, exists_prop, and_comm] using h x ⟨e, he⟩
