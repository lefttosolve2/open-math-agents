import OMAStatements.S_mo_472987

open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_472987.main := by
  refine ⟨continuous_top, ?_, ?_⟩
  · intro Y f _
    refine ⟨f, ⟨continuous_top, rfl⟩, ?_⟩
    rintro g ⟨_, rfl⟩
    rfl
  · intro h
    rw [induced_id (t := (⊤ : TopologicalSpace Bool))] at h
    have hopen : IsOpen[⊤] ({true} : Set Bool) := by
      rw [h]
      trivial
    have h_indiscrete : ∀ s : Set Bool, IsOpen[⊤] s → s = ∅ ∨ s = Set.univ := by
      intro s hs
      induction hs with
      | basic _ h => cases h
      | univ => exact Or.inr rfl
      | inter s t _ _ ihs iht =>
        rcases ihs with rfl | rfl <;> rcases iht with rfl | rfl <;> simp
      | sUnion S _ ih =>
        by_cases hS : Set.univ ∈ S
        · exact Or.inr (Set.eq_univ_of_forall fun x => Set.mem_sUnion.mpr ⟨Set.univ, hS, trivial⟩)
        · left
          ext x
          simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro t ht
          rcases ih t ht with rfl | rfl
          · exact Set.notMem_empty x
          · exact absurd ht hS
    rcases h_indiscrete {true} hopen with h0 | h1
    · exact absurd (Set.mem_singleton true) (h0 ▸ Set.notMem_empty true)
    · have : false ∈ ({true} : Set Bool) := h1 ▸ Set.mem_univ false
      simp at this
