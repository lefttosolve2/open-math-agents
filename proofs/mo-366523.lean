import OMAStatements.S_mo_366523
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366523.main := by
  have h1 : SecondCountableTopology (CofiniteTopology ℕ) := by
    refine ⟨⟨{s | s = ∅} ∪ Set.range (fun F : Finset ℕ => CofiniteTopology.of '' ((F : Set ℕ)ᶜ)), ?_, ?_⟩⟩
    · exact (Set.countable_singleton _).union (Set.countable_range _)
    · apply le_antisymm
      · apply TopologicalSpace.le_generateFrom_iff_subset_isOpen.2
        rintro s (rfl | ⟨F, rfl⟩)
        · exact (isOpen_empty : IsOpen (∅ : Set (CofiniteTopology ℕ)))
        · show IsOpen (CofiniteTopology.of '' ((F : Set ℕ)ᶜ))
          rw [CofiniteTopology.isOpen_iff']
          right
          have : (CofiniteTopology.of '' ((F : Set ℕ)ᶜ))ᶜ = CofiniteTopology.of '' (F : Set ℕ) := by
            rw [← Set.image_compl_eq CofiniteTopology.of.bijective, compl_compl]
          rw [this]
          exact F.finite_toSet.image _
      · intro s hs
        have hs' : IsOpen s := hs
        rw [CofiniteTopology.isOpen_iff'] at hs'
        rcases hs' with rfl | hs'
        · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl rfl)
        · have hf : (CofiniteTopology.of.symm '' sᶜ).Finite := hs'.image _
          have : s = CofiniteTopology.of '' ((hf.toFinset : Set ℕ)ᶜ) := by
            rw [Set.Finite.coe_toFinset, ← Set.image_compl_eq CofiniteTopology.of.symm.bijective,
              compl_compl]
            ext x
            simp
          rw [this]
          exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨_, rfl⟩)
  have h2 : CompactSpace (CofiniteTopology ℕ) := inferInstance
  have h3 : ConnectedSpace (CofiniteTopology ℕ) := inferInstance
  exact ⟨⟨h1, h2, h3⟩, inferInstance, inferInstance, inferInstance⟩
