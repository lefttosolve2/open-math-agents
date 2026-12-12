import OMAStatements.S_mo_366523
import Mathlib

theorem OMA.sc366523 : SecondCountableTopology (CofiniteTopology ℕ) := by
  have hC : Countable (CofiniteTopology ℕ) := Countable.of_equiv ℕ CofiniteTopology.of
  have hc : Set.Countable {s : Set (CofiniteTopology ℕ) | IsOpen s} := by
    have h1 : {s : Set (CofiniteTopology ℕ) | IsOpen s} ⊆
        insert ∅ (Set.range (fun t : Finset (CofiniteTopology ℕ) => ((t : Set (CofiniteTopology ℕ))ᶜ))) := by
      intro s hs
      rcases s.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · right
        have := (CofiniteTopology.isOpen_iff.mp hs) h
        refine ⟨this.toFinset, ?_⟩
        simp
    exact ((Set.countable_range _).insert _).mono h1
  exact ⟨⟨{s | IsOpen s}, hc, (TopologicalSpace.generateFrom_setOf_isOpen _).symm⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_366523.main := by
  have := OMA.sc366523
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩⟩
