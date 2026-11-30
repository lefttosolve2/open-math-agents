import OMAStatements.S_mo_366523
import Mathlib

namespace OMA.P366523

theorem cnt : Countable (CofiniteTopology ℕ) :=
  CofiniteTopology.of.symm.injective.countable

theorem sc : SecondCountableTopology (CofiniteTopology ℕ) := by
  have := cnt
  have hc : (insert (∅ : Set (CofiniteTopology ℕ))
      (compl '' {t : Set (CofiniteTopology ℕ) | t.Finite ∧ t ⊆ Set.univ})).Countable :=
    ((Set.countable_setOf_finite_subset Set.countable_univ).image _).insert _
  refine ⟨⟨{s | IsOpen s}, hc.mono ?_, (TopologicalSpace.generateFrom_setOf_isOpen _).symm⟩⟩
  intro s hs
  rcases CofiniteTopology.isOpen_iff'.1 hs with h | h
  · exact Or.inl h
  · exact Or.inr ⟨sᶜ, ⟨h, Set.subset_univ _⟩, compl_compl s⟩

theorem cs : CompactSpace (CofiniteTopology ℕ) := inferInstance

theorem cn : ConnectedSpace (CofiniteTopology ℕ) := by
  refine connectedSpace_iff_univ.2 ?_
  exact (IrreducibleSpace.isIrreducible_univ (CofiniteTopology ℕ)).isConnected

end OMA.P366523

open OMA.P366523 in
theorem OMA.solution : type_of% @OMA.S_mo_366523.main := by
  have := sc
  have := cs
  have := cn
  exact ⟨⟨sc, cs, cn⟩, inferInstance, inferInstance, inferInstance⟩
