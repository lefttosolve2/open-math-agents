import OMAStatements.S_mo_366523
import Mathlib

namespace P11j0U366523
open OMA.S_mo_366523



instance sc : SecondCountableTopology (CofiniteTopology ℕ) := by
  haveI : Countable (CofiniteTopology ℕ) := (CofiniteTopology.of (X := ℕ)).symm.injective.countable
  refine ⟨⟨{s | IsOpen s}, ?_, (TopologicalSpace.generateFrom_setOf_isOpen _).symm⟩⟩
  have hsub : {s : Set (CofiniteTopology ℕ) | IsOpen s} ⊆
      insert ∅ (Set.range (fun F : Finset (CofiniteTopology ℕ) => ((F : Set (CofiniteTopology ℕ))ᶜ))) := by
    intro s hs
    rw [Set.mem_setOf_eq, CofiniteTopology.isOpen_iff'] at hs
    rcases hs with h | h
    · exact Or.inl h
    · right
      exact ⟨h.toFinset, by simp⟩
  exact (Set.Countable.insert _ (Set.countable_range _)).mono hsub

instance : CompactSpace (CofiniteTopology ℕ) := inferInstance

theorem mainP :
    (SecondCountableTopology (CofiniteTopology ℕ) ∧ CompactSpace (CofiniteTopology ℕ) ∧
        ConnectedSpace (CofiniteTopology ℕ)) ∧
      (SecondCountableTopology (ℕ → CofiniteTopology ℕ) ∧
        CompactSpace (ℕ → CofiniteTopology ℕ) ∧ ConnectedSpace (ℕ → CofiniteTopology ℕ)) :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩⟩

end P11j0U366523

theorem OMA.solution : type_of% @OMA.S_mo_366523.main := P11j0U366523.mainP
