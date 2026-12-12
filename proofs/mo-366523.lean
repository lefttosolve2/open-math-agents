import OMAStatements.S_mo_366523
import Mathlib
namespace ZetaAux366523
theorem sc : SecondCountableTopology (CofiniteTopology ℕ) := by
  have hcnt : Countable (CofiniteTopology ℕ) := Countable.of_equiv ℕ CofiniteTopology.of
  have hF : {F : Set (CofiniteTopology ℕ) | F.Finite}.Countable := by
    simpa using Set.countable_ofPred_finite_subset (Set.countable_univ (α := CofiniteTopology ℕ))
  have hc : {s : Set (CofiniteTopology ℕ) | sᶜ.Finite}.Countable :=
    Set.Countable.mono (s₂ := compl '' {F : Set (CofiniteTopology ℕ) | F.Finite})
      (fun s hs => ⟨sᶜ, hs, compl_compl s⟩) (hF.image compl)
  have hb : TopologicalSpace.IsTopologicalBasis {s : Set (CofiniteTopology ℕ) | sᶜ.Finite} := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · intro u hu
      exact CofiniteTopology.isOpen_iff.mpr (fun _ => hu)
    · intro a u hau hu
      exact ⟨u, (CofiniteTopology.isOpen_iff.mp hu) ⟨a, hau⟩, hau, subset_rfl⟩
  exact hb.secondCountableTopology hc
theorem sc2 : SecondCountableTopology (ℕ → CofiniteTopology ℕ) := by
  have := sc
  infer_instance
end ZetaAux366523

theorem OMA.solution : type_of% @OMA.S_mo_366523.main :=
  ⟨⟨ZetaAux366523.sc, inferInstance, inferInstance⟩,
    ⟨ZetaAux366523.sc2, inferInstance, inferInstance⟩⟩
