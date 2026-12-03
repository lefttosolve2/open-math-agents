import OMAStatements.S_mo_348574
import Mathlib

/-!
The statement fails for the one-point compactification of the natural numbers with `τ` the
discrete topology. Its usual compact Hausdorff topology is a β-structure in the sense of the
statement (take `V = {x}`). The `τ`-compact sets are the finite sets, so the generated topology
has only cofinite nonempty open sets and is not Hausdorff on an infinite set.
-/

private lemma open_cofinite {X : Type} (s : Set X)
    (h : TopologicalSpace.GenerateOpen {U : Set X | @IsCompact X ⊥ Uᶜ} s) :
    s = ∅ ∨ sᶜ.Finite := by
  induction h with
  | basic s hs =>
    have hd : @DiscreteTopology X ⊥ := @DiscreteTopology.mk X ⊥ rfl
    exact Or.inr (@IsCompact.finite_of_discrete X ⊥ sᶜ hd hs)
  | univ => exact Or.inr (by simp)
  | inter s t _ _ ihs iht =>
    rcases ihs with rfl | hs
    · exact Or.inl (Set.empty_inter t)
    · rcases iht with rfl | ht
      · exact Or.inl (Set.inter_empty s)
      · exact Or.inr (by rw [Set.compl_inter]; exact hs.union ht)
  | sUnion S _ ih =>
    by_cases hS : ∀ s ∈ S, s = ∅
    · exact Or.inl (Set.sUnion_eq_empty.mpr hS)
    · obtain ⟨s, hs⟩ := not_forall.mp hS
      obtain ⟨hsS, hne⟩ := Classical.not_imp.mp hs
      rcases ih s hsS with hem | hfin
      · exact absurd hem hne
      · exact Or.inr (hfin.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hsS)))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348574.main) := by
  intro h
  have hd : @DiscreteTopology (OnePoint ℕ) ⊥ := @DiscreteTopology.mk (OnePoint ℕ) ⊥ rfl
  have hbeta : ∃ τξ : TopologicalSpace (OnePoint ℕ),
      OMA.S_mo_348574.IsBetaStructure ⊥ τξ := by
    refine ⟨inferInstance, ⟨inferInstance, inferInstance⟩, bot_le,
      fun x U _ hx => ⟨{x}, @isOpen_discrete (OnePoint ℕ) ⊥ hd {x}, Set.mem_singleton x, ?_⟩⟩
    exact closure_singleton.subset.trans (Set.singleton_subset_iff.mpr hx)
  obtain ⟨⟨_, hT2⟩, _, _⟩ := h (OnePoint ℕ) ⊥ hbeta
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := hT2.t2 (OnePoint.infty_ne_coe (0 : ℕ))
  have hu' : uᶜ.Finite := by
    rcases open_cofinite u hu with hem | hfin
    · rw [hem] at hxu
      exact absurd hxu (Set.notMem_empty _)
    · exact hfin
  have hv' : vᶜ.Finite := by
    rcases open_cofinite v hv with hem | hfin
    · rw [hem] at hyv
      exact absurd hyv (Set.notMem_empty _)
    · exact hfin
  have hsub : (Set.univ : Set (OnePoint ℕ)) ⊆ uᶜ ∪ vᶜ := by
    intro z _
    by_cases hz : z ∈ u
    · exact Or.inr fun hzv => Set.disjoint_left.mp huv hz hzv
    · exact Or.inl hz
  exact Set.infinite_univ ((hu'.union hv').subset hsub)
