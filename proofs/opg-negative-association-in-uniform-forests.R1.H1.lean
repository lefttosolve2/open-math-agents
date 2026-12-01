import OMAReductions.R_opg_negative_association_in_uniform_forests_R1

-- Credit: @dogaozden

open OMA.S_opg_negative_association_in_uniform_forests

theorem OMA.NegAssocForest.count {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (S : Set (Sym2 V)) (hS : S ⊆ G.edgeSet) :
    numForests G S = 2 ^ (G.edgeSet \ S).ncard := by
  classical
  have hset : {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsAcyclic ∧ S ⊆ F}
      = (fun F => F ∪ S) '' 𝒫 (G.edgeSet \ S) := by
    ext F
    simp only [Set.mem_setOf_eq, Set.mem_image, Set.mem_powerset_iff]
    constructor
    · rintro ⟨hFE, -, hSF⟩
      exact ⟨F \ S, Set.diff_subset_diff_left hFE, Set.diff_union_of_subset hSF⟩
    · rintro ⟨T, hT, rfl⟩
      have hTE : T ⊆ G.edgeSet := hT.trans Set.diff_subset
      refine ⟨Set.union_subset hTE hS, ?_, Set.subset_union_right⟩
      apply hG.anti
      calc SimpleGraph.fromEdgeSet (T ∪ S) ≤ SimpleGraph.fromEdgeSet G.edgeSet :=
            SimpleGraph.fromEdgeSet_mono (Set.union_subset hTE hS)
        _ = G := SimpleGraph.fromEdgeSet_edgeSet G
  unfold numForests
  rw [hset, Set.ncard_image_of_injOn, Set.ncard_powerset]
  intro A hA B hB hAB
  have hAB' : A ∪ S = B ∪ S := hAB
  have hA' : A ⊆ G.edgeSet \ S := hA
  have hB' : B ⊆ G.edgeSet \ S := hB
  ext x
  constructor
  · intro hx
    have : x ∈ B ∪ S := hAB' ▸ Or.inl hx
    rcases this with h | h
    · exact h
    · exact absurd h (hA' hx).2
  · intro hx
    have : x ∈ A ∪ S := hAB'.symm ▸ Or.inl hx
    rcases this with h | h
    · exact h
    · exact absurd h (hB' hx).2

theorem OMA.R_opg_negative_association_in_uniform_forests_R1.H1_holds : OMA.R_opg_negative_association_in_uniform_forests_R1.H1 := by
  intro V _ G e f he hf hef hG
  classical
  have hpair : ({e, f} : Set (Sym2 V)) ⊆ G.edgeSet :=
    Set.insert_subset_iff.2 ⟨he, Set.singleton_subset_iff.2 hf⟩
  rw [OMA.NegAssocForest.count G hG _ hpair, OMA.NegAssocForest.count G hG _ (Set.empty_subset _),
    OMA.NegAssocForest.count G hG _ (Set.singleton_subset_iff.2 he),
    OMA.NegAssocForest.count G hG _ (Set.singleton_subset_iff.2 hf)]
  have h2 : ({e, f} : Set (Sym2 V)).ncard = 2 := Set.ncard_pair hef
  have hm : 2 ≤ G.edgeSet.ncard := h2 ▸ Set.ncard_le_ncard hpair
  rw [Set.ncard_diff hpair, h2, Set.diff_empty, Set.ncard_diff_singleton_of_mem he,
    Set.ncard_diff_singleton_of_mem hf, ← pow_add, ← pow_add]
  apply le_of_eq
  congr 1
  omega
