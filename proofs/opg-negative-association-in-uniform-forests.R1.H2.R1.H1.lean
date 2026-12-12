import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1
-- Step opg-negative-association-in-uniform-forests.R1.H2.R1.H1: hypothesis H1 of reduction opg-negative-association-in-uniform-forests.R1.H2.R1
-- Credit: @ehsanmok

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests in
theorem OMA.addBridge {V : Type} (G : SimpleGraph V) (b : Sym2 V) (hb : G.IsBridge b)
    (F : Set (Sym2 V)) (hF : F ⊆ (G.deleteEdges {b}).edgeSet)
    (hac : (fromEdgeSet F).IsAcyclic) : (fromEdgeSet (insert b F)).IsAcyclic := by
  induction b using Sym2.ind with
  | _ u v =>
    rw [isBridge_iff] at hb
    have hle : fromEdgeSet F ≤ G.deleteEdges {s(u, v)} :=
      (fromEdgeSet_mono hF).trans (fromEdgeSet_edgeSet _).le
    have hnr : ¬ (fromEdgeSet F).Reachable u v := fun h => hb (h.mono hle)
    have h2 := hac.sup_edge_of_not_reachable hnr
    have e : fromEdgeSet (insert s(u, v) F) = fromEdgeSet F ⊔ edge u v := by
      rw [edge, ← fromEdgeSet_union, Set.union_singleton]
    rw [e]
    exact h2

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests in
theorem OMA.solution : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1.H1 := by
  intro V _ G b hbG hb S hbS
  have hfin : ∀ T : Set (Set (Sym2 V)), T.Finite := fun T => Set.toFinite T
  have hE : (G.deleteEdges {b}).edgeSet = G.edgeSet \ {b} := edgeSet_deleteEdges _
  -- the forests containing `insert b S` are the image of the forests of `G - b` containing `S`
  have himg : {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ insert b S ⊆ F}
      = (insert b) '' {F : Set (Sym2 V) | F ⊆ (G.deleteEdges {b}).edgeSet ∧
          (fromEdgeSet F).IsAcyclic ∧ S ⊆ F} := by
    ext F
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hbF : b ∈ F := h3 (Set.mem_insert _ _)
      refine ⟨F \ {b}, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hE]
        exact Set.sdiff_subset_sdiff_left h1
      · exact h2.anti (fromEdgeSet_mono Set.sdiff_subset)
      · intro x hx
        refine ⟨h3 (Set.mem_insert_of_mem _ hx), ?_⟩
        intro hxb
        exact hbS (hxb ▸ hx)
      · rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hbF]
    · rintro ⟨F', ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨?_, OMA.addBridge G b hb F' h1 h2, Set.insert_subset_insert h3⟩
      rw [hE] at h1
      exact Set.insert_subset hbG (h1.trans Set.sdiff_subset)
  have hinj : Set.InjOn (insert b) {F : Set (Sym2 V) | F ⊆ (G.deleteEdges {b}).edgeSet ∧
          (fromEdgeSet F).IsAcyclic ∧ S ⊆ F} := by
    rintro F1 ⟨h1, -, -⟩ F2 ⟨h2, -, -⟩ h
    rw [hE] at h1 h2
    have hb1 : b ∉ F1 := fun hx => (h1 hx).2 rfl
    have hb2 : b ∉ F2 := fun hx => (h2 hx).2 rfl
    have h' : insert b F1 = insert b F2 := h
    rw [← Set.insert_sdiff_self_of_notMem hb1, ← Set.insert_sdiff_self_of_notMem hb2, h']
  have hsecond : numForests G (insert b S) = numForests (G.deleteEdges {b}) S := by
    unfold numForests
    rw [himg, Set.InjOn.ncard_image hinj]
  have hsplit : {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}
      = {F : Set (Sym2 V) | F ⊆ (G.deleteEdges {b}).edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}
        ∪ {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ insert b S ⊆ F} := by
    ext F
    simp only [Set.mem_union, Set.mem_ofPred_eq, hE]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hbF : b ∈ F
      · exact Or.inr ⟨h1, h2, Set.insert_subset hbF h3⟩
      · exact Or.inl ⟨fun x hx => ⟨h1 hx, fun hxb => hbF (hxb ▸ hx)⟩, h2, h3⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1.trans Set.sdiff_subset, h2, h3⟩
      · exact ⟨h1, h2, (Set.subset_insert _ _).trans h3⟩
  have hdisj : Disjoint
      {F : Set (Sym2 V) | F ⊆ (G.deleteEdges {b}).edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S ⊆ F}
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ insert b S ⊆ F} := by
    rw [Set.disjoint_left]
    rintro F ⟨h1, -, -⟩ ⟨-, -, h3⟩
    rw [hE] at h1
    exact (h1 (h3 (Set.mem_insert _ _))).2 rfl
  refine ⟨?_, hsecond⟩
  have hunion := Set.ncard_union_eq hdisj (hfin _) (hfin _)
  rw [← hsplit] at hunion
  have hC : numForests G S = numForests (G.deleteEdges {b}) S + numForests G (insert b S) :=
    hunion
  rw [hC, hsecond]
  ring
