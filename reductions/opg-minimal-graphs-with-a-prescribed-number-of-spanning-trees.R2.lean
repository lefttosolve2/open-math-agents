import OMAStatements.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

-- Reduction opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R2 of Minimal graphs with a prescribed number of spanning trees
-- Credit: @zhongyuhaole
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R2

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

/-- Number of spanning 2-forests of `G` separating `u` and `v`, i.e. the spanning-tree count
of the contraction `G / uv`. -/
private noncomputable def numTwoForests {k : ℕ} (G : SimpleGraph (Fin k)) (u v : Fin k) : ℕ :=
  {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard

private lemma edgeSet_fromEdgeSet_of_sub {k : ℕ} {G : SimpleGraph (Fin k)}
    {S : Set (Sym2 (Fin k))} (hS : S ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet S).edgeSet = S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨fun h => h.1, fun h => ⟨h, by simpa using G.not_isDiag_of_mem_edgeSet (hS h)⟩⟩

private lemma edgeSet_fromEdgeSet_insert_of_sub {k : ℕ} {G : SimpleGraph (Fin k)}
    {S : Set (Sym2 (Fin k))} (hS : S ⊆ G.edgeSet) {u v : Fin k} (huv : u ≠ v) :
    (SimpleGraph.fromEdgeSet (insert s(u, v) S)).edgeSet = insert s(u, v) S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rcases h with rfl | he
  · simpa [Sym2.mk_isDiag_iff] using huv
  · simpa using G.not_isDiag_of_mem_edgeSet (hS he)

private lemma walk_preserves_reach_or {k : ℕ} {F : Set (Sym2 (Fin k))} {u v : Fin k}
    {a b : Fin k}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) F)).Walk a b) :
    ((SimpleGraph.fromEdgeSet F).Reachable u a ∨ (SimpleGraph.fromEdgeSet F).Reachable v a) →
    ((SimpleGraph.fromEdgeSet F).Reachable u b ∨ (SimpleGraph.fromEdgeSet F).Reachable v b) := by
  induction w with
  | nil => exact id
  | @cons x y z hxy w' ih =>
    intro hx
    apply ih
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    rcases hxy.1 with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr (SimpleGraph.Reachable.refl y)
      · exact Or.inl (SimpleGraph.Reachable.refl y)
    · have hadj : (SimpleGraph.fromEdgeSet F).Adj x y := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩
      exact hx.elim (fun h => Or.inl (h.trans hadj.reachable))
        (fun h => Or.inr (h.trans hadj.reachable))

private lemma walk_crossing_edge {k : ℕ} {T₀ F : Set (Sym2 (Fin k))} {u a b : Fin k}
    (w : (SimpleGraph.fromEdgeSet T₀).Walk a b)
    (ha : (SimpleGraph.fromEdgeSet F).Reachable u a)
    (hb : ¬ (SimpleGraph.fromEdgeSet F).Reachable u b) :
    ∃ x y : Fin k, x ≠ y ∧ s(x, y) ∈ T₀ ∧
      (SimpleGraph.fromEdgeSet F).Reachable u x ∧
      ¬ (SimpleGraph.fromEdgeSet F).Reachable u y := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons x y z hxy w' ih =>
    by_cases hy : (SimpleGraph.fromEdgeSet F).Reachable u y
    · exact ih hy hb
    · rw [SimpleGraph.fromEdgeSet_adj] at hxy
      exact ⟨x, y, hxy.2, hxy.1, ha, hy⟩

open Classical in
private lemma numTwoForests_le_mul_numSpanningTrees {k : ℕ} (G : SimpleGraph (Fin k))
    (u v : Fin k) (huv : u ≠ v) (hpos : 0 < numSpanningTrees G) :
    numTwoForests G u v ≤ k * numSpanningTrees G := by
  let Trees := {T : Set (Sym2 (Fin k)) | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let TwoF := {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}
  have hT_ne : Trees.Nonempty := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨T₀, hT₀_sub, hT₀_tree⟩ := hT_ne
  have hT₀_edge : (SimpleGraph.fromEdgeSet T₀).edgeSet = T₀ := edgeSet_fromEdgeSet_of_sub hT₀_sub
  have hT₀_card_le : Fintype.card T₀ ≤ k := by
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hT₀_tree).2
    rw [hT₀_edge, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega
  have hex : ∀ F : TwoF, ∃ e : T₀, e.1 ∉ F.1 ∧ insert e.1 F.1 ∈ Trees := by
    intro ⟨F, hF_sub, hF_not, hF_tree⟩
    let H := SimpleGraph.fromEdgeSet F
    let H' := SimpleGraph.fromEdgeSet (insert s(u, v) F)
    have hle : H ≤ H' := fun a b hab => by
      rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
      exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
    have hnot_reach : ¬ H.Reachable u v := by
      intro hreach
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      have hadj' : H'.Adj u v := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv⟩
      have hp1 : (p.mapLe hle).IsPath := hp.map (f := SimpleGraph.Hom.ofLE hle) (fun _ _ h => h)
      have hp2 : (SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huv])
      have heq : p.mapLe hle = SimpleGraph.Walk.cons hadj' SimpleGraph.Walk.nil :=
        (hF_tree.existsUnique_path u v).unique hp1 hp2
      have hmem : s(u, v) ∈ (p.mapLe hle).edges := by rw [heq]; simp
      have hmem' : s(u, v) ∈ p.edges := by
        simpa [SimpleGraph.Walk.edges_map] using hmem
      exact hF_not ((SimpleGraph.edgeSet_fromEdgeSet F ▸ p.edges_subset_edgeSet hmem').1)
    have hcov : ∀ z : Fin k, H.Reachable u z ∨ H.Reachable v z := by
      intro z
      obtain ⟨w⟩ := hF_tree.connected u z
      exact walk_preserves_reach_or w (Or.inl (SimpleGraph.Reachable.refl u))
    obtain ⟨w₀⟩ := hT₀_tree.connected u v
    obtain ⟨x, y, hxy_ne, hxy_mem, hux, hnuy⟩ :=
      walk_crossing_edge w₀ (SimpleGraph.Reachable.refl u) hnot_reach
    have hvy : H.Reachable v y := (hcov y).resolve_left hnuy
    have hxy_not : s(x, y) ∉ F := by
      intro hmem
      have hadj : H.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy_ne⟩
      exact hnuy (hux.trans hadj.reachable)
    let H'' := SimpleGraph.fromEdgeSet (insert s(x, y) F)
    have hle'' : H ≤ H'' := fun a b hab => by
      rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
      exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
    have huv'' : H''.Reachable u v := by
      have h1 : H''.Reachable u x := hux.map (SimpleGraph.Hom.ofLE hle'')
      have h2 : H''.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, hxy_ne⟩
      have h3 : H''.Reachable y v := hvy.symm.map (SimpleGraph.Hom.ofLE hle'')
      exact (h1.trans h2.reachable).trans h3
    have hconn'' : H''.Connected := by
      have : Nonempty (Fin k) := ⟨u⟩
      refine ⟨fun a b => ?_⟩
      have ha : H''.Reachable u a := (hcov a).elim
        (fun h => h.map (SimpleGraph.Hom.ofLE hle''))
        (fun h => huv''.trans (h.map (SimpleGraph.Hom.ofLE hle'')))
      have hb : H''.Reachable u b := (hcov b).elim
        (fun h => h.map (SimpleGraph.Hom.ofLE hle''))
        (fun h => huv''.trans (h.map (SimpleGraph.Hom.ofLE hle'')))
      exact ha.symm.trans hb
    have htree'' : H''.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn'', ?_⟩
      have hcard' := (SimpleGraph.isTree_iff_connected_and_card.mp hF_tree).2
      have he1 : H'.edgeSet = insert s(u, v) F := edgeSet_fromEdgeSet_insert_of_sub hF_sub huv
      have he2 : H''.edgeSet = insert s(x, y) F := edgeSet_fromEdgeSet_insert_of_sub hF_sub hxy_ne
      rw [he1, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hF_not (Set.toFinite F)] at hcard'
      rw [he2, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hxy_not (Set.toFinite F)]
      exact hcard'
    have hsub'' : insert s(x, y) F ⊆ G.edgeSet :=
      Set.insert_subset (hT₀_sub hxy_mem) hF_sub
    exact ⟨⟨s(x, y), hxy_mem⟩, hxy_not, ⟨hsub'', htree''⟩⟩
  choose f hf_not hf_mem using hex
  let φ : TwoF → T₀ × Trees := fun F => (f F, ⟨insert (f F).1 F.1, hf_mem F⟩)
  have hφ_inj : Function.Injective φ := by
    intro F₁ F₂ h
    have he : f F₁ = f F₂ := congrArg Prod.fst h
    have hs : insert (f F₁).1 F₁.1 = insert (f F₂).1 F₂.1 :=
      congrArg (fun p => p.2.1) h
    apply Subtype.ext
    have h1 : (insert (f F₁).1 F₁.1) \ {(f F₁).1} = F₁.1 :=
      Set.insert_sdiff_self_of_notMem (hf_not F₁)
    have h2 : (insert (f F₂).1 F₂.1) \ {(f F₂).1} = F₂.1 :=
      Set.insert_sdiff_self_of_notMem (hf_not F₂)
    rw [← h1, ← h2, hs, he]
  have hcard_le : Fintype.card TwoF ≤ Fintype.card T₀ * Fintype.card Trees := by
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective φ hφ_inj
  have h1 : numTwoForests G u v = Fintype.card TwoF := by
    unfold numTwoForests
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have h2 : numSpanningTrees G = Fintype.card Trees := by
    unfold numSpanningTrees
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [h1, h2]
  exact hcard_le.trans (Nat.mul_le_mul_right _ hT₀_card_le)

private def pathGraph (t : ℕ) : SimpleGraph (Fin (t + 1)) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private def pathEdge (t : ℕ) (i : Fin t) : Sym2 (Fin (t + 1)) :=
  s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)

private lemma pathEdge_mem (t : ℕ) (i : Fin t) : pathEdge t i ∈ (pathGraph t).edgeSet := by
  show (pathGraph t).Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  exact Or.inl rfl

private lemma pathEdge_inj (t : ℕ) : Function.Injective (pathEdge t) := by
  intro i j h
  unfold pathEdge at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hv := congrArg Fin.val h1
    dsimp at hv
    exact Fin.ext hv
  · have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    dsimp at hv1 hv2
    omega

open Classical in
private lemma pathGraph_edgeSet_ncard (t : ℕ) : (pathGraph t).edgeSet.ncard = t := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (Fintype.card_of_bijective (f := fun i : Fin t =>
      (⟨pathEdge t i, pathEdge_mem t i⟩ : (pathGraph t).edgeSet)) ⟨?_, ?_⟩).symm.trans
    (Fintype.card_fin t)
  · intro i j h
    exact pathEdge_inj t (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : (pathGraph t).Adj a b := he
      rcases hadj with h | h
      · refine ⟨⟨a.val, by omega⟩, Subtype.ext ?_⟩
        unfold pathEdge
        exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext h⟩)
      · refine ⟨⟨b.val, by omega⟩, Subtype.ext ?_⟩
        unfold pathEdge
        exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext h⟩)

private lemma pathGraph_isTree (t : ℕ) : (pathGraph t).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have hreach : ∀ m : ℕ, ∀ hm : m < t + 1,
        (pathGraph t).Reachable ⟨0, by omega⟩ ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        have hstep : (pathGraph t).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := Or.inl rfl
        exact (ih (by omega)).trans hstep.reachable
    refine ⟨fun a b => (hreach a.val a.isLt).symm.trans (hreach b.val b.isLt)⟩
  · rw [Nat.card_coe_set_eq, pathGraph_edgeSet_ncard t, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma numSpanningTrees_pathGraph (t : ℕ) : numSpanningTrees (pathGraph t) = 1 := by
  unfold numSpanningTrees
  have hset : {T : Set (Sym2 (Fin (t + 1))) |
      T ⊆ (pathGraph t).edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} =
      {(pathGraph t).edgeSet} := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hsub, htree⟩
      have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
      rw [edgeSet_fromEdgeSet_of_sub hsub, Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      have hle : (pathGraph t).edgeSet.ncard ≤ T.ncard := by
        rw [pathGraph_edgeSet_ncard t]; omega
      exact Set.eq_of_subset_of_ncard_le hsub hle (Set.toFinite _)
    · rintro rfl
      refine ⟨Set.Subset.rfl, ?_⟩
      simpa [SimpleGraph.fromEdgeSet_edgeSet] using pathGraph_isTree t
  rw [hset, Set.ncard_singleton]

open Classical in
private lemma numTwoForests_pathGraph (t : ℕ) (ht : 1 ≤ t) :
    numTwoForests (pathGraph t) ⟨0, by omega⟩ ⟨t, by omega⟩ = t := by
  let u0 : Fin (t + 1) := ⟨0, by omega⟩
  let ut : Fin (t + 1) := ⟨t, by omega⟩
  have hut : u0 ≠ ut := by intro h; have := congrArg Fin.val h; dsimp [u0, ut] at this; omega
  let TwoF := {F : Set (Sym2 (Fin (t + 1))) | F ⊆ (pathGraph t).edgeSet ∧ s(u0, ut) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u0, ut) F)).IsTree}
  have hmem_del : ∀ i : Fin t, (pathGraph t).edgeSet \ {pathEdge t i} ∈ TwoF := by
    intro i
    let F := (pathGraph t).edgeSet \ {pathEdge t i}
    have hF_sub : F ⊆ (pathGraph t).edgeSet := Set.sdiff_subset
    have hnot : s(u0, ut) ∉ F := by
      intro h
      have hadj : (pathGraph t).Adj u0 ut := h.1
      have hne : s(u0, ut) ≠ pathEdge t i := h.2
      rcases hadj with h1 | h1
      · have ht1 : t = 1 := by dsimp [u0, ut] at h1; omega
        have hi0 : i.val = 0 := by omega
        apply hne
        unfold pathEdge
        exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by dsimp [u0]; omega), Fin.ext (by dsimp [ut]; omega)⟩)
      · dsimp [u0, ut] at h1; omega
    let H := SimpleGraph.fromEdgeSet (insert s(u0, ut) F)
    have hconn : H.Connected := by
      have hadj_lo : ∀ m : ℕ, ∀ hm : m < i.val,
          H.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
        intro m hm
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨Set.mem_insert_of_mem _ ⟨Or.inl rfl, ?_⟩,
          by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
        intro heq
        have h' : pathEdge t ⟨m, by omega⟩ = pathEdge t i := heq
        have := congrArg Fin.val (pathEdge_inj t h')
        dsimp at this; omega
      have hadj_hi : ∀ m : ℕ, ∀ hm1 : i.val < m, ∀ hm2 : m < t,
          H.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
        intro m hm1 hm2
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨Set.mem_insert_of_mem _ ⟨Or.inl rfl, ?_⟩,
          by intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
        intro heq
        have h' : pathEdge t ⟨m, by omega⟩ = pathEdge t i := heq
        have := congrArg Fin.val (pathEdge_inj t h')
        dsimp at this; omega
      have hreach_lo : ∀ m : ℕ, ∀ hm : m ≤ i.val, H.Reachable u0 ⟨m, by omega⟩ := by
        intro m
        induction m with
        | zero => intro _; exact SimpleGraph.Reachable.refl u0
        | succ m ih =>
          intro hm
          exact (ih (by omega)).trans (hadj_lo m (by omega)).reachable
      have hreach_hi : ∀ d : ℕ, ∀ hd : d ≤ t - (i.val + 1),
          H.Reachable ut ⟨t - d, by omega⟩ := by
        intro d
        induction d with
        | zero => intro _; exact SimpleGraph.Reachable.refl ut
        | succ d ih =>
          intro hd
          have hstep : H.Adj ⟨t - (d + 1), by omega⟩ ⟨t - d, by omega⟩ := by
            have h1 := hadj_hi (t - (d + 1)) (by omega) (by omega)
            have hfin : (⟨t - (d + 1) + 1, by omega⟩ : Fin (t + 1)) = ⟨t - d, by omega⟩ := by
              exact Fin.ext (by dsimp; omega)
            rw [hfin] at h1
            exact h1
          exact (ih (by omega)).trans hstep.symm.reachable
      have h0t : H.Adj u0 ut := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, hut⟩
      have hall : ∀ a : Fin (t + 1), H.Reachable u0 a := by
        intro a
        by_cases ha : a.val ≤ i.val
        · exact hreach_lo a.val ha
        · have h := hreach_hi (t - a.val) (by omega)
          have hfin : (⟨t - (t - a.val), by omega⟩ : Fin (t + 1)) = a := Fin.ext (by dsimp; omega)
          rw [hfin] at h
          exact h0t.reachable.trans h
      refine ⟨fun a b => (hall a).symm.trans (hall b)⟩
    have htree : H.IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn, ?_⟩
      rw [edgeSet_fromEdgeSet_insert_of_sub hF_sub hut, Nat.card_coe_set_eq,
        Set.ncard_insert_of_notMem hnot (Set.toFinite _),
        Set.ncard_sdiff_singleton_of_mem (pathEdge_mem t i),
        pathGraph_edgeSet_ncard t, Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    exact ⟨hF_sub, hnot, htree⟩
  unfold numTwoForests
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (Fintype.card_of_bijective (f := fun i : Fin t =>
      (⟨(pathGraph t).edgeSet \ {pathEdge t i}, hmem_del i⟩ : TwoF)) ⟨?_, ?_⟩).symm.trans
    (Fintype.card_fin t)
  · intro i j hij
    have hset : (pathGraph t).edgeSet \ {pathEdge t i} = (pathGraph t).edgeSet \ {pathEdge t j} :=
      congrArg Subtype.val hij
    have hmem : pathEdge t i ∈ (pathGraph t).edgeSet \ {pathEdge t j} → False := by
      rw [← hset]; simp
    have : pathEdge t i = pathEdge t j := by
      by_contra hne
      exact hmem ⟨pathEdge_mem t i, hne⟩
    exact pathEdge_inj t this
  · rintro ⟨F, hF_sub, hF_not, hF_tree⟩
    have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp hF_tree).2
    rw [edgeSet_fromEdgeSet_insert_of_sub hF_sub hut, Nat.card_coe_set_eq,
      Set.ncard_insert_of_notMem hF_not (Set.toFinite _),
      Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    have hF_ncard : F.ncard = t - 1 := by omega
    have hdiff_ncard : ((pathGraph t).edgeSet \ F).ncard = 1 := by
      have h := Set.ncard_sdiff_add_ncard_of_subset hF_sub (Set.toFinite _)
      rw [pathGraph_edgeSet_ncard t, hF_ncard] at h
      omega
    obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hdiff_ncard
    have he_mem : e ∈ (pathGraph t).edgeSet := by
      have : e ∈ (pathGraph t).edgeSet \ F := by rw [he_eq]; exact Set.mem_singleton e
      exact this.1
    have hF_eq : F = (pathGraph t).edgeSet \ {e} := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · intro hx
        refine ⟨hF_sub hx, ?_⟩
        intro hxe
        have : e ∈ (pathGraph t).edgeSet \ F := by rw [he_eq]; exact Set.mem_singleton e
        exact this.2 (hxe ▸ hx)
      · rintro ⟨hx, hne⟩
        by_contra hnx
        have : x ∈ (pathGraph t).edgeSet \ F := ⟨hx, hnx⟩
        rw [he_eq, Set.mem_singleton_iff] at this
        exact hne this
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : (pathGraph t).Adj a b := he_mem
      rcases hadj with h | h
      · refine ⟨⟨a.val, by omega⟩, Subtype.ext ?_⟩
        have hpe : pathEdge t ⟨a.val, by omega⟩ = s(a, b) := by
          unfold pathEdge
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext h⟩)
        show (pathGraph t).edgeSet \ {pathEdge t ⟨a.val, by omega⟩} = F
        rw [hpe, hF_eq]
      · refine ⟨⟨b.val, by omega⟩, Subtype.ext ?_⟩
        have hpe : pathEdge t ⟨b.val, by omega⟩ = s(a, b) := by
          unfold pathEdge
          exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext h⟩)
        show (pathGraph t).edgeSet \ {pathEdge t ⟨b.val, by omega⟩} = F
        rw [hpe, hF_eq]

private lemma exists_subset_prod_in_interval (a : ℕ → ℕ)
    (h0 : 2 ≤ a 0) (hinc : ∀ j : ℕ, a j < a (j + 1)) (h2 : ∀ j : ℕ, a (j + 1) ≤ 2 * a j)
    (X : ℕ) (hX : a 0 * a 1 * a 2 < X) :
    ∃ I : Finset ℕ, 3 ≤ I.card ∧ X ≤ ∏ j ∈ I, a j ∧ ∏ j ∈ I, a j < 2 * X := by
  classical
  have hge2 : ∀ j : ℕ, 2 ≤ a j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih => exact le_of_lt (lt_of_le_of_lt ih (hinc j))
  have hge_idx : ∀ j : ℕ, j + 2 ≤ a j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih => have := hinc j; omega
  let P : ℕ → ℕ := fun m => ∏ j ∈ Finset.range m, a j
  have hP_ge_pow : ∀ m : ℕ, 2 ^ m ≤ P m := by
    intro m
    induction m with
    | zero => simp [P]
    | succ m ih =>
      simp only [P, Finset.prod_range_succ, pow_succ]
      exact Nat.mul_le_mul ih (hge2 m)
  have hP_pos : ∀ m : ℕ, 0 < P m := fun m => lt_of_lt_of_le (by positivity) (hP_ge_pow m)
  have hP_ex : ∃ m : ℕ, X ≤ P m := ⟨X, le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (hP_ge_pow X)⟩
  let m := Nat.find hP_ex
  have hm_ge : X ≤ P m := Nat.find_spec hP_ex
  have hP3 : P 3 = a 0 * a 1 * a 2 := by
    simp [P, Finset.prod_range_succ, mul_assoc]
  have hm_gt3 : 3 < m := by
    by_contra hle
    have hm3 : m ≤ 3 := Nat.le_of_not_lt hle
    have hPm3 : P m ≤ P 3 := by
      have hmono : ∀ u v : ℕ, u ≤ v → P u ≤ P v := by
        intro u v huv
        induction huv with
        | refl => exact le_rfl
        | @step w _ ih =>
          simp only [P, Finset.prod_range_succ]
          exact le_trans ih (Nat.le_mul_of_pos_right _ (by have := hge2 w; omega))
      exact hmono m 3 hm3
    omega
  have hm_prev : P (m - 1) < X := Nat.lt_of_not_ge (Nat.find_min hP_ex (by omega : m - 1 < m))
  let B : ℕ → ℕ := fun k => P (m - 2) * a k
  have hB_start : B (m - 2) < X := by
    have heq : B (m - 2) = P (m - 1) := by
      dsimp [B, P]
      have hsub : m - 1 = (m - 2) + 1 := by omega
      rw [hsub, Finset.prod_range_succ]
    rw [heq]; exact hm_prev
  have hB_ex : ∃ k : ℕ, m - 2 ≤ k ∧ X ≤ B k := by
    refine ⟨max (m - 2) X, le_max_left _ _, ?_⟩
    have h1 : X ≤ a (max (m - 2) X) := by
      have := hge_idx (max (m - 2) X)
      have := le_max_right (m - 2) X
      omega
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (hP_pos (m - 2)))
  let k := Nat.find hB_ex
  have hk_spec : m - 2 ≤ k ∧ X ≤ B k := Nat.find_spec hB_ex
  have hk_gt : m - 2 < k := by
    by_contra hle
    have hkeq : k = m - 2 := by omega
    rw [hkeq] at hk_spec
    omega
  have hk_prev : B (k - 1) < X := by
    have hmin := Nat.find_min hB_ex (by omega : k - 1 < k)
    push Not at hmin
    exact hmin (by omega)
  have hBk_lt : B k < 2 * X := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hstep : a k ≤ 2 * a (k - 1) := by rw [hk_eq]; exact h2 (k - 1)
    calc
      B k = P (m - 2) * a k := rfl
      _ ≤ P (m - 2) * (2 * a (k - 1)) := Nat.mul_le_mul_left _ hstep
      _ = 2 * B (k - 1) := by dsimp [B]; ring
      _ < 2 * X := by omega
  refine ⟨insert k (Finset.range (m - 2)), ?_, ?_, ?_⟩
  · have hnot : k ∉ Finset.range (m - 2) := by simp; omega
    rw [Finset.card_insert_of_notMem hnot, Finset.card_range]
    omega
  · have hnot : k ∉ Finset.range (m - 2) := by simp; omega
    rw [Finset.prod_insert hnot, mul_comm]
    exact hk_spec.2
  · have hnot : k ∉ Finset.range (m - 2) := by simp; omega
    rw [Finset.prod_insert hnot, mul_comm]
    exact hBk_lt

private lemma prod_dvd_of_pairwise_coprime (I : Finset ℕ) (a : ℕ → ℕ) (d : ℕ)
    (hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime (a i) (a j))
    (hdvd : ∀ j ∈ I, a j ∣ d) :
    (∏ j ∈ I, a j) ∣ d := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx_dvd : a x ∣ d := hdvd x (Finset.mem_insert_self x s)
    have hs_dvd : (∏ j ∈ s, a j) ∣ d := ih
      (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun j hj => hdvd j (Finset.mem_insert_of_mem hj))
    have hxcop : Nat.Coprime (a x) (∏ j ∈ s, a j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop x (Finset.mem_insert_self x s) j (Finset.mem_insert_of_mem hj)
          (fun h => hxs (h ▸ hj))
    exact hxcop.mul_dvd_of_dvd_of_dvd hx_dvd hs_dvd

private lemma crt_dvd_sub (I : Finset ℕ) (a b : ℕ → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Nat.Coprime (a i) (a j))
    (hcong : ∀ j ∈ I, b j * (∏ i ∈ I.erase j, a i) ≡ n [MOD a j])
    (hle : ∑ j ∈ I, b j * (∏ i ∈ I.erase j, a i) ≤ n) :
    (∏ j ∈ I, a j) ∣ (n - ∑ j ∈ I, b j * (∏ i ∈ I.erase j, a i)) := by
  classical
  apply prod_dvd_of_pairwise_coprime I a _ hcop
  intro j hj
  let M : ℕ → ℕ := fun i => ∏ l ∈ I.erase i, a l
  have hsum_mod : (∑ i ∈ I, b i * M i) ≡ b j * M j [MOD a j] := by
    rw [← Finset.add_sum_erase I _ hj]
    have hrest : (∑ i ∈ I.erase j, b i * M i) ≡ 0 [MOD a j] := by
      have hdvd : a j ∣ ∑ i ∈ I.erase j, b i * M i := by
        apply Finset.dvd_sum
        intro i hi
        have hij : j ∈ I.erase i := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hi).1.symm, hj⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem a hij) (b i)
      exact Nat.modEq_zero_iff_dvd.mpr hdvd
    simpa using (Nat.ModEq.refl (b j * M j)).add hrest
  have hmod : (∑ i ∈ I, b i * M i) ≡ n [MOD a j] := hsum_mod.trans (hcong j hj)
  exact (Nat.modEq_iff_dvd' hle).mp hmod

private lemma exists_mul_modEq_clean (a m n : ℕ) (hcop : Nat.Coprime m a) :
    ∃ x : ℕ, x * m ≡ n [MOD a] := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [Nat.coprime_zero_right] at hcop
    exact ⟨n, by simp [hcop]⟩
  · have hbez : (m : ℤ) * Nat.gcdA m a + (a : ℤ) * Nat.gcdB m a = 1 := by
      have h := Nat.gcd_eq_gcd_ab m a
      rw [hcop.gcd_eq_one] at h
      simpa using h.symm
    let r : ℤ := ((n : ℤ) * Nat.gcdA m a) % (a : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr ha0)
    refine ⟨r.toNat, ?_⟩
    rw [← Int.natCast_modEq_iff]
    push_cast
    rw [Int.toNat_of_nonneg hr0]
    have hr : r ≡ (n : ℤ) * Nat.gcdA m a [ZMOD (a : ℤ)] := Int.mod_modEq _ _
    calc
      r * (m : ℤ) ≡ ((n : ℤ) * Nat.gcdA m a) * (m : ℤ) [ZMOD (a : ℤ)] := hr.mul_right (m : ℤ)
      _ = (n : ℤ) * ((m : ℤ) * Nat.gcdA m a) := by ring
      _ = (n : ℤ) * (1 - (a : ℤ) * Nat.gcdB m a) := by congr 1; linarith
      _ = (n : ℤ) - (a : ℤ) * ((n : ℤ) * Nat.gcdB m a) := by ring
      _ ≡ (n : ℤ) [ZMOD (a : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨(n : ℤ) * Nat.gcdB m a, by ring⟩

/-- Gluing `r ≥ 3` two-terminal simple graphs in a cycle yields a simple graph whose
spanning-tree count is the CRT sum `∑_j F(G_j) ∏_{i ≠ j} τ(G_i)` on at most `∑_i k_i` vertices. -/
def H1 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (k : Fin r → ℕ) (G : ∀ i : Fin r, SimpleGraph (Fin (k i)))
    (u v : ∀ i : Fin r, Fin (k i)), (∀ i : Fin r, u i ≠ v i) →
    α (∑ j : Fin r,
        {F : Set (Sym2 (Fin (k j))) | F ⊆ (G j).edgeSet ∧ s(u j, v j) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u j, v j) F)).IsTree}.ncard *
        ∏ i ∈ Finset.univ.erase j, numSpanningTrees (G i)) ≤
      ∑ i : Fin r, k i

/-- Dense modular two-terminal coverage: for every `δ > 0`, there exists a Bertrand-dense
sequence of pairwise coprime moduli `a_j` (`2 ≤ a_0`, `a_j < a_{j+1} ≤ 2 a_j`) such that
every residue class modulo `a_j` is realized as the number of spanning 2-forests separating
two distinct terminals `u, v` modulo `a_j` for a simple graph `G` on at most `δ log a_j`
vertices with `numSpanningTrees G = a_j`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ a : ℕ → ℕ,
    2 ≤ a 0 ∧
    (∀ j : ℕ, a j < a (j + 1) ∧ a (j + 1) ≤ 2 * a j) ∧
    (∀ i j : ℕ, i ≠ j → Nat.Coprime (a i) (a j)) ∧
    (∀ j : ℕ, ∀ x : ℕ, ∃ (k : ℕ) (G : SimpleGraph (Fin k)) (u v : Fin k),
      u ≠ v ∧ (k : ℝ) ≤ δ * Real.log (a j : ℝ) ∧
      numSpanningTrees G = a j ∧
      {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard ≡ x [MOD a j])

open Filter Asymptotics in
theorem main : H1 → H2 →
    type_of% @OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.main := by
  classical
  intro hcycle hmod
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨a, ha0, hstep, hcop, hcov⟩ := hmod (ε / 5) (by positivity)
  have hinc : ∀ j : ℕ, a j < a (j + 1) := fun j => (hstep j).1
  have h2 : ∀ j : ℕ, a (j + 1) ≤ 2 * a j := fun j => (hstep j).2
  have hage2 : ∀ j : ℕ, 2 ≤ a j := by
    intro j
    induction j with
    | zero => exact ha0
    | succ j ih => exact le_of_lt (lt_of_le_of_lt ih (hinc j))
  have hlog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv_atTop : Tendsto (fun n : ℕ => (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
    have hlo : Real.log =o[atTop] (fun x : ℝ => x ^ (1 : ℝ)) :=
      isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)
    rw [Asymptotics.isLittleO_iff] at hlo
    rw [Filter.tendsto_atTop_atTop]
    intro C
    let M : ℝ := max C 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have h1 := hlo (show 0 < 1 / M by positivity)
    rw [Filter.eventually_atTop] at h1
    obtain ⟨R, hR⟩ := h1
    obtain ⟨N, hN⟩ := exists_nat_gt (max R 2)
    refine ⟨N, fun n hn => ?_⟩
    have hnR : R ≤ (n : ℝ) := le_trans (le_max_left R 2)
      (le_of_lt (lt_of_lt_of_le hN (by exact_mod_cast hn)))
    have hn2 : (2 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right R 2)
      (lt_of_lt_of_le hN (by exact_mod_cast hn))
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hbound := hR (n : ℝ) hnR
    simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hlog_pos,
      abs_of_pos (by linarith : (0 : ℝ) < n)] at hbound
    have hleM : M ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_left hbound hMpos.le
      have hcancel : M * (1 / M * (n : ℝ)) = (n : ℝ) := by field_simp
      linarith
    exact le_trans (le_max_left C 1) hleM
  let boundX : ℝ := ((a 0 * a 1 * a 2 + 2 : ℕ) : ℝ) * (ε / 2)
  filter_upwards [eventually_ge_atTop 3,
      hlog_atTop.eventually_ge_atTop (25 / ε),
      hdiv_atTop.eventually_ge_atTop boundX] with n hn3 hlog_big hdiv_big
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hεlog : 25 ≤ ε * Real.log (n : ℝ) := by
    have := (div_le_iff₀ hε).mp hlog_big
    linarith
  let Xr : ℝ := 2 * (n : ℝ) / (ε * Real.log (n : ℝ))
  have hXr_ge : ((a 0 * a 1 * a 2 + 2 : ℕ) : ℝ) ≤ Xr := by
    have hthis : ((a 0 * a 1 * a 2 + 2 : ℕ) : ℝ) * (ε / 2) ≤ (n : ℝ) / Real.log (n : ℝ) := hdiv_big
    dsimp [Xr]
    rw [le_div_iff₀ (mul_pos hε hlog_pos)]
    have hmul := mul_le_mul_of_nonneg_right hthis (mul_pos (by norm_num : (0 : ℝ) < 2) hlog_pos).le
    have hcancel : (n : ℝ) / Real.log (n : ℝ) * (2 * Real.log (n : ℝ)) = 2 * (n : ℝ) := by
      field_simp
    linarith
  let X : ℕ := Nat.ceil Xr
  have hX_ge : Xr ≤ (X : ℝ) := Nat.le_ceil Xr
  have hX_lt : (X : ℝ) < Xr + 1 := Nat.ceil_lt_add_one (by dsimp [Xr]; positivity)
  have hX_gt : a 0 * a 1 * a 2 < X := by
    have h1 : ((a 0 * a 1 * a 2 + 1 : ℕ) : ℝ) < (X : ℝ) := by
      push_cast at hXr_ge ⊢
      linarith
    exact_mod_cast (lt_of_le_of_lt
      (by push_cast; linarith : ((a 0 * a 1 * a 2 : ℕ) : ℝ) ≤ ((a 0 * a 1 * a 2 + 1 : ℕ) : ℝ)) h1)
  obtain ⟨I, hI_card, hA_ge, hA_lt⟩ := exists_subset_prod_in_interval a ha0 hinc h2 X hX_gt
  let A : ℕ := ∏ j ∈ I, a j
  have hA_pos : 0 < A := Finset.prod_pos fun j _ => by have := hage2 j; omega
  have hA_lt_n : (A : ℝ) < (n : ℝ) := by
    have h1 : (A : ℝ) < 2 * (X : ℝ) := by exact_mod_cast hA_lt
    have h2' : (2 : ℝ) * Xr = 4 * (n : ℝ) / (ε * Real.log (n : ℝ)) := by dsimp [Xr]; ring
    have h3 : 4 * (n : ℝ) / (ε * Real.log (n : ℝ)) ≤ 4 * (n : ℝ) / 25 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hεlog
    have h4 : (2 : ℝ) < 21 * (n : ℝ) / 25 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    linarith
  have hlogA_lt : Real.log (A : ℝ) < Real.log (n : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hA_pos) hA_lt_n
  have hex_block : ∀ j : I, ∃ (k : ℕ) (G : SimpleGraph (Fin k)) (u v : Fin k),
      u ≠ v ∧ (k : ℝ) ≤ (ε / 5) * Real.log (a j.1 : ℝ) ∧
      numSpanningTrees G = a j.1 ∧
      numTwoForests G u v * (∏ i ∈ I.erase j.1, a i) ≡ n [MOD a j.1] := by
    intro ⟨j, hj⟩
    have hcop_j : Nat.Coprime (∏ i ∈ I.erase j, a i) (a j) :=
      Nat.Coprime.prod_left fun i hi =>
        hcop i j (Finset.mem_erase.mp hi).1
    obtain ⟨x, hx⟩ := exists_mul_modEq_clean (a j) (∏ i ∈ I.erase j, a i) n hcop_j
    obtain ⟨k, G, u, v, huv, hk, htau, htwo⟩ := hcov j x
    refine ⟨k, G, u, v, huv, hk, htau, ?_⟩
    exact (htwo.mul_right _).trans hx
  choose kB GB uB vB huvB hkB htauB hcongB using hex_block
  let r : ℕ := I.card
  let eI : Fin r ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let V : ℕ := ∑ j : I, kB j
  have hV_bound : (V : ℝ) ≤ (ε / 5) * Real.log (n : ℝ) := by
    have hlog_prod : ∑ j : I, Real.log (a j.1 : ℝ) = Real.log (A : ℝ) := by
      have hsum : ∑ j : I, Real.log (a j.1 : ℝ) = ∑ j ∈ I, Real.log (a j : ℝ) :=
        Finset.sum_coe_sort I (fun j => Real.log (a j : ℝ))
      rw [hsum]
      have hne : ∀ j ∈ I, (a j : ℝ) ≠ 0 := fun j _ => by
        exact_mod_cast (show a j ≠ 0 by have := hage2 j; omega)
      rw [← Real.log_prod hne]
      dsimp [A]
      push_cast
      rfl
    have h1 : (V : ℝ) ≤ (ε / 5) * Real.log (A : ℝ) := by
      dsimp [V]
      push_cast
      calc
        ∑ j : I, (kB j : ℝ) ≤ ∑ j : I, (ε / 5) * Real.log (a j.1 : ℝ) :=
          Finset.sum_le_sum fun j _ => hkB j
        _ = (ε / 5) * ∑ j : I, Real.log (a j.1 : ℝ) := by rw [Finset.mul_sum]
        _ = (ε / 5) * Real.log (A : ℝ) := by rw [hlog_prod]
    exact le_trans h1 (le_of_lt (mul_lt_mul_of_pos_left hlogA_lt (by positivity)))
  let bFun : ℕ → ℕ := fun j =>
    if hj : j ∈ I then numTwoForests (GB ⟨j, hj⟩) (uB ⟨j, hj⟩) (vB ⟨j, hj⟩) else 0
  let S : ℕ := ∑ j ∈ I, bFun j * ∏ i ∈ I.erase j, a i
  have hS_le : S ≤ V * A := by
    have hterm : ∀ j ∈ I, bFun j * ∏ i ∈ I.erase j, a i ≤
        (if hj : j ∈ I then kB ⟨j, hj⟩ else 0) * A := by
      intro j hj
      simp only [bFun, dif_pos hj]
      have hposG : 0 < numSpanningTrees (GB ⟨j, hj⟩) := by
        have h1 : numSpanningTrees (GB ⟨j, hj⟩) = a j := htauB ⟨j, hj⟩
        have h2' : 2 ≤ a j := hage2 j
        omega
      have h2f : numTwoForests (GB ⟨j, hj⟩) (uB ⟨j, hj⟩) (vB ⟨j, hj⟩) ≤
          kB ⟨j, hj⟩ * a j := by
        simpa [htauB ⟨j, hj⟩] using
          numTwoForests_le_mul_numSpanningTrees (GB ⟨j, hj⟩) (uB ⟨j, hj⟩) (vB ⟨j, hj⟩)
            (huvB ⟨j, hj⟩) hposG
      calc
        numTwoForests (GB ⟨j, hj⟩) (uB ⟨j, hj⟩) (vB ⟨j, hj⟩) * ∏ i ∈ I.erase j, a i
            ≤ (kB ⟨j, hj⟩ * a j) * ∏ i ∈ I.erase j, a i := Nat.mul_le_mul_right _ h2f
        _ = kB ⟨j, hj⟩ * (a j * ∏ i ∈ I.erase j, a i) := by ring
        _ = kB ⟨j, hj⟩ * A := by rw [Finset.mul_prod_erase I a hj]
    calc
      S ≤ ∑ j ∈ I, (if hj : j ∈ I then kB ⟨j, hj⟩ else 0) * A := Finset.sum_le_sum hterm
      _ = (∑ j ∈ I, if hj : j ∈ I then kB ⟨j, hj⟩ else 0) * A := by rw [Finset.sum_mul]
      _ = V * A := by
        congr 1
        rw [← Finset.sum_coe_sort I (fun j => if hj : j ∈ I then kB ⟨j, hj⟩ else 0)]
        refine Finset.sum_congr rfl fun j _ => by simp [j.2]
  have hSA_le_n : S + A ≤ n := by
    have hreal : ((S + A : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : ((S + A : ℕ) : ℝ) ≤ ((V : ℝ) + 1) * (A : ℝ) := by
        have hnat : S + A ≤ (V + 1) * A := by
          calc S + A ≤ V * A + A := Nat.add_le_add_right hS_le A
            _ = (V + 1) * A := by ring
        exact_mod_cast hnat
      have h2' : (A : ℝ) < 2 * (Xr + 1) := by
        have : (A : ℝ) < 2 * (X : ℝ) := by exact_mod_cast hA_lt
        linarith
      have h3 : ((V : ℝ) + 1) ≤ (ε / 5) * Real.log (n : ℝ) + 1 := by linarith
      have h4 : ((V : ℝ) + 1) * (A : ℝ) ≤ ((ε / 5) * Real.log (n : ℝ) + 1) * (2 * (Xr + 1)) := by
        apply mul_le_mul h3 h2'.le (by positivity) (by positivity)
      have hXr_eq : 2 * (Xr + 1) = 4 * (n : ℝ) / (ε * Real.log (n : ℝ)) + 2 := by
        dsimp [Xr]; ring
      have hprod_eq : ((ε / 5) * Real.log (n : ℝ) + 1) * (4 * (n : ℝ) / (ε * Real.log (n : ℝ)) + 2) =
          (4 / 5 : ℝ) * (n : ℝ) + 4 * (n : ℝ) / (ε * Real.log (n : ℝ)) +
          (2 / 5 : ℝ) * (ε * Real.log (n : ℝ)) + 2 := by
        have hne : ε * Real.log (n : ℝ) ≠ 0 := ne_of_gt (mul_pos hε hlog_pos)
        field_simp
        ring
      have hterm2 : 4 * (n : ℝ) / (ε * Real.log (n : ℝ)) ≤ (4 / 25 : ℝ) * (n : ℝ) := by
        rw [div_le_iff₀ (mul_pos hε hlog_pos)]
        nlinarith
      have hterm3 : (2 / 5 : ℝ) * (ε * Real.log (n : ℝ)) + 2 ≤ (1 / 25 : ℝ) * (n : ℝ) := by
        have ha1 : 3 ≤ a 1 := by
          have h01 : a 0 < a 1 := hinc 0
          omega
        have ha2 : 4 ≤ a 2 := by
          have h12 : a 1 < a 2 := hinc 1
          omega
        have hmul : 24 ≤ a 0 * a 1 * a 2 := by
          calc 24 = 2 * 3 * 4 := by norm_num
            _ ≤ a 0 * a 1 * a 2 := Nat.mul_le_mul (Nat.mul_le_mul ha0 ha1) ha2
        have h26 : (26 : ℝ) ≤ Xr := by
          have h26nat : (26 : ℝ) ≤ ((a 0 * a 1 * a 2 + 2 : ℕ) : ℝ) := by
            exact_mod_cast (show 26 ≤ a 0 * a 1 * a 2 + 2 by omega)
          exact le_trans h26nat hXr_ge
        have h26' : 26 * (ε * Real.log (n : ℝ)) ≤ 2 * (n : ℝ) :=
          (le_div_iff₀ (mul_pos hε hlog_pos)).mp h26
        linarith
      rw [hXr_eq, hprod_eq] at h4
      linarith [h1, h4, hterm2, hterm3]
    exact_mod_cast hreal
  have hS_le_n : S ≤ n := by omega
  have hAdvd : A ∣ (n - S) := crt_dvd_sub I a bFun n
    (fun i _ j _ hij => hcop i j hij)
    (fun j hj => by simpa [bFun, dif_pos hj] using hcongB ⟨j, hj⟩)
    hS_le_n
  let t : ℕ := (n - S) / A
  have ht_mul : t * A + S = n := by
    rw [Nat.div_mul_cancel hAdvd, Nat.sub_add_cancel hS_le_n]
  have ht_pos : 1 ≤ t := by
    have : A ≤ n - S := by omega
    exact (Nat.le_div_iff_mul_le hA_pos).mpr (by simpa using this)
  have ht_bound : (t : ℝ) ≤ (ε / 2) * Real.log (n : ℝ) := by
    have htA : t * A ≤ n := by omega
    have htA' : (t : ℝ) * (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast htA
    have hXrA : Xr ≤ (A : ℝ) := le_trans hX_ge (by exact_mod_cast hA_ge)
    have h1 : (t : ℝ) * Xr ≤ (n : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hXrA (by positivity)) htA'
    dsimp [Xr] at h1
    rw [mul_div_assoc', div_le_iff₀ (mul_pos hε hlog_pos)] at h1
    nlinarith
  -- Assemble the (r + 1)-block cycle cleanly via a bundled Fin.lastCases
  let BAll : Fin (r + 1) → Σ k : ℕ, SimpleGraph (Fin k) × Fin k × Fin k :=
    Fin.lastCases ⟨t + 1, pathGraph t, ⟨0, by omega⟩, ⟨t, by omega⟩⟩
      (fun i => ⟨kB (eI i), GB (eI i), uB (eI i), vB (eI i)⟩)
  let kAll : Fin (r + 1) → ℕ := fun idx => (BAll idx).1
  let GAll : ∀ idx : Fin (r + 1), SimpleGraph (Fin (kAll idx)) := fun idx => (BAll idx).2.1
  let uAll : ∀ idx : Fin (r + 1), Fin (kAll idx) := fun idx => (BAll idx).2.2.1
  let vAll : ∀ idx : Fin (r + 1), Fin (kAll idx) := fun idx => (BAll idx).2.2.2
  have hB_last : BAll (Fin.last r) = ⟨t + 1, pathGraph t, ⟨0, by omega⟩, ⟨t, by omega⟩⟩ :=
    Fin.lastCases_last
  have hB_cast : ∀ i : Fin r,
      BAll (Fin.castSucc i) = ⟨kB (eI i), GB (eI i), uB (eI i), vB (eI i)⟩ :=
    fun i => Fin.lastCases_castSucc i
  have huvAll : ∀ idx : Fin (r + 1), uAll idx ≠ vAll idx := by
    intro idx
    refine Fin.lastCases ?_ ?_ idx
    · dsimp only [kAll, uAll, vAll]
      rw [hB_last]
      intro h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    · intro i
      dsimp only [kAll, uAll, vAll]
      rw [hB_cast i]
      exact huvB (eI i)
  have htau_cast : ∀ i : Fin r, numSpanningTrees (GAll (Fin.castSucc i)) = a (eI i).1 := by
    intro i
    dsimp only [kAll, GAll]
    rw [hB_cast i]
    exact htauB (eI i)
  have htau_last : numSpanningTrees (GAll (Fin.last r)) = 1 := by
    dsimp only [kAll, GAll]
    rw [hB_last]
    exact numSpanningTrees_pathGraph t
  have h2f_cast : ∀ i : Fin r,
      numTwoForests (GAll (Fin.castSucc i)) (uAll (Fin.castSucc i)) (vAll (Fin.castSucc i)) =
        bFun (eI i).1 := by
    intro i
    dsimp only [kAll, GAll, uAll, vAll]
    rw [hB_cast i]
    simp only [bFun, dif_pos (eI i).2]
  have h2f_last :
      numTwoForests (GAll (Fin.last r)) (uAll (Fin.last r)) (vAll (Fin.last r)) = t := by
    dsimp only [kAll, GAll, uAll, vAll]
    rw [hB_last]
    exact numTwoForests_pathGraph t ht_pos
  have hprod_last : ∏ i ∈ Finset.univ.erase (Fin.last r), numSpanningTrees (GAll i) = A := by
    have herase : Finset.univ.erase (Fin.last r) = Finset.univ.map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Fin.castSuccEmb_apply,
        true_and]
      constructor
      · intro hx
        refine ⟨⟨x.val, by have := x.isLt; have : x.val ≠ r := fun h => hx (Fin.ext h); omega⟩,
          Fin.ext rfl⟩
      · rintro ⟨i, hi⟩
        rw [← hi]
        exact Fin.castSucc_ne_last i
    rw [herase, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, htau_cast]
    calc
      ∏ i : Fin r, a (eI i).1 = ∏ j : I, a j.1 := Fintype.prod_equiv eI _ _ (fun _ => rfl)
      _ = A := Finset.prod_coe_sort I a
  have hprod_cast : ∀ j : Fin r,
      ∏ i ∈ Finset.univ.erase (Fin.castSucc j), numSpanningTrees (GAll i) =
        ∏ l ∈ I.erase (eI j).1, a l := by
    intro j
    have hlast_mem : Fin.last r ∈ Finset.univ.erase (Fin.castSucc j) :=
      Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last j).symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hlast_mem, htau_last, one_mul]
    have herase : (Finset.univ.erase (Fin.castSucc j)).erase (Fin.last r) =
        (Finset.univ.erase j).map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨h1, h2⟩
        have hlt : x.val < r := by
          have := x.isLt
          have : x.val ≠ r := fun h => h1 (Fin.ext h)
          omega
        refine ⟨⟨x.val, hlt⟩, ?_, Fin.ext rfl⟩
        intro heq
        have hv : x.val = j.val := congrArg Fin.val heq
        exact h2 (Fin.ext hv)
      · rintro ⟨i, hij, hi⟩
        rw [← hi]
        exact ⟨Fin.castSucc_ne_last i, fun h => hij (Fin.castSucc_inj.mp h)⟩
    rw [herase, Finset.prod_map]
    simp only [Fin.castSuccEmb_apply, htau_cast]
    refine Finset.prod_bij (fun i _ => (eI i).1) ?_ ?_ ?_ ?_
    · intro i hi
      refine Finset.mem_erase.mpr ⟨?_, (eI i).2⟩
      intro heq
      exact (Finset.mem_erase.mp hi).1 (eI.injective (Subtype.ext heq))
    · intro i₁ _ i₂ _ h
      exact eI.injective (Subtype.ext h)
    · intro l hl
      obtain ⟨hl_ne, hl_mem⟩ := Finset.mem_erase.mp hl
      refine ⟨eI.symm ⟨l, hl_mem⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by simp⟩
      intro heq
      apply hl_ne
      have := congrArg (fun x => (eI x).1) heq
      simpa using this
    · intro _ _; rfl
  have hcycle_sum :
      (∑ j : Fin (r + 1), numTwoForests (GAll j) (uAll j) (vAll j) *
        ∏ i ∈ Finset.univ.erase j, numSpanningTrees (GAll i)) = n := by
    rw [Fin.sum_univ_castSucc, h2f_last, hprod_last]
    have hsum_cast :
        (∑ j : Fin r, numTwoForests (GAll (Fin.castSucc j)) (uAll (Fin.castSucc j)) (vAll (Fin.castSucc j)) *
          ∏ i ∈ Finset.univ.erase (Fin.castSucc j), numSpanningTrees (GAll i)) = S := by
      simp_rw [h2f_cast, hprod_cast]
      calc
        ∑ j : Fin r, bFun (eI j).1 * ∏ l ∈ I.erase (eI j).1, a l
            = ∑ j : I, bFun j.1 * ∏ l ∈ I.erase j.1, a l :=
          Fintype.sum_equiv eI _ _ (fun _ => rfl)
        _ = S := Finset.sum_coe_sort I (fun j => bFun j * ∏ l ∈ I.erase j, a l)
    rw [hsum_cast, add_comm]
    exact ht_mul
  have hsum_k : ∑ i : Fin (r + 1), kAll i = V + (t + 1) := by
    rw [Fin.sum_univ_castSucc]
    simp only [kAll, BAll, Fin.lastCases_last, Fin.lastCases_castSucc]
    congr 1
    exact Fintype.sum_equiv eI _ _ (fun _ => rfl)
  have hα_le : α n ≤ V + (t + 1) := by
    have h : α (∑ j : Fin (r + 1), numTwoForests (GAll j) (uAll j) (vAll j) *
        ∏ i ∈ Finset.univ.erase j, numSpanningTrees (GAll i)) ≤ ∑ i : Fin (r + 1), kAll i :=
      hcycle (r + 1) (by omega) kAll GAll uAll vAll huvAll
    rw [hcycle_sum, hsum_k] at h
    exact h
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (α n : ℝ) by positivity),
    abs_of_nonneg hlog_pos.le]
  have hα_real : (α n : ℝ) ≤ (V : ℝ) + (t : ℝ) + 1 := by
    have : (α n : ℝ) ≤ ((V + (t + 1) : ℕ) : ℝ) := by exact_mod_cast hα_le
    push_cast at this
    linarith
  linarith [hα_real, hV_bound, ht_bound, hεlog]

end OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R2
