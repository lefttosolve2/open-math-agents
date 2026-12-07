import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees
open SimpleGraph

private def spanTrees {V : Type*} (G : SimpleGraph V) : Set (Set (Sym2 V)) :=
  {T | T ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}

private def relabel {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h => G.adj_symm h⟩
  loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩

private def isoFromEdgeSetImage {V W : Type*} (e : V ≃ W) (T : Set (Sym2 V)) :
    SimpleGraph.fromEdgeSet T ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' T) where
  toEquiv := e
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.fromEdgeSet_adj, e.injective.ne_iff]
    have hmap : s(e u, e v) = Sym2.map e s(u, v) := rfl
    rw [hmap, (Sym2.map.injective e.injective).mem_set_image]

private lemma image_subset_relabel_edgeSet {V W : Type*} (e : V ≃ W) {G : SimpleGraph V}
    {T : Set (Sym2 V)} (hT : T ⊆ G.edgeSet) :
    Sym2.map e '' T ⊆ (relabel e G).edgeSet := by
  rintro _ ⟨z, hz, rfl⟩
  induction z using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := hT hz
    change G.Adj (e.symm (e u)) (e.symm (e v))
    simpa using huv

private lemma spanTrees_relabel_ncard {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    (spanTrees (relabel e G)).ncard = (spanTrees G).ncard := by
  have hinj : Function.Injective (fun T : Set (Sym2 V) => Sym2.map e '' T) :=
    Set.image_injective.mpr (Sym2.map.injective e.injective)
  have himg : (fun T : Set (Sym2 V) => Sym2.map e '' T) '' spanTrees G =
      spanTrees (relabel e G) := by
    ext T'
    constructor
    · rintro ⟨T, ⟨hTsub, hTtree⟩, rfl⟩
      exact ⟨image_subset_relabel_edgeSet e hTsub,
        (isoFromEdgeSetImage e T).isTree_iff.mp hTtree⟩
    · rintro ⟨hT'sub, hT'tree⟩
      have heq : Sym2.map e '' (Sym2.map e.symm '' T') = T' := by
        rw [Set.image_image]
        ext z
        simp [Sym2.map_map]
      refine ⟨Sym2.map e.symm '' T', ⟨?_, ?_⟩, heq⟩
      · intro z hz
        rcases hz with ⟨w, hw, rfl⟩
        induction w using Sym2.ind with
        | _ x y => exact hT'sub hw
      · refine (isoFromEdgeSetImage e (Sym2.map e.symm '' T')).isTree_iff.mpr ?_
        rwa [heq]
  rw [← himg, Set.ncard_image_of_injective _ hinj]

private lemma edgeSet_fromEdgeSet_of_subset {V : Type*} {G : SimpleGraph V}
    {T : Set (Sym2 V)} (hT : T ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet T).edgeSet = T := by
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext z
  simp only [Set.mem_sdiff]
  exact ⟨fun h => h.1, fun hz => ⟨hz, fun hd =>
    G.not_isDiag_of_mem_edgeSet (hT hz) (by simpa using hd)⟩⟩

private lemma isTree_fromEdgeSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {T : Set (Sym2 V)} (hT : T ⊆ G.edgeSet) :
    (SimpleGraph.fromEdgeSet T).IsTree ↔
      (SimpleGraph.fromEdgeSet T).Connected ∧ T.ncard + 1 = Fintype.card V := by
  rw [SimpleGraph.isTree_iff_connected_and_card, edgeSet_fromEdgeSet_of_subset hT,
    Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private def joinEdges {V W : Type*} (v₀ : V) (w₀ : W)
    (p : Set (Sym2 V) × Set (Sym2 W)) : Set (Sym2 (V ⊕ W)) :=
  insert s(Sum.inl v₀, Sum.inr w₀)
    ((Sym2.map Sum.inl '' p.1) ∪ (Sym2.map Sum.inr '' p.2))

private lemma map_inl_ne_bridge {V W : Type*} (v₀ : V) (w₀ : W) (z : Sym2 V) :
    Sym2.map Sum.inl z ≠ s(Sum.inl v₀, Sum.inr w₀) := by
  induction z using Sym2.ind with
  | _ u v => simp

private lemma map_inr_ne_bridge {V W : Type*} (v₀ : V) (w₀ : W) (z : Sym2 W) :
    Sym2.map Sum.inr z ≠ s(Sum.inl v₀, Sum.inr w₀) := by
  induction z using Sym2.ind with
  | _ u v => simp

private lemma map_inl_ne_map_inr {V W : Type*} (z₁ : Sym2 V) (z₂ : Sym2 W) :
    Sym2.map Sum.inl z₁ ≠ Sym2.map Sum.inr z₂ := by
  induction z₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction z₂ using Sym2.ind with
    | _ u₂ v₂ => simp

private lemma preimage_inl_joinEdges {V W : Type*} (v₀ : V) (w₀ : W)
    (T₁ : Set (Sym2 V)) (T₂ : Set (Sym2 W)) :
    Sym2.map Sum.inl ⁻¹' joinEdges v₀ w₀ (T₁, T₂) = T₁ := by
  ext z
  simp only [joinEdges, Set.mem_preimage, Set.mem_insert_iff, Set.mem_union,
    map_inl_ne_bridge, false_or, (Sym2.map.injective Sum.inl_injective).mem_set_image]
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rintro ⟨z₂, _, heq⟩
  exact map_inl_ne_map_inr z z₂ heq.symm

private lemma preimage_inr_joinEdges {V W : Type*} (v₀ : V) (w₀ : W)
    (T₁ : Set (Sym2 V)) (T₂ : Set (Sym2 W)) :
    Sym2.map Sum.inr ⁻¹' joinEdges v₀ w₀ (T₁, T₂) = T₂ := by
  ext z
  simp only [joinEdges, Set.mem_preimage, Set.mem_insert_iff, Set.mem_union,
    map_inr_ne_bridge, false_or, (Sym2.map.injective Sum.inr_injective).mem_set_image]
  refine ⟨fun h => h.resolve_left ?_, Or.inr⟩
  rintro ⟨z₁, _, heq⟩
  exact map_inl_ne_map_inr z₁ z heq

private lemma joinEdges_injective {V W : Type*} (v₀ : V) (w₀ : W) :
    Function.Injective (joinEdges v₀ w₀) := by
  rintro ⟨T₁, T₂⟩ ⟨S₁, S₂⟩ h
  have h₁ := congrArg (fun X => Sym2.map Sum.inl ⁻¹' X) h
  have h₂ := congrArg (fun X => Sym2.map Sum.inr ⁻¹' X) h
  simp only [preimage_inl_joinEdges, preimage_inr_joinEdges] at h₁ h₂
  exact Prod.ext h₁ h₂

private lemma joinEdges_ncard {V W : Type*} [Finite V] [Finite W] (v₀ : V) (w₀ : W)
    (T₁ : Set (Sym2 V)) (T₂ : Set (Sym2 W)) :
    (joinEdges v₀ w₀ (T₁, T₂)).ncard = T₁.ncard + T₂.ncard + 1 := by
  have hb : s(Sum.inl v₀, Sum.inr w₀) ∉
      (Sym2.map Sum.inl '' T₁) ∪ (Sym2.map Sum.inr '' T₂) := by
    rintro (⟨z, _, heq⟩ | ⟨z, _, heq⟩)
    · exact map_inl_ne_bridge v₀ w₀ z heq
    · exact map_inr_ne_bridge v₀ w₀ z heq
  have hinter : ((Sym2.map Sum.inl '' T₁) ∩ (Sym2.map Sum.inr '' T₂)) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨z₁, _, rfl⟩ ⟨z₂, _, heq⟩
    exact map_inl_ne_map_inr z₁ z₂ heq.symm
  rw [joinEdges, Set.ncard_insert_of_notMem hb]
  have hu := Set.ncard_union_add_ncard_inter
    (Sym2.map Sum.inl '' T₁) (Sym2.map Sum.inr '' T₂)
  rw [hinter, Set.ncard_empty, add_zero,
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)] at hu
  omega

private lemma fromEdgeSet_union_inl_inr {V W : Type*}
    (T₁ : Set (Sym2 V)) (T₂ : Set (Sym2 W)) :
    SimpleGraph.fromEdgeSet ((Sym2.map Sum.inl '' T₁) ∪ (Sym2.map Sum.inr '' T₂)) =
      SimpleGraph.fromEdgeSet T₁ ⊕g SimpleGraph.fromEdgeSet T₂ := by
  ext x y
  rcases x with u | u <;> rcases y with v | v
  · simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.sum_adj_inl, Sum.inl.injEq, ne_eq,
      Set.mem_union]
    have hm : (s(Sum.inl u, Sum.inl v) : Sym2 (V ⊕ W)) = Sym2.map (@Sum.inl V W) s(u, v) := rfl
    rw [hm, (Sym2.map.injective (@Sum.inl_injective V W)).mem_set_image]
    refine and_congr_left fun _ => ⟨fun h => h.resolve_right ?_, Or.inl⟩
    rintro ⟨z, _, heq⟩
    exact map_inl_ne_map_inr s(u, v) z heq.symm
  · simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.not_adj_sum_inl_inr, iff_false, not_and]
    rintro (⟨z, _, heq⟩ | ⟨z, _, heq⟩) _
    · induction z using Sym2.ind with | _ a b => simp at heq
    · induction z using Sym2.ind with | _ a b => simp at heq
  · constructor
    · rw [SimpleGraph.fromEdgeSet_adj]
      rintro ⟨⟨z, _, heq⟩ | ⟨z, _, heq⟩, _⟩
      · induction z using Sym2.ind with | _ a b => simp at heq
      · induction z using Sym2.ind with | _ a b => simp at heq
    · intro h
      exact (SimpleGraph.not_adj_sum_inl_inr _ _ h.symm).elim
  · simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.sum_adj_inr, Sum.inr.injEq, ne_eq,
      Set.mem_union]
    have hm : (s(Sum.inr u, Sum.inr v) : Sym2 (V ⊕ W)) = Sym2.map (@Sum.inr V W) s(u, v) := rfl
    rw [hm, (Sym2.map.injective (@Sum.inr_injective V W)).mem_set_image]
    refine and_congr_left fun _ => ⟨fun h => h.resolve_left ?_, Or.inr⟩
    rintro ⟨z, _, heq⟩
    exact map_inl_ne_map_inr z s(u, v) heq

private lemma fromEdgeSet_joinEdges {V W : Type*} (v₀ : V) (w₀ : W)
    (T₁ : Set (Sym2 V)) (T₂ : Set (Sym2 W)) :
    SimpleGraph.fromEdgeSet (joinEdges v₀ w₀ (T₁, T₂)) =
      (SimpleGraph.fromEdgeSet T₁ ⊕g SimpleGraph.fromEdgeSet T₂) ⊔
        SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀) := by
  rw [joinEdges, ← Set.union_singleton, SimpleGraph.fromEdgeSet_union,
    fromEdgeSet_union_inl_inr]
  congr 1

private lemma connected_left_of_bridge {V W : Type*} (v₀ : V) (w₀ : W)
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (hconn : ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).Connected) :
    G₁.Connected := by
  let proj : V ⊕ W → V := Sum.elim id (fun _ => v₀)
  have step : ∀ {x y : V ⊕ W},
      ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).Adj x y →
      G₁.Reachable (proj x) (proj y) := by
    rintro (u | u) (v | v) hadj
    · rcases hadj with hadj | hadj
      · exact (SimpleGraph.sum_adj_inl.mp hadj).reachable
      · simp [SimpleGraph.edge_adj] at hadj
    · rcases hadj with hadj | hadj
      · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj).elim
      · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          false_and, or_false] at hadj
        rcases hadj with ⟨⟨rfl, rfl⟩, _⟩
        exact SimpleGraph.Reachable.refl _
    · rcases hadj with hadj | hadj
      · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm).elim
      · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          false_and, false_or] at hadj
        rcases hadj with ⟨⟨rfl, rfl⟩, _⟩
        exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Reachable.refl _
  have walkReach : ∀ {x y : V ⊕ W}
      (p : ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).Walk x y),
      G₁.Reachable (proj x) (proj y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (step hadj).trans ih
  have : Nonempty V := ⟨v₀⟩
  exact ⟨fun u v => by
    obtain ⟨p⟩ := hconn (Sum.inl u) (Sum.inl v)
    exact walkReach p⟩

private lemma connected_right_of_bridge {V W : Type*} (v₀ : V) (w₀ : W)
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (hconn : ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).Connected) :
    G₂.Connected := by
  let proj : V ⊕ W → W := Sum.elim (fun _ => w₀) id
  have step : ∀ {x y : V ⊕ W},
      ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).Adj x y →
      G₂.Reachable (proj x) (proj y) := by
    rintro (u | u) (v | v) hadj
    · exact SimpleGraph.Reachable.refl _
    · rcases hadj with hadj | hadj
      · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj).elim
      · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          false_and, or_false] at hadj
        rcases hadj with ⟨⟨rfl, rfl⟩, _⟩
        exact SimpleGraph.Reachable.refl _
    · rcases hadj with hadj | hadj
      · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm).elim
      · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          false_and, false_or] at hadj
        rcases hadj with ⟨⟨rfl, rfl⟩, _⟩
        exact SimpleGraph.Reachable.refl _
    · rcases hadj with hadj | hadj
      · exact (SimpleGraph.sum_adj_inr.mp hadj).reachable
      · simp [SimpleGraph.edge_adj] at hadj
  have walkReach : ∀ {x y : V ⊕ W}
      (p : ((G₁ ⊕g G₂) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)).Walk x y),
      G₂.Reachable (proj x) (proj y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (step hadj).trans ih
  have : Nonempty W := ⟨w₀⟩
  exact ⟨fun u v => by
    obtain ⟨p⟩ := hconn (Sum.inr u) (Sum.inr v)
    exact walkReach p⟩

private lemma spanTrees_bridge_ncard {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (v₀ : V) (w₀ : W) :
    (spanTrees ((G ⊕g H) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀))).ncard =
      (spanTrees G).ncard * (spanTrees H).ncard := by
  let K := (G ⊕g H) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)
  have hsub_join : ∀ {T₁ : Set (Sym2 V)} {T₂ : Set (Sym2 W)},
      T₁ ⊆ G.edgeSet → T₂ ⊆ H.edgeSet → joinEdges v₀ w₀ (T₁, T₂) ⊆ K.edgeSet := by
    intro T₁ T₂ h₁ h₂ z hz
    simp only [joinEdges, Set.mem_insert_iff, Set.mem_union] at hz
    rcases hz with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Or.inr (by simp [SimpleGraph.edge_adj])
    · induction w using Sym2.ind with
      | _ u v => exact Or.inl (SimpleGraph.sum_adj_inl.mpr (h₁ hw))
    · induction w using Sym2.ind with
      | _ u v => exact Or.inl (SimpleGraph.sum_adj_inr.mpr (h₂ hw))
  have himg : joinEdges v₀ w₀ '' (spanTrees G ×ˢ spanTrees H) = spanTrees K := by
    ext T
    constructor
    · rintro ⟨⟨T₁, T₂⟩, ⟨⟨hT₁sub, hT₁tree⟩, ⟨hT₂sub, hT₂tree⟩⟩, rfl⟩
      have hsub := hsub_join hT₁sub hT₂sub
      refine ⟨hsub, (isTree_fromEdgeSet_iff hsub).mpr ?_⟩
      obtain ⟨hc₁, hcard₁⟩ := (isTree_fromEdgeSet_iff hT₁sub).mp hT₁tree
      obtain ⟨hc₂, hcard₂⟩ := (isTree_fromEdgeSet_iff hT₂sub).mp hT₂tree
      refine ⟨?_, ?_⟩
      · rw [fromEdgeSet_joinEdges]
        exact hc₁.sum_sup_edge hc₂
      · rw [joinEdges_ncard, Fintype.card_sum]
        omega
    · rintro ⟨hTsub, hTtree⟩
      let T₁ : Set (Sym2 V) := Sym2.map Sum.inl ⁻¹' T
      let T₂ : Set (Sym2 W) := Sym2.map Sum.inr ⁻¹' T
      have hT₁sub : T₁ ⊆ G.edgeSet := by
        intro z hz
        induction z using Sym2.ind with
        | _ u v =>
          have hmem : s(Sum.inl u, Sum.inl v) ∈ K.edgeSet := hTsub hz
          rcases hmem with hsum | hedge
          · exact SimpleGraph.sum_adj_inl.mp hsum
          · simp [SimpleGraph.edge_adj] at hedge
      have hT₂sub : T₂ ⊆ H.edgeSet := by
        intro z hz
        induction z using Sym2.ind with
        | _ u v =>
          have hmem : s(Sum.inr u, Sum.inr v) ∈ K.edgeSet := hTsub hz
          rcases hmem with hsum | hedge
          · exact SimpleGraph.sum_adj_inr.mp hsum
          · simp [SimpleGraph.edge_adj] at hedge
      have hdecomp : ∀ z ∈ T, z = s(Sum.inl v₀, Sum.inr w₀) ∨
          z ∈ (Sym2.map Sum.inl '' T₁) ∪ (Sym2.map Sum.inr '' T₂) := by
        intro z hz
        have hK := hTsub hz
        induction z using Sym2.ind with
        | _ x y =>
          rcases x with u | u <;> rcases y with v | v
          · exact Or.inr (Or.inl ⟨s(u, v), hz, rfl⟩)
          · rcases hK with hsum | hedge
            · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hsum).elim
            · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
                false_and, or_false] at hedge
              rcases hedge with ⟨⟨rfl, rfl⟩, _⟩
              exact Or.inl rfl
          · rcases hK with hsum | hedge
            · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hsum.symm).elim
            · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
                false_and, false_or] at hedge
              rcases hedge with ⟨⟨rfl, rfl⟩, _⟩
              exact Or.inl Sym2.eq_swap
          · exact Or.inr (Or.inr ⟨s(u, v), hz, rfl⟩)
      have hb_mem : s(Sum.inl v₀, Sum.inr w₀) ∈ T := by
        by_contra hb_not
        have hTeq : T = (Sym2.map Sum.inl '' T₁) ∪ (Sym2.map Sum.inr '' T₂) := by
          ext z
          constructor
          · intro hz
            exact (hdecomp z hz).resolve_left (fun heq => hb_not (heq ▸ hz))
          · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> exact hw
        have hconn := hTtree.connected
        rw [hTeq, fromEdgeSet_union_inl_inr] at hconn
        have : Nonempty V := ⟨v₀⟩
        have : Nonempty W := ⟨w₀⟩
        exact SimpleGraph.not_connected_sum hconn
      have hTeq : joinEdges v₀ w₀ (T₁, T₂) = T := by
        ext z
        simp only [joinEdges, Set.mem_insert_iff]
        constructor
        · rintro (rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
          · exact hb_mem
          · exact hw
          · exact hw
        · exact fun hz => hdecomp z hz
      obtain ⟨hconnT, hcardT⟩ := (isTree_fromEdgeSet_iff hTsub).mp hTtree
      rw [← hTeq, fromEdgeSet_joinEdges] at hconnT
      have hc₁ : (SimpleGraph.fromEdgeSet T₁).Connected :=
        connected_left_of_bridge v₀ w₀ hconnT
      have hc₂ : (SimpleGraph.fromEdgeSet T₂).Connected :=
        connected_right_of_bridge v₀ w₀ hconnT
      have hle₁ : Fintype.card V ≤ T₁.ncard + 1 := by
        have := hc₁.card_vert_le_card_edgeSet_add_one
        rwa [edgeSet_fromEdgeSet_of_subset hT₁sub, Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card] at this
      have hle₂ : Fintype.card W ≤ T₂.ncard + 1 := by
        have := hc₂.card_vert_le_card_edgeSet_add_one
        rwa [edgeSet_fromEdgeSet_of_subset hT₂sub, Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card] at this
      rw [← hTeq, joinEdges_ncard, Fintype.card_sum] at hcardT
      have h₁eq : T₁.ncard + 1 = Fintype.card V := by omega
      have h₂eq : T₂.ncard + 1 = Fintype.card W := by omega
      exact ⟨(T₁, T₂), ⟨⟨hT₁sub, (isTree_fromEdgeSet_iff hT₁sub).mpr ⟨hc₁, h₁eq⟩⟩,
        ⟨hT₂sub, (isTree_fromEdgeSet_iff hT₂sub).mpr ⟨hc₂, h₂eq⟩⟩⟩, hTeq⟩
  rw [← himg, Set.ncard_image_of_injective _ (joinEdges_injective v₀ w₀), Set.ncard_prod]

private lemma cycleGraph_edgeSet_ncard (m : ℕ) :
    (SimpleGraph.cycleGraph (m + 3)).edgeSet.ncard = m + 3 := by
  classical
  have hsum := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [SimpleGraph.cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  have hcard : (SimpleGraph.cycleGraph (m + 3)).edgeFinset.card = m + 3 := by omega
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hcard]

private lemma cycleGraph_delete_edge_connected (m : ℕ)
    {e : Sym2 (Fin (m + 3))} (he : e ∈ (SimpleGraph.cycleGraph (m + 3)).edgeSet) :
    (SimpleGraph.fromEdgeSet ((SimpleGraph.cycleGraph (m + 3)).edgeSet \ {e})).Connected := by
  let C := SimpleGraph.cycleGraph (m + 3)
  let e₀ : Sym2 (Fin (m + 3)) := s(0, Fin.last (m + 2))
  have hbase : (SimpleGraph.fromEdgeSet (C.edgeSet \ {e₀})).Connected := by
    refine (SimpleGraph.pathGraph_connected (m + 2)).mono ?_
    intro u v huv
    have hC : C.Adj u v := SimpleGraph.pathGraph_le_cycleGraph huv
    rw [SimpleGraph.fromEdgeSet_adj]
    refine ⟨⟨hC, ?_⟩, C.ne_of_adj hC⟩
    rw [Set.mem_singleton_iff]
    intro heq
    rw [SimpleGraph.pathGraph_adj] at huv
    simp only [e₀, Sym2.eq_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last] at heq
    omega
  obtain ⟨r, rfl⟩ : ∃ r : Fin (m + 3), e = s(r, r - 1) := by
    induction e using Sym2.ind with
    | _ u v =>
      change C.Adj u v at he
      rw [SimpleGraph.cycleGraph_adj] at he
      rcases he with h | h
      · refine ⟨u, ?_⟩
        have hv : v = u - 1 := eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp h).symm
        rw [hv]
      · refine ⟨v, ?_⟩
        have hu : u = v - 1 := eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp h).symm
        rw [hu, Sym2.eq_swap]
  let σ : Fin (m + 3) ≃ Fin (m + 3) := Equiv.addRight r
  have hrelC : relabel σ C = C := by
    ext x y
    simp only [relabel, σ, Equiv.addRight_symm, Equiv.coe_addRight, ← sub_eq_add_neg,
      C, SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_right]
  have hlast : (Fin.last (m + 2) : Fin (m + 3)) = -1 := by
    refine eq_neg_of_add_eq_zero_left ?_
    ext
    simp
  have he₀ : Sym2.map σ e₀ = s(r, r - 1) := by
    change s(0 + r, Fin.last (m + 2) + r) = s(r, r - 1)
    rw [zero_add, hlast, neg_add_eq_sub]
  have himg : Sym2.map σ '' (C.edgeSet \ {e₀}) = C.edgeSet \ {s(r, r - 1)} := by
    rw [Set.image_sdiff (Sym2.map.injective σ.injective), Set.image_singleton, he₀]
    congr 1
    ext z
    constructor
    · exact fun hz => (hrelC ▸ image_subset_relabel_edgeSet σ (subset_refl C.edgeSet)) hz
    · intro hz
      refine ⟨Sym2.map σ.symm z, ?_, by simp [Sym2.map_map]⟩
      induction z using Sym2.ind with
      | _ x y =>
        change C.Adj (σ.symm x) (σ.symm y)
        change C.Adj x y at hz
        simpa only [σ, Equiv.addRight_symm, Equiv.coe_addRight, ← sub_eq_add_neg,
          C, SimpleGraph.cycleGraph_adj, sub_sub_sub_cancel_right] using hz
  have hconn := (isoFromEdgeSetImage σ (C.edgeSet \ {e₀})).connected_iff.mp hbase
  rwa [himg] at hconn

private lemma cycleGraph_numSpanningTrees {d : ℕ} (hd : 3 ≤ d) :
    numSpanningTrees (SimpleGraph.cycleGraph d) = d := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 3 := ⟨d - 3, by omega⟩
  let C := SimpleGraph.cycleGraph (m + 3)
  change (spanTrees C).ncard = m + 3
  have hEcard : C.edgeSet.ncard = m + 3 := cycleGraph_edgeSet_ncard m
  let f : Sym2 (Fin (m + 3)) → Set (Sym2 (Fin (m + 3))) := fun e => C.edgeSet \ {e}
  have hinj : Set.InjOn f C.edgeSet := by
    intro e₁ he₁ e₂ he₂ heq
    have h₁ : e₁ ∉ f e₁ := by simp [f]
    rw [heq] at h₁
    simp only [f, Set.mem_sdiff, he₁, true_and, Set.mem_singleton_iff, not_not] at h₁
    exact h₁
  have himg : f '' C.edgeSet = spanTrees C := by
    ext T
    constructor
    · rintro ⟨e, he, rfl⟩
      have hsub : C.edgeSet \ {e} ⊆ C.edgeSet := Set.sdiff_subset
      refine ⟨hsub, (isTree_fromEdgeSet_iff hsub).mpr ⟨cycleGraph_delete_edge_connected m he, ?_⟩⟩
      rw [Set.ncard_sdiff_singleton_add_one he, hEcard, Fintype.card_fin]
    · rintro ⟨hTsub, hTtree⟩
      obtain ⟨_, hTcard⟩ := (isTree_fromEdgeSet_iff hTsub).mp hTtree
      rw [Fintype.card_fin] at hTcard
      have hdiff_ncard : (C.edgeSet \ T).ncard = C.edgeSet.ncard - T.ncard :=
        Set.ncard_sdiff hTsub (Set.toFinite T)
      have hone : (C.edgeSet \ T).ncard = 1 := by omega
      obtain ⟨e, he_eq⟩ := Set.ncard_eq_one.mp hone
      have he_mem_diff : e ∈ C.edgeSet \ T := he_eq ▸ Set.mem_singleton e
      refine ⟨e, he_mem_diff.1, ?_⟩
      ext z
      constructor
      · intro hz
        by_contra hzT
        have hz_diff : z ∈ C.edgeSet \ T := ⟨hz.1, hzT⟩
        rw [he_eq, Set.mem_singleton_iff] at hz_diff
        exact hz.2 (Set.mem_singleton_iff.mpr hz_diff)
      · intro hzT
        refine ⟨hTsub hzT, ?_⟩
        rw [Set.mem_singleton_iff]
        rintro rfl
        exact he_mem_diff.2 hzT
  rw [← himg, hinj.ncard_image, hEcard]

private lemma pos_of_numSpanningTrees_ge_three {k n : ℕ} {G : SimpleGraph (Fin k)}
    (hG : numSpanningTrees G = n) (hn : 3 ≤ n) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hemp : spanTrees G = ∅ := by
      ext T
      simp only [spanTrees, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ htree
      obtain ⟨⟨x, hx⟩⟩ := htree.connected.nonempty
      omega
    change (spanTrees G).ncard = n at hG
    rw [hemp, Set.ncard_empty] at hG
    omega
  · exact hk

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H1 := by
  intro d q hd hq
  have hne_d : {k : ℕ | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = d}.Nonempty :=
    ⟨d, SimpleGraph.cycleGraph d, cycleGraph_numSpanningTrees hd⟩
  have hne_q : {k : ℕ | ∃ G : SimpleGraph (Fin k), numSpanningTrees G = q}.Nonempty :=
    ⟨q, SimpleGraph.cycleGraph q, cycleGraph_numSpanningTrees hq⟩
  have hmem_d : ∃ G : SimpleGraph (Fin (α d)), numSpanningTrees G = d := Nat.sInf_mem hne_d
  have hmem_q : ∃ H : SimpleGraph (Fin (α q)), numSpanningTrees H = q := Nat.sInf_mem hne_q
  obtain ⟨G, hG⟩ := hmem_d
  obtain ⟨H, hH⟩ := hmem_q
  have hk₁ : 0 < α d := pos_of_numSpanningTrees_ge_three hG hd
  have hk₂ : 0 < α q := pos_of_numSpanningTrees_ge_three hH hq
  let v₀ : Fin (α d) := ⟨0, hk₁⟩
  let w₀ : Fin (α q) := ⟨0, hk₂⟩
  let K := (G ⊕g H) ⊔ SimpleGraph.edge (Sum.inl v₀) (Sum.inr w₀)
  let K' : SimpleGraph (Fin (α d + α q)) := relabel finSumFinEquiv K
  have hK' : numSpanningTrees K' = d * q := by
    change (spanTrees K').ncard = d * q
    dsimp only [K', K]
    rw [spanTrees_relabel_ncard, spanTrees_bridge_ncard]
    change numSpanningTrees G * numSpanningTrees H = d * q
    rw [hG, hH]
  exact Nat.sInf_le ⟨K', hK'⟩
