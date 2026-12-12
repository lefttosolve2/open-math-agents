import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1
import Mathlib

/-!
Keep the connected components of the prescribed 2-regular subgraph. For each
of its edges, close a simple path in the complement by that edge. When every
complementary edge belongs to exactly two paths, the resulting cycles extend
the prescribed subgraph to a cycle double cover. In a tree complement,
path incidence is exactly separation by the cut of a deleted edge.
-/

namespace OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R1

open SimpleGraph OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs

private def ExtendsCover {V : Type} {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  ∃ C : Set G.Subgraph, (∀ K ∈ C, IsCycleSubgraph K) ∧
    (∀ e ∈ G.edgeSet, {K ∈ C | e ∈ K.edgeSet}.ncard = 2) ∧
    ∀ K : G.Subgraph, K ≤ S → IsCycleSubgraph K → K ∈ C

private def PrescribedCycles {V : Type} {G : SimpleGraph V} (S : G.Subgraph) : Set G.Subgraph :=
  {C | C ≤ S ∧ IsCycleSubgraph C}

private abbrev liftSubgraph {V : Type} {T G : SimpleGraph V} (h : T ≤ G) (C : T.Subgraph) :
    G.Subgraph where
  verts := C.verts
  Adj := C.Adj
  adj_sub := fun hab => h (C.adj_sub hab)
  edge_vert := C.edge_vert
  symm := C.symm

private abbrev restrictSubgraph {V : Type} {G : SimpleGraph V} {S C : G.Subgraph} (h : C ≤ S) :
    S.spanningCoe.Subgraph where
  verts := C.verts
  Adj := C.Adj
  adj_sub := fun hab => h.2 hab
  edge_vert := C.edge_vert
  symm := C.symm

private lemma saturated {V : Type} [Finite V] {G : SimpleGraph V} {S C : G.Subgraph}
    (hS : IsTwoRegular S) (hC : IsTwoRegular C) (hCS : C ≤ S) {v : V} (hv : v ∈ C.verts) :
    C.neighborSet v = S.neighborSet v := by
  have hsub : C.neighborSet v ⊆ S.neighborSet v := fun _ h => hCS.2 h
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [hS v (hCS.1 hv), hC v hv]

private lemma prescribedUnique {V : Type} [Finite V] {G : SimpleGraph V} (S : G.Subgraph)
    (hS : IsTwoRegular S) {e : Sym2 V} (he : e ∈ S.edgeSet) :
    ∃! C : G.Subgraph, C ∈ PrescribedCycles S ∧ e ∈ C.edgeSet := by
  classical
  induction e using Sym2.ind with
  | h x y =>
    have hxy : S.Adj x y := Subgraph.mem_edgeSet.mp he
    let T := S.spanningCoe
    have hTG : T ≤ G := fun _ _ h => S.adj_sub h
    let D := T.connectedComponentMk x
    let C := liftSubgraph hTG D.toSubgraph
    have hDx : x ∈ D.supp := rfl
    have hDsub : D.supp ⊆ S.verts := by
      intro v hv
      have hr : T.Reachable x v := ConnectedComponent.exact (D.mem_supp_iff v |>.mp hv).symm
      let A : T.Subgraph := restrictSubgraph (S := S) (C := S) le_rfl
      exact hr.mem_subgraphVerts (H := A) (fun _ _ _ h => h) (S.edge_vert hxy)
    have hCadj (u v : V) : C.Adj u v ↔ u ∈ D.supp ∧ v ∈ D.supp ∧ S.Adj u v := by
      change u ∈ D.supp ∧ v ∈ D.supp ∧ S.Adj u v ↔ _
      rfl
    have hCle : C ≤ S := ⟨hDsub,fun {_ _} h => (hCadj _ _).mp h |>.2.2⟩
    have hCcon : C.Connected := ⟨D.connected_toSubgraph.coe⟩
    have hCreg : IsTwoRegular C := by
      intro u hu
      change u ∈ D.supp at hu
      have hn : C.neighborSet u = S.neighborSet u := by
        ext v
        constructor
        · exact fun h => hCle.2 h
        · intro huv
          exact (hCadj u v).mpr ⟨hu, D.mem_supp_of_adj_mem_supp hu huv, huv⟩
      rw [hn]
      exact hS u (hDsub hu)
    refine ⟨C, ⟨⟨hCle,hCcon,hCreg⟩, Subgraph.mem_edgeSet.mpr
      ((hCadj x y).mpr ⟨hDx,D.mem_supp_of_adj_mem_supp hDx hxy,hxy⟩)⟩, ?_⟩
    intro K hK
    obtain ⟨⟨hKS,hKconn,hKreg⟩,hkxy⟩ := hK
    have hKx : x ∈ K.verts := K.edge_vert (Subgraph.mem_edgeSet.mp hkxy)
    let J : T.Subgraph := restrictSubgraph hKS
    have hJc : J.Connected := ⟨hKconn.coe⟩
    have hJsat (v : V) (hv : v ∈ J.verts) (w : V) (hw : T.Adj v w) : J.Adj v w := by
      change w ∈ K.neighborSet v
      rw [saturated hS hKreg hKS hv]
      exact hw
    have hverts : K.verts = D.supp := by
      obtain ⟨B,hB⟩ := hJc.exists_verts_eq_connectedComponentSupp hJsat
      change K.verts = B.supp at hB
      have hxB : x ∈ B.supp := hB ▸ hKx
      rw [hB, ← (B.mem_supp_iff x).mp hxB]
    apply le_antisymm
    · refine ⟨hverts.le, fun {u v} h => ?_⟩
      apply (hCadj u v).mpr
      exact ⟨hverts ▸ K.edge_vert h, hverts ▸ K.edge_vert h.symm, hKS.2 h⟩
    · refine ⟨hverts.ge, fun {u v} h => ?_⟩
      obtain ⟨hu,_,ha⟩ := (hCadj u v).mp h
      exact hJsat u (hverts.symm ▸ hu) v ha

private def PathLoad {V : Type} {G : SimpleGraph V} (S : G.Subgraph) : Prop :=
  ∃ u v : S.edgeSet → V, (∀ e, e.val = s(u e,v e)) ∧
    ∃ p : ∀ e : S.edgeSet, (G.deleteEdges S.edgeSet).Path (v e) (u e),
      ∀ f ∈ (G.deleteEdges S.edgeSet).edgeSet, {e | f ∈ (p e).val.edges}.ncard = 2

private lemma extendFromPaths {V : Type} [Finite V] {G : SimpleGraph V} {S : G.Subgraph}
    (hS : IsTwoRegular S) (hp : PathLoad S) : ExtendsCover S := by
  classical
  obtain ⟨u,v,he,p,hload⟩ := hp
  let T := G.deleteEdges S.edgeSet
  have hTG : T ≤ G := G.deleteEdges_le _
  have hadj (e : S.edgeSet) : G.Adj (u e) (v e) := by
    apply S.adj_sub
    exact Subgraph.mem_edgeSet.mp (he e ▸ e.property)
  let q (e : S.edgeSet) := (p e).val.mapLe hTG
  let w (e : S.edgeSet) := Walk.cons (hadj e) (q e)
  have hpaths (e : S.edgeSet) : (q e).IsPath := (p e).property.mapLe hTG
  have hedge (e : S.edgeSet) : (q e).edges = (p e).val.edges := Walk.edges_mapLe_eq_edges _ _
  have havoids (e : S.edgeSet) {f : Sym2 V} (hf : f ∈ S.edgeSet) : f ∉ (q e).edges := by
    intro hm
    rw [hedge] at hm
    exact ((G.edgeSet_deleteEdges S.edgeSet ▸ (p e).val.edges_subset_edgeSet hm) :
      f ∈ G.edgeSet \ S.edgeSet).2 hf
  have hcycle (e : S.edgeSet) : (w e).IsCycle :=
    (Walk.cons_isCycle_iff (q e) (hadj e)).mpr ⟨hpaths e,havoids e (he e ▸ e.property)⟩
  let C (e : S.edgeSet) : G.Subgraph := (w e).toSubgraph
  have hC (e : S.edgeSet) : IsCycleSubgraph (C e) :=
    ⟨(w e).toSubgraph_connected, fun _ h =>
      (hcycle e).ncard_neighborSet_toSubgraph_eq_two ((w e).mem_verts_toSubgraph.mp h)⟩
  have hmem (e : S.edgeSet) (f : Sym2 V) : f ∈ (C e).edgeSet ↔ f = e.val ∨ f ∈ (p e).val.edges := by
    rw [Walk.mem_edges_toSubgraph]
    change f ∈ s(u e,v e) :: (q e).edges ↔ _
    rw [← he, hedge, List.mem_cons]
  have hs (e : S.edgeSet) (f : Sym2 V) (hf : f ∈ S.edgeSet) : f ∈ (C e).edgeSet ↔ f = e.val :=
    (hmem e f).trans (or_iff_left (fun h => (havoids e hf) (hedge e ▸ h)))
  have hInj : Function.Injective C := by
    intro a b hab
    apply Subtype.ext
    apply (hs b a.val a.property).mp
    rw [← hab]
    exact (hs a a.val a.property).mpr rfl
  have hdisjoint (e : S.edgeSet) : C e ∉ PrescribedCycles S := by
    rintro ⟨hle,_⟩
    have hn : ¬ (q e).Nil := fun h => (hadj e).ne h.eq.symm
    have hne : (q e).edges ≠ [] := by simpa using hn
    obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ hne
    have hm : f ∈ (C e).edgeSet := (hmem e f).mpr (Or.inr (hedge e ▸ hf))
    exact havoids e (Subgraph.edgeSet_mono hle hm) hf
  refine ⟨PrescribedCycles S ∪ Set.range C, ?_, ?_, fun K hle hk => Or.inl ⟨hle,hk⟩⟩
  · rintro K (⟨_,hk⟩ | ⟨e,rfl⟩)
    · exact hk
    · exact hC e
  · intro f hf
    by_cases hsf : f ∈ S.edgeSet
    · let e : S.edgeSet := ⟨f,hsf⟩
      obtain ⟨K,hK,hu⟩ := prescribedUnique S hS hsf
      have hne : K ≠ C e := fun h => hdisjoint e (h ▸ hK.1)
      have hset : {D ∈ PrescribedCycles S ∪ Set.range C | f ∈ D.edgeSet} = {K,C e} := by
        ext D
        constructor
        · rintro ⟨hD, hDf⟩
          rcases hD with hp | ⟨a,rfl⟩
          · exact Set.mem_insert_iff.mpr (Or.inl (hu D ⟨hp,hDf⟩))
          · have hae : a = e := Subtype.ext ((hs a f hsf).mp hDf).symm
            subst a
            exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · intro hD
          rcases Set.mem_insert_iff.mp hD with rfl | hD
          · exact ⟨Or.inl hK.1,hK.2⟩
          · rcases Set.mem_singleton_iff.mp hD with rfl
            exact ⟨Or.inr ⟨e,rfl⟩,(hs e f hsf).mpr rfl⟩
      rw [hset,Set.ncard_pair hne]
    · have hfT : f ∈ T.edgeSet := G.edgeSet_deleteEdges S.edgeSet ▸ ⟨hf, hsf⟩
      have hset : {D ∈ PrescribedCycles S ∪ Set.range C | f ∈ D.edgeSet} =
          C '' {e | f ∈ (p e).val.edges} := by
        ext D
        constructor
        · rintro ⟨hD,hDf⟩
          rcases hD with hp | ⟨a,rfl⟩
          · exact (hsf (Subgraph.edgeSet_mono hp.1 hDf)).elim
          · refine ⟨a, ?_, rfl⟩
            exact ((hmem a f).mp hDf).resolve_left (fun h => hsf (h.symm ▸ a.property))
        · rintro ⟨a,ha,rfl⟩
          exact ⟨Or.inr ⟨a,rfl⟩,(hmem a f).mpr (Or.inr ha)⟩
      rw [hset,Set.ncard_image_of_injective _ hInj,hload f hfT]

private def SeparatingEdges {V : Type} {G : SimpleGraph V} (S : G.Subgraph) (f : Sym2 V) :
    Set (Sym2 V) := S.edgeSet ∩ {e | Sym2.lift ⟨fun u v =>
      ¬ ((G.deleteEdges S.edgeSet).deleteEdges {f}).Reachable u v,
      fun u v => propext (not_congr (reachable_comm (u := u) (v := v)))⟩ e}

private lemma treePathLoad {V : Type} [Finite V] {G : SimpleGraph V} {S : G.Subgraph}
    (hT : (G.deleteEdges S.edgeSet).IsTree)
    (hcut : ∀ f ∈ (G.deleteEdges S.edgeSet).edgeSet, (SeparatingEdges S f).ncard = 2) : PathLoad S := by
  classical
  let T := G.deleteEdges S.edgeSet
  have endpoints (e : S.edgeSet) : ∃ u v : V, e.val = s(u,v) := by
    generalize e.val = f
    induction f using Sym2.ind with | h a b => exact ⟨a,b,rfl⟩
  choose u v he using endpoints
  let p (e : S.edgeSet) : T.Path (v e) (u e) :=
    ⟨(hT.existsUnique_path (v e) (u e)).exists.choose,
      (hT.existsUnique_path (v e) (u e)).exists.choose_spec⟩
  refine ⟨u,v,he,p,fun f hf => ?_⟩
  have hpath (e : S.edgeSet) : f ∈ (p e).val.edges ↔ ¬ (T.deleteEdges {f}).Reachable (v e) (u e) := by
    constructor
    · intro hp hr
      obtain ⟨r,hrp⟩ := hr.exists_isPath
      let q : T.Path (v e) (u e) := ⟨r.mapLe (T.deleteEdges_le _),hrp.mapLe _⟩
      have heq := (hT.isAcyclic.subsingleton_path (v e) (u e)).elim q (p e)
      have hq : f ∈ q.val.edges := by rw [heq]; exact hp
      change f ∈ (r.mapLe (T.deleteEdges_le _)).edges at hq
      rw [Walk.edges_mapLe_eq_edges] at hq
      have hbad := r.edges_subset_edgeSet hq
      rw [edgeSet_deleteEdges] at hbad
      exact hbad.2 (Set.mem_singleton f)
    · exact (p e).val.mem_edges_of_not_reachable_deleteEdges
  have himage : Subtype.val '' {e : S.edgeSet | f ∈ (p e).val.edges} = SeparatingEdges S f := by
    ext e
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨a.property, ?_⟩
      rw [he a]
      exact fun h => (hpath a).mp ha h.symm
    · rintro ⟨heS,hecut⟩
      let a : S.edgeSet := ⟨e,heS⟩
      refine ⟨a,(hpath a).mpr ?_,rfl⟩
      change Sym2.lift _ a.val at hecut
      rw [he a] at hecut
      exact fun h => hecut h.symm
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himage]
  exact hcut f hf

/-- Tree complements where some cut is crossed by a number of prescribed edges other than two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → IsKConnected G 2 → G.IsRegularOfDegree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S → (G.deleteEdges S.edgeSet).IsTree →
    (∃ f ∈ (G.deleteEdges S.edgeSet).edgeSet, (SeparatingEdges S f).ncard ≠ 2) → ExtendsCover S

/-- Cyclic complements with no family of closing paths of load two. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → IsKConnected G 2 → G.IsRegularOfDegree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S → (G.deleteEdges S.edgeSet).Connected →
    ¬ (G.deleteEdges S.edgeSet).IsAcyclic → ¬ PathLoad S → ExtendsCover S

theorem main : H1 → H2 →
    OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1.H2 := by
  intro h1 h2 V _ G _ hn he hk hr S hs hreg hc
  classical
  by_cases hp : PathLoad S
  · exact extendFromPaths hreg hp
  by_cases ha : (G.deleteEdges S.edgeSet).IsAcyclic
  · have hT : (G.deleteEdges S.edgeSet).IsTree := ⟨hc,ha⟩
    apply h1 V G hn he hk hr S hs hreg hT
    by_contra! hcut
    exact hp (treePathLoad hT hcut)
  · exact h2 V G hn he hk hr S hs hreg hc ha hp

end OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R1
