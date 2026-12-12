/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini, Pim Otte, Brandon Dolan (bdolan02)

Formalization of Král'–Máčajová–Pór–Sereni (CJM 2010, doi:10.4153/CJM-2010-021-9)
and Holroyd–Škoviera (2004) proving OMA.R_opg_universal_steiner_triple_systems_R1.H1
(upstream reduction by @Ciphore): the cyclic STS(13) is universal for finite simple cubic graphs.
-/
import OMAReductions.R_opg_universal_steiner_triple_systems_R1
open Finset Fintype SimpleGraph Function
namespace NWT
variable {V : Type*}
theorem nwt_rm {W : Type*} {A : SimpleGraph V} {B : SimpleGraph W} (g : V -> W)
  (h : ∀ a b, A.Adj a b -> B.Reachable (g a) (g b)) {a b : V} (hab : A.Reachable a b) :
  B.Reachable (g a) (g b) := by
 obtain ⟨p⟩ := hab
 induction p with
 | nil => rfl
 | cons hadj _ ih => exact (h _ _ hadj).trans ih
theorem nwt_rc {A : SimpleGraph V} (P : V -> Prop) (h : ∀ a b, A.Adj a b -> P a -> P b)
  {a b : V} (hab : A.Reachable a b) (ha : P a) : P b := by
 obtain ⟨p⟩ := hab
 induction p with
 | nil => exact ha
 | cons hadj _ ih => exact ih (h _ _ hadj ha)
theorem nwt_da {A B : SimpleGraph V} :
  Disjoint A B ↔ ∀ a b, A.Adj a b -> ¬ B.Adj a b := by
 rw [<- disjoint_edgeSet, Set.disjoint_left]
 constructor
 .
  intro h a b ha hb
  exact h (show s(a, b) ∈ A.edgeSet from ha) hb
 .
  intro h e
  induction e using Sym2.ind with
  | _ a b => exact fun ha hb ↦ h a b ha hb
theorem IsAcyclic.ncard_edgeSet_add_one_le [Finite V] [Nonempty V] {F : SimpleGraph V}
  (hF : F.IsAcyclic) :
  F.edgeSet.ncard + 1 ≤ Nat.card V /\ (Nat.card V ≤ F.edgeSet.ncard + 1 -> F.IsTree) := by
 obtain ⟨T, hFT, hT⟩ := exists_maximal_isAcyclic_of_le_isAcyclic (le_top : F ≤ ⊤) hF
 have hT' : T.IsTree := by
  rw [<- maximal_isAcyclic_iff_isTree]
  exact ⟨hT.1.2, fun H hH hle ↦ hT.2 ⟨le_top, hH⟩ hle⟩
 have hcard := (isTree_iff_connected_and_card.1 hT').2
 rw [Nat.card_coe_set_eq] at hcard
 have hsub : F.edgeSet ⊆ T.edgeSet := edgeSet_mono hFT
 have hle : F.edgeSet.ncard ≤ T.edgeSet.ncard := Set.ncard_le_ncard hsub
 refine ⟨by omega, fun h ↦ ?_⟩
 have heq : F.edgeSet = T.edgeSet := Set.eq_of_subset_of_ncard_le hsub (by omega)
 rwa [edgeSet_inj.1 heq]
theorem nwt_cl [Fintype V] [DecidableEq V] [Nonempty V]
  (K : SimpleGraph V) (f : V -> V) (hf : ∀ v, K.Reachable v (f v)) :
  Nat.card V ≤ K.edgeSet.ncard + #(univ.image f) := by
 set r₀ := f (Classical.arbitrary V)
 have hr₀ : r₀ ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
 set St : Set (Sym2 V) := (fun r ↦ s(r₀, r)) '' ↑((univ.image f).erase r₀)
 set L := K ⊔ fromEdgeSet St
 have hreach : ∀ a, L.Reachable a r₀ := by
  intro a
  refine ((hf a).mono le_sup_left).trans ?_
  by_cases ha : f a = r₀
  . rw [ha]
  .
   refine Adj.reachable (Or.inr ?_)
   refine ⟨⟨f a, ?_, ?_⟩, ha⟩
   . simp [ha]
   . exact Sym2.eq_swap
 have hL : L.Connected := by
  have : Nonempty V := inferInstance
  exact Connected.mk fun a b ↦ (hreach a).trans (hreach b).symm
 have h1 := hL.card_vert_le_card_edgeSet_add_one
 rw [Nat.card_coe_set_eq] at h1
 have h2 : L.edgeSet.ncard ≤ K.edgeSet.ncard + St.ncard := by
  refine (Set.ncard_le_ncard (t := K.edgeSet ∪ St) ?_).trans (Set.ncard_union_le _ _)
  rw [edgeSet_sup, edgeSet_fromEdgeSet]
  exact Set.union_subset_union_right _ Set.sdiff_subset
 have h3 : St.ncard ≤ #(univ.image f) - 1 := by
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset, card_erase_of_mem hr₀]
 have h4 : 1 ≤ #(univ.image f) := Finset.card_pos.2 ⟨_, hr₀⟩
 omega
theorem nwt_nr {F : SimpleGraph V} (hF : F.IsAcyclic) {u v x y : V}
  (p : F.Walk u v) (hp : p.IsPath) (he : s(x, y) ∈ p.edges) :
  ¬ (F.deleteEdges {s(x, y)}).Reachable u v := by
 classical
 rintro ⟨q⟩
 have hq : (q.bypass.mapLe (deleteEdges_le _)).IsPath := (Walk.isPath_mapLe _).2 q.bypass_isPath
 have := (hF.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, hq⟩
 simp only [Subtype.mk.injEq] at this
 rw [this, Walk.edges_mapLe_eq_edges] at he
 have := q.bypass.edges_subset_edgeSet he
 simp [edgeSet_deleteEdges] at this
section Exchange
variable (G : SimpleGraph V) {k : ℕ}
def VF (F : Fin k -> SimpleGraph V) : Prop :=
 (∀ i, F i ≤ G /\ (F i).IsAcyclic) /\ Pairwise fun i j ↦ Disjoint (F i) (F j)
noncomputable def tE (F : Fin k -> SimpleGraph V) : ℕ := ∑ i, (F i).edgeSet.ncard
def UC (F : Fin k -> SimpleGraph V) (u v : V) : Prop := G.Adj u v /\ ∀ j, ¬ (F j).Adj u v
def ES (F F' : Fin k -> SimpleGraph V) : Prop :=
 ∃ i u v x y, UC G F u v /\ (F i).Adj x y /\
  ((F i).deleteEdges {s(x, y)} ⊔ edge u v).IsAcyclic /\
  F' = update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)
variable {G}
theorem total_update (F : Fin k -> SimpleGraph V) (i : Fin k) (X : SimpleGraph V) :
  tE (update F i X) + (F i).edgeSet.ncard = tE F + X.edgeSet.ncard := by
 simp only [tE]
 rw [show (fun j ↦ (update F i X j).edgeSet.ncard) =
   update (fun j ↦ (F j).edgeSet.ncard) i X.edgeSet.ncard from
  funext fun j ↦ apply_update (fun _ (H : SimpleGraph V) ↦ H.edgeSet.ncard) F i X j]
 rw [Finset.sum_update_of_mem (mem_univ i), Finset.sdiff_singleton_eq_erase]
 have := Finset.add_sum_erase univ (fun j ↦ (F j).edgeSet.ncard) (mem_univ i)
 omega
theorem UC.adj_iff {F : Fin k -> SimpleGraph V} {u v : V} (h : UC G F u v) {j : Fin k}
  {a b : V} (hab : s(a, b) = s(u, v)) : ¬ (F j).Adj a b := by
 rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
 . exact h.2 j
 . exact fun h' ↦ h.2 j h'.symm
theorem adj_new {F : SimpleGraph V} {x y u v a b : V}
  (h : (F.deleteEdges {s(x, y)} ⊔ edge u v).Adj a b) :
  (F.Adj a b /\ s(a, b) ≠ s(x, y)) \/ s(a, b) = s(u, v) := by
 rcases h with h | h
 .
  rw [deleteEdges_adj] at h
  exact Or.inl ⟨h.1, h.2⟩
 .
  rw [edge_adj] at h
  right
  rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  . rfl
  . exact Sym2.eq_swap
theorem VF.update {F : Fin k -> SimpleGraph V} (hF : VF G F)
  (i : Fin k) {X : SimpleGraph V}
  (hXG : X ≤ G) (hX : X.IsAcyclic)
  (hXadj : ∀ a b, X.Adj a b -> (F i).Adj a b \/ ∀ j, ¬ (F j).Adj a b) :
  VF G (update F i X) := by
 refine ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
 .
  by_cases hj : j = i
  . subst hj; simpa using ⟨hXG, hX⟩
  . simpa [hj] using hF.1 j
 .
  have key : ∀ j, j ≠ i -> Disjoint X (F j) := by
   intro j hji
   rw [nwt_da]
   intro a b hab
   rcases hXadj a b hab with h | h
   . exact (nwt_da.1 (hF.2 (Ne.symm hji))) a b h
   . exact h j
  by_cases h₁ : j₁ = i
  .
   subst h₁
   simpa [Ne.symm hj] using key j₂ (Ne.symm hj)
  .
   by_cases h₂ : j₂ = i
   .
    subst h₂
    simpa [h₁] using (key j₁ h₁).symm
   . simpa [h₁, h₂] using hF.2 hj
theorem ES.valid {F F' : Fin k -> SimpleGraph V} (hF : VF G F)
  (h : ES G F F') :
  VF G F' := by
 obtain ⟨i, u, v, x, y, huv, hxy, hac, rfl⟩ := h
 refine hF.update i (sup_le ((deleteEdges_le _).trans (hF.1 i).1)
  ((edge_le_iff _).2 (Or.inr huv.1))) hac fun a b hab ↦ ?_
 rcases adj_new hab with h | h
 . exact Or.inl h.1
 . exact Or.inr fun j ↦ huv.adj_iff h
theorem ES.total_eq [Finite V] {F F' : Fin k -> SimpleGraph V} (h : ES G F F') :
  tE F' = tE F := by
 obtain ⟨i, u, v, x, y, huv, hxy, hac, rfl⟩ := h
 have h1 := total_update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)
 have hne : u ≠ v := huv.1.ne
 have h2 : ((F i).deleteEdges {s(x, y)} ⊔ edge u v).edgeSet.ncard = (F i).edgeSet.ncard := by
  rw [edgeSet_sup, edgeSet_deleteEdges, edgeSet_edge_of_ne hne,
   Set.ncard_union_eq (s := (F i).edgeSet \ {s(x, y)}) (Set.disjoint_singleton_right.2 fun h ↦ huv.2 i h.1) (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton]
  exact Set.ncard_sdiff_singleton_add_one (show s(x, y) ∈ (F i).edgeSet from hxy) (Set.toFinite _)
 omega
theorem rOU [Finite V] {F : Fin k -> SimpleGraph V} (hF : VF G F)
  (hmax : ∀ F' : Fin k -> SimpleGraph V, VF G F' -> tE F' ≤ tE F)
  {u v : V}
  (huv : UC G F u v) (i : Fin k) :
  (F i).Reachable u v := by
 by_contra h
 have hval : VF G (update F i (F i ⊔ edge u v)) := by
  refine hF.update i (sup_le (hF.1 i).1 ((edge_le_iff _).2 (Or.inr huv.1)))
   ((hF.1 i).2.sup_edge_of_not_reachable h) fun a b hab ↦ ?_
  rcases hab with hab | hab
  . exact Or.inl hab
  .
   right
   intro j
   apply huv.adj_iff
   rw [edge_adj] at hab
   rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   . rfl
   . exact Sym2.eq_swap
 have h1 := total_update F i (F i ⊔ edge u v)
 have h2 : (F i ⊔ edge u v).edgeSet.ncard = (F i).edgeSet.ncard + 1 := by
  rw [edgeSet_sup, edgeSet_edge_of_ne huv.1.ne,
   Set.ncard_union_eq
    (Set.disjoint_singleton_right.2 (show s(u, v) ∉ (F i).edgeSet from huv.2 i))
    (Set.toFinite _)
    (Set.toFinite _), Set.ncard_singleton]
 have h3 := hmax _ hval
 omega
theorem ES.uncovered {F : Fin k -> SimpleGraph V} (hF : VF G F)
  {i : Fin k} {u v x y : V}
  (huv : UC G F u v) (hxy : (F i).Adj x y) :
  UC G (update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v)) x y := by
 refine ⟨(hF.1 i).1 hxy, fun j ↦ ?_⟩
 by_cases hj : j = i
 .
  subst hj
  simp only [update_self]
  intro h
  rcases adj_new h with h | h
  . exact h.2 rfl
  . exact huv.adj_iff h hxy
 .
  simp only [update_of_ne hj]
  exact nwt_da.1 (hF.2 (Ne.symm hj)) x y hxy
end Exchange
section Core
variable {G : SimpleGraph V} {k : ℕ}
def eG (G : SimpleGraph V) (F₀ : Fin k -> SimpleGraph V) : SimpleGraph V where
 Adj a b := ∃ F, Relation.ReflTransGen (ES G) F₀ F /\ UC G F a b
 symm := ⟨fun _ _ ⟨F, h, hu⟩ ↦ ⟨F, h, hu.1.symm, fun j h' ↦ hu.2 j h'.symm⟩⟩
 loopless := ⟨fun _ ⟨_, _, hu⟩ ↦ hu.1.ne rfl⟩
theorem eGa {F₀ : Fin k -> SimpleGraph V} {a b : V} :
  (eG G F₀).Adj a b ↔
   ∃ F, Relation.ReflTransGen (ES G) F₀ F /\ UC G F a b :=
 Iff.rfl
variable [Finite V] {F₀ : Fin k -> SimpleGraph V} (hF₀ : VF G F₀)
 (hmax : ∀ F : Fin k -> SimpleGraph V, VF G F -> tE F ≤ tE F₀)
include hF₀ hmax
omit hmax in
theorem reach_valid {F : Fin k -> SimpleGraph V} (hF : Relation.ReflTransGen (ES G) F₀ F) :
  VF G F /\ tE F = tE F₀ := by
 induction hF with
 | refl => exact ⟨hF₀, rfl⟩
 | tail _ hstep ih => exact ⟨hstep.valid ih.1, hstep.total_eq.trans ih.2⟩
theorem rUR {F : Fin k -> SimpleGraph V}
  (hF : Relation.ReflTransGen (ES G) F₀ F) {u v : V}
  (huv : UC G F u v) (i : Fin k) :
  (F i ⊓ eG G F₀).Reachable u v := by
 classical
 obtain ⟨hval, htot⟩ := reach_valid hF₀ hF
 have hr := rOU hval (fun F' hF' ↦ htot ▸ hmax F' hF') huv i
 obtain ⟨w⟩ := hr
 set p := w.bypass
 have hp : p.IsPath := w.bypass_isPath
 refine ⟨p.transfer _ fun e he ↦ ?_⟩
 induction e using Sym2.ind with
 | _ x y =>
  have hxy : (F i).Adj x y := p.edges_subset_edgeSet he
  refine ⟨hxy, eGa.2
   ⟨update F i ((F i).deleteEdges {s(x, y)} ⊔ edge u v), ?_,
    ES.uncovered hval huv hxy⟩⟩
  refine hF.tail ⟨i, u, v, x, y, huv, hxy, ?_, rfl⟩
  exact ((hval.1 i).2.anti (deleteEdges_le _)).sup_edge_of_not_reachable
   (nwt_nr (hval.1 i).2 p hp he)
theorem sRI {F F' : Fin k -> SimpleGraph V}
  (hF : Relation.ReflTransGen (ES G) F₀ F) (hstep : ES G F F')
  (j : Fin k) (a b : V) :
  (F j ⊓ eG G F₀).Reachable a b ↔ (F' j ⊓ eG G F₀).Reachable a b := by
 classical
 have hF' : Relation.ReflTransGen (ES G) F₀ F' := hF.tail hstep
 have hval := (reach_valid hF₀ hF).1
 obtain ⟨i, u, v, x, y, huv, hxy, hac, rfl⟩ := hstep
 by_cases hj : j = i
 swap
 . simp only [update_of_ne hj]
 subst hj
 simp only [update_self]
 constructor
 .
  refine nwt_rm id fun c d hcd ↦ ?_
  by_cases hc : s(c, d) = s(x, y)
  .
   have h := rUR hF₀ hmax hF' (ES.uncovered hval huv hxy) j
   simp only [update_self] at h
   rcases Sym2.eq_iff.1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   . exact h
   . exact h.symm
  .
   exact Adj.reachable
    ⟨Or.inl (deleteEdges_adj.2 ⟨hcd.1, fun h ↦ hc (Set.mem_singleton_iff.1 h)⟩), hcd.2⟩
 .
  refine nwt_rm id fun c d hcd ↦ ?_
  rcases adj_new hcd.1 with h | h
  . exact Adj.reachable ⟨h.1, hcd.2⟩
  .
   have h' := rUR hF₀ hmax hF huv j
   rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   . exact h'
   . exact h'.symm
theorem rRI {F : Fin k -> SimpleGraph V}
  (hF : Relation.ReflTransGen (ES G) F₀ F) (j : Fin k) (a b : V) :
  (F j ⊓ eG G F₀).Reachable a b ↔ (F₀ j ⊓ eG G F₀).Reachable a b := by
 induction hF with
 | refl => rfl
 | tail h hstep ih => exact (sRI hF₀ hmax h hstep j a b).symm.trans ih
end Core
theorem eFC [Finite V] (G : SimpleGraph V) (k : ℕ) :
  ∃ (F : Fin k -> SimpleGraph V) (H : SimpleGraph V), (∀ i, F i ≤ G /\ (F i).IsAcyclic) /\
   (Pairwise fun i j ↦ Disjoint (F i) (F j)) /\ H ≤ G /\
   (∀ i a b, H.Reachable a b -> (F i ⊓ H).Reachable a b) /\
   (∀ a b, G.Adj a b -> ¬ H.Adj a b -> ∃ i, (F i).Adj a b) := by
 have : Finite (SimpleGraph V) := Finite.of_injective _ fun _ _ h ↦ SimpleGraph.ext h
 have hval0 : VF G (fun _ : Fin k ↦ (⊥ : SimpleGraph V)) :=
  ⟨fun _ ↦ ⟨bot_le, isAcyclic_bot⟩, fun _ _ _ ↦ disjoint_bot_left⟩
 obtain ⟨F₀, hF₀, hmax⟩ := Set.exists_max_image
  {F : Fin k -> SimpleGraph V | VF G F} tE (Set.toFinite _) ⟨_, hval0⟩
 refine ⟨F₀, eG G F₀, hF₀.1, hF₀.2, fun a b h ↦ ?_, fun i a b hab ↦ ?_,
  fun a b hab hH ↦ ?_⟩
 .
  obtain ⟨_, _, hu⟩ := eGa.1 h
  exact hu.1
 .
  refine nwt_rm id (fun c d h ↦ ?_) hab
  obtain ⟨F, hF, hu⟩ := eGa.1 h
  exact (rRI hF₀ hmax hF i c d).1 (rUR hF₀ hmax hF hu i)
 .
  by_contra h
  exact hH (eGa.2 ⟨F₀, .refl, hab, fun j hj ↦ h ⟨j, hj⟩⟩)
theorem nwt_tp {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) (k : ℕ)
  (hcond : ∀ f : V -> V, k * (#(univ.image f) - 1) ≤ (G ⊓ (⊤ : SimpleGraph V).comap f).edgeSet.ncard) :
  ∃ T : Fin k -> SimpleGraph V, (∀ i, T i ≤ G /\ (T i).IsTree) /\ Pairwise fun i j ↦ Disjoint (T i) (T j) := by
 obtain ⟨F, H, hF, hdisj, -, hreach, hcov⟩ := eFC G k
 refine ⟨F, fun i ↦ ⟨(hF i).1, ?_⟩, hdisj⟩
 let f : V -> V := fun v ↦ Quot.out (H.connectedComponentMk v)
 have hfr : ∀ v, H.Reachable v (f v) := fun v ↦ (ConnectedComponent.exact (Quot.out_eq (H.connectedComponentMk v))).symm
 have hfeq : ∀ a b, H.Adj a b -> f a = f b := fun a b hab ↦ by simp only [f, ConnectedComponent.sound hab.reachable]
 have hcf := hcond f
 set m := #(univ.image f)
 set C := (G ⊓ (⊤ : SimpleGraph V).comap f).edgeSet
 have hC : C ⊆ ⋃ j, (F j).edgeSet ∩ C := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
   have he' : G.Adj a b /\ f a ≠ f b := by simpa [C] using he
   obtain ⟨j, hj⟩ := hcov a b he'.1 fun h ↦ he'.2 (hfeq a b h)
   exact Set.mem_iUnion.2 ⟨j, hj, he⟩
 have hsum : C.ncard ≤ ∑ j, ((F j).edgeSet ∩ C).ncard := (Set.ncard_le_ncard hC (Set.toFinite _)).trans (Set.ncard_iUnion_le_of_fintype _)
 have hbound : ∀ j, ((F j).edgeSet ∩ C).ncard + Nat.card V ≤ (F j).edgeSet.ncard + m := by
  intro j
  have hLB := nwt_cl (F j ⊓ H) f fun v ↦ hreach j _ _ (hfr v)
  have hdj : Disjoint ((F j).edgeSet ∩ C) (F j ⊓ H).edgeSet := by
   rw [Set.disjoint_left]; intro e he he'
   induction e using Sym2.ind with
   | _ a b =>
    have h1 : G.Adj a b /\ f a ≠ f b := by simpa [C] using he.2
    exact h1.2 (hfeq a b he'.2)
  have hsub : (F j).edgeSet ∩ C ∪ (F j ⊓ H).edgeSet ⊆ (F j).edgeSet := Set.union_subset Set.inter_subset_left (edgeSet_mono inf_le_left)
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _)] at this; omega
 by_contra hnt
 have hlt : ∑ j, ((F j).edgeSet ∩ C).ncard < ∑ _j : Fin k, (m - 1) := by
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ i, ?_⟩
  . have := (IsAcyclic.ncard_edgeSet_add_one_le (hF j).2).1; have := hbound j; omega
  . have h1 := IsAcyclic.ncard_edgeSet_add_one_le (hF i).2; have h2 : ¬ Nat.card V ≤ (F i).edgeSet.ncard + 1 := fun h ↦ hnt (h1.2 h); have := hbound i; omega
 simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt; omega
end NWT
namespace OMA.STS13
structure MG (V E : Type) where
 ends : E -> V × V
 loopless : ∀ e, (ends e).1 ≠ (ends e).2
namespace MG
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
def q0 (G : MG V E) (v : V) : Finset E :=
 Finset.univ.filter fun e => (G.ends e).1 = v \/ (G.ends e).2 = v
def q2 (G : MG V E) (U : Finset V) : Finset E :=
 Finset.univ.filter fun e =>
  ((G.ends e).1 ∈ U /\ (G.ends e).2 ∉ U) \/ ((G.ends e).1 ∉ U /\ (G.ends e).2 ∈ U)
def q4 (G : MG V E) (U : Finset V) : Finset E :=
 Finset.univ.filter fun e => (G.ends e).1 ∈ U /\ (G.ends e).2 ∈ U
def ja (G : MG V E) (B C : Finset V) : Finset E :=
 Finset.univ.filter fun e =>
  ((G.ends e).1 ∈ B /\ (G.ends e).2 ∈ C) \/ ((G.ends e).1 ∈ C /\ (G.ends e).2 ∈ B)
def qv (G : MG V E) : Prop :=
 ∀ v : V, (G.q0 v).card = 3
def IsBridgeless (G : MG V E) : Prop :=
 ∀ U : Finset V, (G.q2 U).card ≠ 1
def IsPerfectMatching (G : MG V E) (M : Finset E) : Prop :=
 ∀ v : V, (M ∩ G.q0 v).card = 1
omit [Fintype V] [DecidableEq E] in
lemma q1 (G : MG V E) (v : V) (e : E) :
  e ∈ G.q0 v ↔ (G.ends e).1 = v \/ (G.ends e).2 = v := by
 simp [q0]
omit [Fintype V] [DecidableEq E] in
lemma q3 (G : MG V E) (U : Finset V) (e : E) :
  e ∈ G.q2 U ↔
   ((G.ends e).1 ∈ U /\ (G.ends e).2 ∉ U) \/ ((G.ends e).1 ∉ U /\ (G.ends e).2 ∈ U) := by
 simp [q2]
omit [DecidableEq E] in
lemma qc (G : MG V E) (U : Finset V) :
  G.q2 Uᶜ = G.q2 U := by
 ext e; simp only [q3, mem_compl]
 tauto
omit [Fintype V] [DecidableEq E] in
lemma zd (G : MG V E) (v : V) :
  G.q2 {v} = G.q0 v := by
 ext e
 have hne := G.loopless e
 simp only [q3, q1, mem_singleton]; constructor
 .
  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
  . exact Or.inl h1
  . exact Or.inr h2
 .
  rintro (h1 | h2)
  . exact Or.inl ⟨h1, fun h2 => hne (h1.trans h2.symm)⟩
  . exact Or.inr ⟨fun h1 => hne (h1.trans h2.symm), h2⟩
omit [Fintype V] in
theorem zs (G : MG V E) (U : Finset V) :
  ∑ v ∈ U, (G.q0 v).card = 2 * (G.q4 U).card + (G.q2 U).card := by
 have h1 : ∀ e : E,
   (U.filter fun v => e ∈ G.q0 v).card =
    (if e ∈ G.q4 U then 2 else 0) + (if e ∈ G.q2 U then 1 else 0) := by
  intro e
  have hne := G.loopless e
  by_cases h1U : (G.ends e).1 ∈ U <;> by_cases h2U : (G.ends e).2 ∈ U
  .
   have hint : e ∈ G.q4 U := mem_filter.mpr ⟨mem_univ _, h1U, h2U⟩
   have hcut : e ∉ G.q2 U := by simp [q3, h1U, h2U]
   rw [if_pos hint, if_neg hcut, add_zero]
   have heq : (U.filter fun v => e ∈ G.q0 v) = {(G.ends e).1, (G.ends e).2} := by
    ext v; simp only [q1, mem_filter, mem_insert, mem_singleton]; constructor
    .
     rintro ⟨_, h | h⟩
     . exact Or.inl h.symm
     . exact Or.inr h.symm
    .
     rintro (rfl | rfl)
     . exact ⟨h1U, Or.inl rfl⟩
     . exact ⟨h2U, Or.inr rfl⟩
   rw [heq, card_pair hne]
  .
   have hint : e ∉ G.q4 U := by simp [q4, h1U, h2U]
   have hcut : e ∈ G.q2 U := (q3 G U e).mpr (Or.inl ⟨h1U, h2U⟩)
   rw [if_neg hint, if_pos hcut, zero_add]
   have heq : (U.filter fun v => e ∈ G.q0 v) = {(G.ends e).1} := by
    ext v; simp only [q1, mem_filter, mem_singleton]; constructor
    .
     rintro ⟨hvU, h | h⟩
     . exact h.symm
     . exact False.elim (h2U (h ▸ hvU))
    .
     rintro rfl
     exact ⟨h1U, Or.inl rfl⟩
   rw [heq, card_singleton]
  .
   have hint : e ∉ G.q4 U := by simp [q4, h1U, h2U]
   have hcut : e ∈ G.q2 U := (q3 G U e).mpr (Or.inr ⟨h1U, h2U⟩)
   rw [if_neg hint, if_pos hcut, zero_add]
   have heq : (U.filter fun v => e ∈ G.q0 v) = {(G.ends e).2} := by
    ext v; simp only [q1, mem_filter, mem_singleton]; constructor
    .
     rintro ⟨hvU, h | h⟩
     . exact False.elim (h1U (h ▸ hvU))
     . exact h.symm
    .
     rintro rfl
     exact ⟨h2U, Or.inr rfl⟩
   rw [heq, card_singleton]
  .
   have hint : e ∉ G.q4 U := by simp [q4, h1U, h2U]
   have hcut : e ∉ G.q2 U := by simp [q3, h1U, h2U]
   rw [if_neg hint, if_neg hcut, add_zero, card_eq_zero, Finset.filter_eq_empty_iff]; intro v hvU; simp only [q1, not_or]; exact ⟨fun h => h1U (h ▸ hvU), fun h => h2U (h ▸ hvU)⟩
 calc ∑ v ∈ U, (G.q0 v).card = ∑ v ∈ U, ∑ e : E, if e ∈ G.q0 v then 1 else 0 :=
    Finset.sum_congr rfl fun v _ => by rw [Finset.card_eq_sum_ones, <- sum_filter]; simp
  _ = ∑ e : E, ∑ v ∈ U, if e ∈ G.q0 v then 1 else 0 := Finset.sum_comm
  _ = ∑ e : E, (U.filter fun v => e ∈ G.q0 v).card :=
    Finset.sum_congr rfl fun e _ => by rw [card_filter]
  _ = ∑ e : E, ((if e ∈ G.q4 U then 2 else 0) + (if e ∈ G.q2 U then 1 else 0)) :=
    Finset.sum_congr rfl fun e _ => h1 e
  _ = (∑ e : E, if e ∈ G.q4 U then 2 else 0) + (∑ e : E, if e ∈ G.q2 U then 1 else 0) := sum_add_distrib
  _ = 2 * (G.q4 U).card + (G.q2 U).card := by simp [Nat.mul_comm]
theorem jf {G : MG V E} (hcubic : G.qv) :
  Even (Fintype.card V) := by
 have h := G.zs Finset.univ
 have hcut0 : G.q2 Finset.univ = ∅ := by ext e; simp [q3]
 have hsum : ∑ v ∈ (Finset.univ : Finset V), (G.q0 v).card = 3 * Fintype.card V := by
  calc ∑ v ∈ (Finset.univ : Finset V), (G.q0 v).card
    = ∑ _v ∈ (Finset.univ : Finset V), 3 := sum_congr rfl fun v _ => hcubic v
   _ = 3 * Fintype.card V := by simp [Nat.mul_comm]
 rw [hsum, hcut0, Finset.card_empty, add_zero] at h; rw [Nat.even_iff]; omega
omit [Fintype V] in
theorem zh {G : MG V E} (hcubic : G.qv) (U : Finset V) :
  Odd (G.q2 U).card ↔ Odd U.card := by
 have h := G.zs U
 have hsum : ∑ v ∈ U, (G.q0 v).card = 3 * U.card := by
  calc ∑ v ∈ U, (G.q0 v).card
    = ∑ _v ∈ U, 3 := sum_congr rfl fun v _ => hcubic v
   _ = 3 * U.card := by simp [Nat.mul_comm]
 rw [hsum] at h; simp only [Nat.odd_iff]; omega
omit [Fintype V] in
theorem kp {G : MG V E}
  (hcubic : G.qv) (hbridge : G.IsBridgeless) {U : Finset V} (hodd : Odd U.card) :
  3 ≤ (G.q2 U).card := by
 have hcut_odd : Odd (G.q2 U).card := (zh hcubic U).mpr hodd
 have hne1 : (G.q2 U).card ≠ 1 := hbridge U
 rw [Nat.odd_iff] at hcut_odd; omega
abbrev ResV (G : MG V E) (e₀ : E) :=
 { v : V // v ≠ (G.ends e₀).1 /\ v ≠ (G.ends e₀).2 }
def q0i (G : MG V E) (e₀ : E) : SimpleGraph (ResV G e₀) where
 Adj u v := u ≠ v /\ ∃ e : E,
  ((G.ends e).1 = u.1 /\ (G.ends e).2 = v.1) \/ ((G.ends e).1 = v.1 /\ (G.ends e).2 = u.1)
 symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ he => he.symm⟩⟩
 loopless := ⟨fun _ h => h.1 rfl⟩
theorem js {G : MG V E}
  (hcubic : G.qv) (hbridge : G.IsBridgeless) (e₀ : E)
  (u : Set (ResV G e₀)) :
  ¬ (q0i G e₀).IsTutteViolator u := by
 classical
 set x := (G.ends e₀).1
 set y := (G.ends e₀).2
 have hxy : x ≠ y := G.loopless e₀
 set H := q0i G e₀
 set Hdel := ((⊤ : H.Subgraph).deleteVerts u).coe
 change ¬ u.ncard < Hdel.oddComponents.ncard; rw [not_lt]
 let S : Finset V := Finset.univ.filter fun v => ∃ hv : v ≠ x /\ v ≠ y, (⟨v, hv⟩ : ResV G e₀) ∈ u
 have hScard : S.card = u.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  symm
  refine card_bij (fun (w : ResV G e₀) _ => w.1) ?_ ?_ ?_
  .
   intro w hw
   rw [Set.mem_toFinset] at hw; exact mem_filter.mpr ⟨mem_univ _, w.2, hw⟩
  . intro w₁ _ w₂ _ h; exact Subtype.ext h
  .
   intro v hv
   obtain ⟨_, hvxy, hvu⟩ := mem_filter.mp hv; exact ⟨⟨v, hvxy⟩, Set.mem_toFinset.mpr hvu, rfl⟩
 have hparity : Odd Hdel.oddComponents.ncard ↔ Odd S.card := by
  rw [SimpleGraph.odd_ncard_oddComponents]
  have hVcard : Nat.card (((⊤ : H.Subgraph).deleteVerts u).verts) + S.card + 2 = Fintype.card V := by
   let W : Finset V := Finset.univ.filter fun v =>
    ∃ hv : v ≠ x /\ v ≠ y, (⟨v, hv⟩ : ResV G e₀) ∉ u
   have hWcard : Nat.card (((⊤ : H.Subgraph).deleteVerts u).verts) = W.card := by
    rw [Nat.card_eq_fintype_card, <- Finset.card_univ]; refine card_bij (fun (w : ((⊤ : H.Subgraph).deleteVerts u).verts) _ => w.1.1) ?_ ?_ ?_
    .
     intro w _
     have hw : w.1 ∉ u := by
      have := w.2
      simpa [SimpleGraph.Subgraph.deleteVerts] using this
     exact mem_filter.mpr ⟨mem_univ _, w.1.2, hw⟩
    .
     intro w₁ _ w₂ _ h
     exact Subtype.ext (Subtype.ext h)
    .
     intro v hv
     obtain ⟨_, hvxy, hvu⟩ := mem_filter.mp hv
     have hmem : (⟨v, hvxy⟩ : ResV G e₀) ∈ ((⊤ : H.Subgraph).deleteVerts u).verts := by
      simpa [SimpleGraph.Subgraph.deleteVerts] using hvu
     exact ⟨⟨⟨v, hvxy⟩, hmem⟩, mem_univ _, rfl⟩
   rw [hWcard]
   have hdisj1 : Disjoint W S := by
    rw [Finset.disjoint_left]; intro v hvW hvS; obtain ⟨_, _, hnu⟩ := mem_filter.mp hvW; obtain ⟨_, _, hu⟩ := mem_filter.mp hvS; exact hnu hu
   have hdisj2 : Disjoint (W ∪ S) ({x, y} : Finset V) := by
    rw [Finset.disjoint_left]; intro v hvWS hvxy; simp only [mem_insert, mem_singleton] at hvxy; simp only [mem_union, W, S, mem_filter, mem_univ, true_and] at hvWS
    rcases hvWS with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> rcases hvxy with rfl | rfl <;> contradiction
   have hunion : (W ∪ S) ∪ ({x, y} : Finset V) = Finset.univ := by
    ext v; simp only [mem_univ, iff_true, mem_union, mem_insert, mem_singleton]
    by_cases hvx : v = x
    . exact Or.inr (Or.inl hvx)
    .
     by_cases hvy : v = y
     . exact Or.inr (Or.inr hvy)
     .
      by_cases hvu : (⟨v, hvx, hvy⟩ : ResV G e₀) ∈ u
      . exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _, ⟨hvx, hvy⟩, hvu⟩))
      . exact Or.inl (Or.inl (mem_filter.mpr ⟨mem_univ _, ⟨hvx, hvy⟩, hvu⟩))
   have htot := congrArg Finset.card hunion
   rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
    card_pair hxy, Finset.card_univ] at htot
   exact htot
  have heven : Even (Fintype.card V) := jf hcubic
  rw [Nat.even_iff] at heven; simp only [Nat.odd_iff]; omega
 let compV : Hdel.ConnectedComponent -> Finset V := fun C =>
  C.supp.toFinset.image (fun w => w.1.1)
 have hcompV_card : ∀ C : Hdel.ConnectedComponent, (compV C).card = C.supp.ncard := by
  intro C; rw [Set.ncard_eq_toFinset_card']
  apply card_image_of_injective
  intro a b hab; exact Subtype.ext (Subtype.ext hab)
 have hcut_outside : ∀ (C : Hdel.ConnectedComponent) (e : E),
   e ∈ G.q2 (compV C) ->
    e ≠ e₀ /\ (((G.ends e).1 ∈ compV C /\ (G.ends e).2 ∈ S ∪ ({x, y} : Finset V)) \/
         ((G.ends e).2 ∈ compV C /\ (G.ends e).1 ∈ S ∪ ({x, y} : Finset V))) := by
  intro C e he; rw [q3] at he
  have hstep : ∀ {a b : V}, a ∈ compV C -> b ∉ compV C ->
    (((G.ends e).1 = a /\ (G.ends e).2 = b) \/ ((G.ends e).1 = b /\ (G.ends e).2 = a)) ->
    e ≠ e₀ /\ b ∈ S ∪ ({x, y} : Finset V) := by
   intro a b ha hb hends; obtain ⟨wa, hwa_supp, hwa_eq⟩ := mem_image.mp ha; rw [Set.mem_toFinset] at hwa_supp
   have hax : a ≠ x := hwa_eq ▸ wa.1.2.1
   have hay : a ≠ y := hwa_eq ▸ wa.1.2.2
   have hne_e0 : e ≠ e₀ := by
    intro heq; rw [heq] at hends; rcases hends with ⟨h1, _⟩ | ⟨_, h2⟩
    . exact hax h1.symm
    . exact hay h2.symm
   refine ⟨hne_e0, ?_⟩
   by_contra hbnot
   simp only [mem_union, mem_insert, mem_singleton, not_or] at hbnot; obtain ⟨hbS, hbx, hby⟩ := hbnot
   have hbu : (⟨b, hbx, hby⟩ : ResV G e₀) ∉ u := by
    intro hmem; exact hbS (mem_filter.mpr ⟨mem_univ _, ⟨hbx, hby⟩, hmem⟩)
   have hmem_del : (⟨b, hbx, hby⟩ : ResV G e₀) ∈ ((⊤ : H.Subgraph).deleteVerts u).verts := by
    simpa [SimpleGraph.Subgraph.deleteVerts] using hbu
   let wb : ((⊤ : H.Subgraph).deleteVerts u).verts := ⟨⟨b, hbx, hby⟩, hmem_del⟩
   have hab_ne : wa.1 ≠ wb.1 := by
    intro h
    have : a = b := hwa_eq.symm.trans (congrArg Subtype.val h)
    exact hb (this ▸ ha)
   have hadjH : H.Adj wa.1 wb.1 := by
    refine ⟨hab_ne, e, ?_⟩
    simpa [hwa_eq, wb] using hends
   have hadjDel : Hdel.Adj wa wb := by
    simp only [Hdel, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
     SimpleGraph.Subgraph.top_adj, SimpleGraph.Subgraph.verts_top, Set.mem_univ, true_and]
    have hwa_nu : wa.1 ∉ u := by
     have := wa.2; simpa [SimpleGraph.Subgraph.deleteVerts] using this
    exact ⟨hwa_nu, hbu, hadjH⟩
   have hwb_supp : wb ∈ C.supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hwa_supp ⊢; exact (SimpleGraph.ConnectedComponent.eq.mpr hadjDel.reachable).symm.trans hwa_supp
   exact hb (mem_image.mpr ⟨wb, Set.mem_toFinset.mpr hwb_supp, rfl⟩)
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  .
   obtain ⟨hne0, hb⟩ := hstep h1 h2 (Or.inl ⟨rfl, rfl⟩)
   exact ⟨hne0, Or.inl ⟨h1, hb⟩⟩
  .
   obtain ⟨hne0, hb⟩ := hstep h2 h1 (Or.inr ⟨rfl, rfl⟩)
   exact ⟨hne0, Or.inr ⟨h2, hb⟩⟩
 have hcut_disj : Set.PairwiseDisjoint (Hdel.oddComponents.toFinset : Set Hdel.ConnectedComponent)
   (fun C => G.q2 (compV C)) := by
  intro C₁ _ C₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e he1 he2
  have hdisjV : Disjoint (compV C₁) (compV C₂) := by
   rw [Finset.disjoint_left]; intro v hv1 hv2; obtain ⟨w1, hw1, rfl⟩ := mem_image.mp hv1; obtain ⟨w2, hw2, hw12⟩ := mem_image.mp hv2
   have hweq : w1 = w2 := Subtype.ext (Subtype.ext hw12.symm)
   subst hweq; rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hw1 hw2; exact hne (hw1.symm.trans hw2)
  have hdisjS : ∀ C, Disjoint (compV C) (S ∪ ({x, y} : Finset V)) := by
   intro C; rw [Finset.disjoint_left]; intro v hvC hvSxy; obtain ⟨w, _, rfl⟩ := mem_image.mp hvC
   have hwnu : w.1 ∉ u := by
    have := w.2; simpa [SimpleGraph.Subgraph.deleteVerts] using this
   simp only [mem_union, mem_insert, mem_singleton, S,
    mem_filter, mem_univ, true_and] at hvSxy
   rcases hvSxy with ⟨_, hwu⟩ | hwx | hwy
   . exact hwnu hwu
   . exact w.1.2.1 hwx
   . exact w.1.2.2 hwy
  obtain ⟨_, h1⟩ := hcut_outside C₁ e he1; obtain ⟨_, h2⟩ := hcut_outside C₂ e he2; rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  . exact Finset.disjoint_left.mp hdisjV ha1 ha2
  . exact Finset.disjoint_left.mp (hdisjS C₂) ha2 hb1
  . exact Finset.disjoint_left.mp (hdisjS C₁) ha1 hb2
  . exact Finset.disjoint_left.mp hdisjV ha1 ha2
 let Ebound : Finset E :=
  ((G.q0 x).erase e₀ ∪ (G.q0 y).erase e₀) ∪ S.biUnion G.q0
 have hsub_bound : Hdel.oddComponents.toFinset.biUnion (fun C => G.q2 (compV C)) ⊆ Ebound := by
  intro e he; obtain ⟨C, _, heC⟩ := mem_biUnion.mp he; obtain ⟨hne0, hcase⟩ := hcut_outside C e heC
  have hmem_of : ∀ v ∈ S ∪ ({x, y} : Finset V), e ∈ G.q0 v -> e ∈ Ebound := by
   intro v hvSxy hvinc; simp only [mem_union, mem_insert, mem_singleton] at hvSxy; rcases hvSxy with hvS | rfl | rfl
   . exact Finset.mem_union_right _ (mem_biUnion.mpr ⟨v, hvS, hvinc⟩)
   . exact Finset.mem_union_left _ (Finset.mem_union_left _ (mem_erase.mpr ⟨hne0, hvinc⟩))
   . exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_erase.mpr ⟨hne0, hvinc⟩))
  rcases hcase with ⟨_, hb⟩ | ⟨_, ha⟩
  . exact hmem_of _ hb ((q1 G _ e).mpr (Or.inr rfl))
  . exact hmem_of _ ha ((q1 G _ e).mpr (Or.inl rfl))
 have he0_x : e₀ ∈ G.q0 x := (q1 G x e₀).mpr (Or.inl rfl)
 have he0_y : e₀ ∈ G.q0 y := (q1 G y e₀).mpr (Or.inr rfl)
 have hEbound_card : Ebound.card ≤ 3 * S.card + 4 := by
  have hx2 : ((G.q0 x).erase e₀).card = 2 := by
   have h1 := Finset.card_erase_add_one he0_x
   have h2 := hcubic x
   omega
  have hy2 : ((G.q0 y).erase e₀).card = 2 := by
   have h1 := Finset.card_erase_add_one he0_y
   have h2 := hcubic y
   omega
  have hS3 : (S.biUnion G.q0).card ≤ 3 * S.card := by
   calc (S.biUnion G.q0).card
     ≤ ∑ v ∈ S, (G.q0 v).card := card_biUnion_le
    _ = ∑ _v ∈ S, 3 := sum_congr rfl fun v _ => hcubic v
    _ = 3 * S.card := by simp [Nat.mul_comm]
  calc Ebound.card
    ≤ ((G.q0 x).erase e₀ ∪ (G.q0 y).erase e₀).card + (S.biUnion G.q0).card :=
     card_union_le _ _
   _ ≤ ((G.q0 x).erase e₀).card + ((G.q0 y).erase e₀).card + (S.biUnion G.q0).card := by
     gcongr; exact card_union_le _ _
   _ ≤ 3 * S.card + 4 := by omega
 have h3q_le : 3 * Hdel.oddComponents.ncard ≤ 3 * S.card + 4 := by
  have hcard_q : Hdel.oddComponents.toFinset.card = Hdel.oddComponents.ncard :=
   (Set.ncard_eq_toFinset_card' _).symm
  calc 3 * Hdel.oddComponents.ncard
    = ∑ _C ∈ Hdel.oddComponents.toFinset, 3 := by rw [<- hcard_q]; simp [Nat.mul_comm]
   _ ≤ ∑ C ∈ Hdel.oddComponents.toFinset, (G.q2 (compV C)).card := by
     apply sum_le_sum
     intro C hC; rw [Set.mem_toFinset] at hC
     have hoddV : Odd (compV C).card := by rw [hcompV_card C]; exact hC
     exact kp hcubic hbridge hoddV
   _ = (Hdel.oddComponents.toFinset.biUnion (fun C => G.q2 (compV C))).card :=
     (card_biUnion hcut_disj).symm
   _ ≤ Ebound.card := card_le_card hsub_bound
   _ ≤ 3 * S.card + 4 := hEbound_card
 rw [<- hScard]; simp only [Nat.odd_iff] at hparity; omega
theorem q0f {G : MG V E}
  (hcubic : G.qv) (hbridge : G.IsBridgeless) (e₀ : E) :
  ∃ M : Finset E, G.IsPerfectMatching M /\ e₀ ∈ M := by
 classical
 set x := (G.ends e₀).1
 set y := (G.ends e₀).2
 set H := q0i G e₀
 have hpm : ∃ M_H : H.Subgraph, M_H.IsPerfectMatching :=
  SimpleGraph.tutte.mpr (js hcubic hbridge e₀)
 obtain ⟨M_H, hM_H⟩ := hpm
 have hpm_iff := (SimpleGraph.Subgraph.isPerfectMatching_iff (M := M_H)).mp hM_H
 have hlift : ∀ s : Sym2 (ResV G e₀), s ∈ M_H.edgeSet ->
   ∃ e : E, s((G.ends e).1, (G.ends e).2) = Sym2.map Subtype.val s := by
  intro s hs
  induction s using Sym2.ind with
  | _ a b =>
   have hadj : H.Adj a b := M_H.adj_sub hs
   obtain ⟨_, e, he⟩ := hadj; refine ⟨e, ?_⟩; simp only [Sym2.map_mk]; rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . rw [h1, h2]
   . rw [h1, h2, Sym2.eq_swap]
 let liftEdge : { s : Sym2 (ResV G e₀) // s ∈ M_H.edgeSet.toFinset } -> E := fun s =>
  Classical.choose (hlift s.1 (Set.mem_toFinset.mp s.2))
 have hlift_spec : ∀ s : { s : Sym2 (ResV G e₀) // s ∈ M_H.edgeSet.toFinset },
   s((G.ends (liftEdge s)).1, (G.ends (liftEdge s)).2) = Sym2.map Subtype.val s.1 := fun s =>
  Classical.choose_spec (hlift s.1 (Set.mem_toFinset.mp s.2))
 let Mres : Finset E := M_H.edgeSet.toFinset.attach.image liftEdge
 let M : Finset E := insert e₀ Mres
 refine ⟨M, ?_, mem_insert_self e₀ Mres⟩; intro v
 by_cases hvx : v = x
 .
  subst hvx
  have heq : M ∩ G.q0 x = {e₀} := by
   ext e; simp only [mem_inter, mem_singleton, M, mem_insert]; constructor
   .
    rintro ⟨rfl | heRes, heinc⟩
    . rfl
    .
     obtain ⟨s, _, rfl⟩ := mem_image.mp heRes
     have hspec := hlift_spec s
     have hx_in : x ∈ s((G.ends (liftEdge s)).1, (G.ends (liftEdge s)).2) := by
      rw [q1] at heinc; rw [Sym2.mem_iff]; exact heinc.imp Eq.symm Eq.symm
     rw [hspec, Sym2.mem_map] at hx_in
     obtain ⟨w, _, hwx⟩ := hx_in
     exact False.elim (w.2.1 hwx)
   .
    intro heq
    rw [heq]; exact ⟨Or.inl rfl, (q1 G x e₀).mpr (Or.inl rfl)⟩
  rw [heq, card_singleton]
 .
  by_cases hvy : v = y
  .
   subst hvy
   have heq : M ∩ G.q0 y = {e₀} := by
    ext e; simp only [mem_inter, mem_singleton, M, mem_insert]; constructor
    .
     rintro ⟨rfl | heRes, heinc⟩
     . rfl
     .
      obtain ⟨s, _, rfl⟩ := mem_image.mp heRes
      have hspec := hlift_spec s
      have hy_in : y ∈ s((G.ends (liftEdge s)).1, (G.ends (liftEdge s)).2) := by
       rw [q1] at heinc; rw [Sym2.mem_iff]; exact heinc.imp Eq.symm Eq.symm
      rw [hspec, Sym2.mem_map] at hy_in
      obtain ⟨w, _, hwy⟩ := hy_in
      exact False.elim (w.2.2 hwy)
    .
     intro heq
     rw [heq]; exact ⟨Or.inl rfl, (q1 G y e₀).mpr (Or.inr rfl)⟩
   rw [heq, card_singleton]
  .
   let u : ResV G e₀ := ⟨v, hvx, hvy⟩
   obtain ⟨w, huw, huniq⟩ := hpm_iff u
   let s₀ : { s : Sym2 (ResV G e₀) // s ∈ M_H.edgeSet.toFinset } :=
    ⟨s(u, w), Set.mem_toFinset.mpr huw⟩
   have heq : M ∩ G.q0 v = {liftEdge s₀} := by
    ext e; simp only [mem_inter, mem_singleton, M, mem_insert]; constructor
    .
     rintro ⟨rfl | heRes, heinc⟩
     .
      rw [q1] at heinc
      rcases heinc with h1 | h2
      . exact False.elim (hvx h1.symm)
      . exact False.elim (hvy h2.symm)
     .
      obtain ⟨s, _, rfl⟩ := mem_image.mp heRes
      have hspec := hlift_spec s
      have hv_in : v ∈ s((G.ends (liftEdge s)).1, (G.ends (liftEdge s)).2) := by
       rw [q1] at heinc; rw [Sym2.mem_iff]; exact heinc.imp Eq.symm Eq.symm
      rw [hspec, Sym2.mem_map] at hv_in
      obtain ⟨a, ha_in, hav⟩ := hv_in
      have hau : a = u := Subtype.ext hav
      subst hau
      have hs_eq : s = s₀ := by
       apply Subtype.ext
       have hs_edge : s.1 ∈ M_H.edgeSet := Set.mem_toFinset.mp s.2
       rcases s with ⟨sval, hsval⟩
       induction sval using Sym2.ind with
       | _ p q =>
        dsimp only at ha_in hs_edge ⊢; rcases Sym2.mem_iff.mp ha_in with rfl | rfl
        .
         have hqw : q = w := huniq q hs_edge
         rw [hqw]
        .
         have hpw : p = w := huniq p hs_edge.symm
         rw [hpw, Sym2.eq_swap]
      rw [hs_eq]
    .
     rintro rfl
     refine ⟨Or.inr (mem_image.mpr ⟨s₀, mem_attach _ _, rfl⟩), ?_⟩
     have hspec := hlift_spec s₀
     have hv_in : v ∈ Sym2.map Subtype.val s₀.1 := by
      simp [s₀, u]
     rw [<- hspec, Sym2.mem_iff] at hv_in
     exact (q1 G v _).mpr (hv_in.imp Eq.symm Eq.symm)
   rw [heq, card_singleton]
theorem q0p (G : MG V E) (F : Finset E) (U W : Finset V) :
  (F ∩ G.q2 U).card + (F ∩ G.q2 W).card =
   (F ∩ G.q2 (U ∩ W)).card + (F ∩ G.q2 (U ∪ W)ᶜ).card +
    2 * (F ∩ G.ja (U \ W) (W \ U)).card := by
 have hpt : ∀ e : E,
   (if e ∈ F ∩ G.q2 U then 1 else 0) + (if e ∈ F ∩ G.q2 W then 1 else 0) =
    (if e ∈ F ∩ G.q2 (U ∩ W) then 1 else 0) +
    (if e ∈ F ∩ G.q2 (U ∪ W)ᶜ then 1 else 0) +
    2 * (if e ∈ F ∩ G.ja (U \ W) (W \ U) then 1 else 0) := by
  intro e
  by_cases heF : e ∈ F
  .
   simp only [mem_inter, heF, true_and, q3, ja,
    mem_filter, mem_univ, mem_union, mem_compl, mem_sdiff]
   by_cases h1U : (G.ends e).1 ∈ U <;> by_cases h1W : (G.ends e).1 ∈ W <;>
    by_cases h2U : (G.ends e).2 ∈ U <;> by_cases h2W : (G.ends e).2 ∈ W <;>
    simp [h1U, h1W, h2U, h2W]
  . simp [heF]
 have hsum :
   ∑ e : E, ((if e ∈ F ∩ G.q2 U then 1 else 0) + (if e ∈ F ∩ G.q2 W then 1 else 0)) =
   ∑ e : E, ((if e ∈ F ∩ G.q2 (U ∩ W) then 1 else 0) +
    (if e ∈ F ∩ G.q2 (U ∪ W)ᶜ then 1 else 0) +
    2 * (if e ∈ F ∩ G.ja (U \ W) (W \ U) then 1 else 0)) :=
  sum_congr rfl fun e _ => hpt e
 simp only [sum_add_distrib, <- Finset.mul_sum, sum_boole, Finset.filter_mem_eq_inter,
  univ_inter] at hsum
 exact hsum
def kf (G : MG V E) (U : Finset V) : Finset E :=
 Finset.univ.filter fun e => (G.ends e).1 ∈ U \/ (G.ends e).2 ∈ U
omit [Fintype V] [DecidableEq E] in
lemma k4 (G : MG V E) (U : Finset V) (e : E) :
  e ∈ G.kf U ↔ (G.ends e).1 ∈ U \/ (G.ends e).2 ∈ U := by
 simp [kf]
def k6 (U : Finset V) (v : V) : Option { x : V // x ∈ U } :=
 if hv : v ∈ U then some ⟨v, hv⟩ else none
def k7 (G : MG V E) (U : Finset V) :
  MG (Option { x : V // x ∈ U }) { e : E // e ∈ G.kf U } where
 ends e := (k6 U (G.ends e.1).1, k6 U (G.ends e.1).2)
 loopless e := by
  have he := (k4 G U e.1).mp e.2
  have hne := G.loopless e.1
  dsimp only [k6]
  by_cases h1 : (G.ends e.1).1 ∈ U <;> by_cases h2 : (G.ends e.1).2 ∈ U
  .
   simp only [dif_pos h1, dif_pos h2]
   intro h; exact hne (congrArg Subtype.val (Option.some.inj h))
  . simp [h1, h2]
  . simp [h1, h2]
  . exact False.elim (he.elim h1 h2)
omit [Fintype V] [DecidableEq E] in
lemma k9 (G : MG V E) (U : Finset V)
  (e : { e : E // e ∈ G.kf U }) :
  e ∈ (G.k7 U).q0 none ↔ e.1 ∈ G.q2 U := by
 rw [q1, q3]
 have hside := (k4 G U e.1).mp e.2
 dsimp only [k7, k6]
 by_cases h1 : (G.ends e.1).1 ∈ U <;> by_cases h2 : (G.ends e.1).2 ∈ U <;>
  simp [h1, h2] at hside ⊢
omit [Fintype V] [DecidableEq E] in
lemma k8 (G : MG V E) (U : Finset V)
  (u : { x : V // x ∈ U }) (e : { e : E // e ∈ G.kf U }) :
  e ∈ (G.k7 U).q0 (some u) ↔ e.1 ∈ G.q0 u.1 := by
 rw [q1, q1]; dsimp only [k7, k6]
 by_cases h1 : (G.ends e.1).1 ∈ U <;> by_cases h2 : (G.ends e.1).2 ∈ U
 . simp [h1, h2, Subtype.ext_iff]
 .
  simp only [dif_pos h1, dif_neg h2, Option.some.injEq, reduceCtorEq, or_false, Subtype.ext_iff]
  exact ⟨Or.inl, fun h => h.elim id fun h2eq => False.elim (h2 (h2eq.symm ▸ u.2))⟩
 .
  simp only [dif_neg h1, dif_pos h2, reduceCtorEq, Option.some.injEq, false_or, Subtype.ext_iff]
  exact ⟨Or.inr, fun h => h.elim (fun h1eq => False.elim (h1 (h1eq.symm ▸ u.2))) id⟩
 .
  have hside := (k4 G U e.1).mp e.2
  exact False.elim (hside.elim h1 h2)
omit [Fintype V] [DecidableEq E] in
lemma ji {G : MG V E} (hcubic : G.qv)
  {U : Finset V} (hcut3 : (G.q2 U).card = 3) :
  (G.k7 U).qv := by
 intro v
 cases v with
 | none =>
  rw [<- hcut3]; refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  . intro e he; exact (k9 G U e).mp he
  . intro e₁ _ e₂ _ h; exact Subtype.ext h
  .
   intro e he
   have hside : e ∈ G.kf U := by
    rw [q3] at he; rw [k4]; tauto
   exact ⟨⟨e, hside⟩, (k9 G U ⟨e, hside⟩).mpr he, rfl⟩
 | some u =>
  rw [<- hcubic u.1]; refine card_bij (fun e _ => e.1) ?_ ?_ ?_
  . intro e he; exact (k8 G U u e).mp he
  . intro e₁ _ e₂ _ h; exact Subtype.ext h
  .
   intro e he
   have hside : e ∈ G.kf U := by
    rw [q1] at he; rw [k4]; rcases he with h1 | h2
    . exact Or.inl (h1.symm ▸ u.2)
    . exact Or.inr (h2.symm ▸ u.2)
   exact ⟨⟨e, hside⟩, (k8 G U u ⟨e, hside⟩).mpr he, rfl⟩
omit [DecidableEq E] in
lemma kx (G : MG V E) (U : Finset V)
  (S : Finset (Option { x : V // x ∈ U })) :
  ((G.k7 U).q2 S).card =
   (G.q2 (Finset.univ.filter fun v => k6 U v ∈ S)).card := by
 refine card_bij (fun e _ => e.1) ?_ ?_ ?_
 .
  intro e he
  rw [q3] at he ⊢
  simpa [k7] using he
 . intro e₁ _ e₂ _ h; exact Subtype.ext h
 .
  intro e he
  rw [q3] at he; simp only [mem_filter, mem_univ, true_and] at he
  have hside : e ∈ G.kf U := by
   rw [k4]
   by_contra hnot
   push Not at hnot
   have h1 : k6 U (G.ends e).1 = none := by simp [k6, hnot.1]
   have h2 : k6 U (G.ends e).2 = none := by simp [k6, hnot.2]
   rw [h1, h2] at he
   tauto
  refine ⟨⟨e, hside⟩, ?_, rfl⟩; rw [q3]; exact he
omit [DecidableEq E] in
lemma zt {G : MG V E} (hbridge : G.IsBridgeless) (U : Finset V) :
  (G.k7 U).IsBridgeless := by
 intro S; rw [kx]; exact hbridge _
theorem jt :
  ∀ (k : ℕ) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (G : MG V E), Fintype.card V = k ->
   G.qv -> G.IsBridgeless -> ∀ e₀ : E,
   ∃ M : Finset E, G.IsPerfectMatching M /\ e₀ ∈ M /\
    ∀ U : Finset V, (G.q2 U).card = 3 -> (M ∩ G.q2 U).card = 1 := by
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
  intro V E _ _ _ _ G hk hcubic hbridge e₀
  classical
  by_cases hnontriv : ∃ U : Finset V, (G.q2 U).card = 3 /\ 2 ≤ U.card /\ 2 ≤ Uᶜ.card
  ·
   obtain ⟨U₀, hU0_cut, hU0_ge, hU0c_ge⟩ := hnontriv
   have hU_exists : ∃ U : Finset V, (G.q2 U).card = 3 /\ 2 ≤ U.card /\ 2 ≤ Uᶜ.card /\
     e₀ ∈ G.kf U := by
    by_cases he0U : e₀ ∈ G.kf U₀
    . exact ⟨U₀, hU0_cut, hU0_ge, hU0c_ge, he0U⟩
    .
     refine ⟨U₀ᶜ, by rwa [G.qc], hU0c_ge, by simpa using hU0_ge, ?_⟩
     rw [k4, not_or] at he0U; rw [k4, mem_compl]; exact Or.inl he0U.1
   obtain ⟨U, hU_cut, hU_ge, hUc_ge, he0_side⟩ := hU_exists
   have hcard_split : U.card + Uᶜ.card = k := by
    rw [Finset.card_add_card_compl, hk]
   let G₁ := G.k7 U
   let G₂ := G.k7 Uᶜ
   have hG1_card : Fintype.card (Option { x : V // x ∈ U }) < k := by
    simp only [Fintype.card_option, Fintype.card_coe]; omega
   have hG2_card : Fintype.card (Option { x : V // x ∈ Uᶜ }) < k := by
    simp only [Fintype.card_option, Fintype.card_coe]; omega
   have hG1_cubic := ji hcubic hU_cut
   have hG1_bridge := zt hbridge U
   have hUc_cut : (G.q2 Uᶜ).card = 3 := by rwa [G.qc]
   have hG2_cubic := ji hcubic hUc_cut
   have hG2_bridge := zt hbridge Uᶜ
   obtain ⟨M₁, hM1_pm, he0_M1, hM1_3cut⟩ :=
    ih _ hG1_card G₁ rfl hG1_cubic hG1_bridge ⟨e₀, he0_side⟩
   have hnone1 : (M₁ ∩ G₁.q0 none).card = 1 := hM1_pm none
   obtain ⟨f₁, hf1_eq⟩ := card_eq_one.mp hnone1
   have hf1_mem : f₁ ∈ M₁ ∩ G₁.q0 none := hf1_eq.symm ▸ mem_singleton_self f₁
   have hf1_M1 : f₁ ∈ M₁ := (mem_inter.mp hf1_mem).1
   have hf1_cut : f₁.1 ∈ G.q2 U :=
    (k9 G U f₁).mp (mem_inter.mp hf1_mem).2
   have hf1_side2 : f₁.1 ∈ G.kf Uᶜ := by
    rw [q3] at hf1_cut; rw [k4]; simp only [mem_compl]
    tauto
   obtain ⟨M₂, hM2_pm, hf1_M2, hM2_3cut⟩ :=
    ih _ hG2_card G₂ rfl hG2_cubic hG2_bridge ⟨f₁.1, hf1_side2⟩
   let M₁E : Finset E := M₁.image Subtype.val
   let M₂E : Finset E := M₂.image Subtype.val
   let M : Finset E := M₁E ∪ M₂E
   have hM1E_cut : M₁E ∩ G.q2 U = {f₁.1} := by
    ext e; simp only [mem_inter, mem_singleton, M₁E, mem_image]; constructor
    .
     rintro ⟨⟨⟨e', he'⟩, he'M1, rfl⟩, hecut⟩
     have he'inc : (⟨e', he'⟩ : { e : E // e ∈ G.kf U }) ∈ G₁.q0 none :=
      (k9 G U ⟨e', he'⟩).mpr hecut
     have hmem : (⟨e', he'⟩ : { e : E // e ∈ G.kf U }) ∈ M₁ ∩ G₁.q0 none :=
      mem_inter.mpr ⟨he'M1, he'inc⟩
     rw [hf1_eq, mem_singleton] at hmem; exact congrArg Subtype.val hmem
    .
     rintro rfl
     exact ⟨⟨f₁, hf1_M1, rfl⟩, hf1_cut⟩
   have hM2E_cut : M₂E ∩ G.q2 U = {f₁.1} := by
    have hnone2 : (M₂ ∩ G₂.q0 none).card = 1 := hM2_pm none
    have hf1_cutc : f₁.1 ∈ G.q2 Uᶜ := by rwa [G.qc]
    have hf1_inc2 : (⟨f₁.1, hf1_side2⟩ : { e : E // e ∈ G.kf Uᶜ }) ∈ G₂.q0 none :=
     (k9 G Uᶜ ⟨f₁.1, hf1_side2⟩).mpr hf1_cutc
    have hmem2 : (⟨f₁.1, hf1_side2⟩ : { e : E // e ∈ G.kf Uᶜ }) ∈ M₂ ∩ G₂.q0 none :=
     mem_inter.mpr ⟨hf1_M2, hf1_inc2⟩
    have hsing2 : M₂ ∩ G₂.q0 none = {⟨f₁.1, hf1_side2⟩} := by
     obtain ⟨g, hg⟩ := card_eq_one.mp hnone2; rw [hg] at hmem2 ⊢; rw [mem_singleton.mp hmem2]
    ext e; simp only [mem_inter, mem_singleton, M₂E, mem_image]; constructor
    .
     rintro ⟨⟨⟨e', he'⟩, he'M2, rfl⟩, hecut⟩
     have hecutc : e' ∈ G.q2 Uᶜ := by rwa [G.qc]
     have he'inc : (⟨e', he'⟩ : { e : E // e ∈ G.kf Uᶜ }) ∈ G₂.q0 none :=
      (k9 G Uᶜ ⟨e', he'⟩).mpr hecutc
     have hmem : (⟨e', he'⟩ : { e : E // e ∈ G.kf Uᶜ }) ∈ M₂ ∩ G₂.q0 none :=
      mem_inter.mpr ⟨he'M2, he'inc⟩
     rw [hsing2, mem_singleton] at hmem; exact congrArg Subtype.val hmem
    .
     rintro rfl
     exact ⟨⟨⟨f₁.1, hf1_side2⟩, hf1_M2, rfl⟩, hf1_cut⟩
   have hM_side1 : ∀ X : Finset E, X ⊆ G.kf U -> M ∩ X = M₁E ∩ X := by
    intro X hX; ext e; simp only [mem_inter, M, mem_union]; constructor
    .
     rintro ⟨h1 | h2, heX⟩
     . exact ⟨h1, heX⟩
     .
      obtain ⟨⟨e', he'2⟩, he'M2, rfl⟩ := mem_image.mp h2
      dsimp only at heX ⊢
      have he'1 := (k4 G U e').mp (hX heX)
      have he'2p := (k4 G Uᶜ e').mp he'2
      simp only [mem_compl] at he'2p
      have hecut : e' ∈ G.q2 U := by
       rw [q3]; tauto
      have he_eq : e' = f₁.1 := by
       have : e' ∈ M₂E ∩ G.q2 U :=
        mem_inter.mpr ⟨mem_image.mpr ⟨⟨e', he'2⟩, he'M2, rfl⟩, hecut⟩
       rwa [hM2E_cut, mem_singleton] at this
      exact ⟨he_eq ▸ mem_image.mpr ⟨f₁, hf1_M1, rfl⟩, heX⟩
    .
     rintro ⟨h1, heX⟩
     exact ⟨Or.inl h1, heX⟩
   have hM_side2 : ∀ X : Finset E, X ⊆ G.kf Uᶜ -> M ∩ X = M₂E ∩ X := by
    intro X hX; ext e; simp only [mem_inter, M, mem_union]; constructor
    .
     rintro ⟨h1 | h2, heX⟩
     .
      obtain ⟨⟨e', he'1⟩, he'M1, rfl⟩ := mem_image.mp h1
      dsimp only at heX ⊢
      have he'2 := (k4 G Uᶜ e').mp (hX heX)
      have he'1p := (k4 G U e').mp he'1
      simp only [mem_compl] at he'2
      have hecut : e' ∈ G.q2 U := by
       rw [q3]; tauto
      have he_eq : e' = f₁.1 := by
       have : e' ∈ M₁E ∩ G.q2 U :=
        mem_inter.mpr ⟨mem_image.mpr ⟨⟨e', he'1⟩, he'M1, rfl⟩, hecut⟩
       rwa [hM1E_cut, mem_singleton] at this
      exact ⟨he_eq ▸ mem_image.mpr ⟨⟨f₁.1, hf1_side2⟩, hf1_M2, rfl⟩, heX⟩
     . exact ⟨h2, heX⟩
    .
     rintro ⟨h2, heX⟩
     exact ⟨Or.inr h2, heX⟩
   refine ⟨M, ?_, Finset.mem_union_left _ (mem_image.mpr ⟨⟨e₀, he0_side⟩, he0_M1, rfl⟩), ?_⟩
   ·
    intro v
    by_cases hv : v ∈ U
    .
     have hsub : G.q0 v ⊆ G.kf U := by
      intro e he; rw [q1] at he; rw [k4]; rcases he with h1 | h2
      . exact Or.inl (h1.symm ▸ hv)
      . exact Or.inr (h2.symm ▸ hv)
     rw [hM_side1 _ hsub, <- hM1_pm (some ⟨v, hv⟩)]
     symm
     refine card_bij (fun e _ => e.1) ?_ ?_ ?_
     .
      intro e he
      obtain ⟨heM1, heinc⟩ := mem_inter.mp he; exact mem_inter.mpr
       ⟨mem_image.mpr ⟨e, heM1, rfl⟩, (k8 G U ⟨v, hv⟩ e).mp heinc⟩
     . intro e₁ _ e₂ _ h; exact Subtype.ext h
     .
      intro e he
      obtain ⟨heM1E, heinc⟩ := mem_inter.mp he; obtain ⟨e', he'M1, rfl⟩ := mem_image.mp heM1E; exact ⟨e', mem_inter.mpr ⟨he'M1, (k8 G U ⟨v, hv⟩ e').mpr heinc⟩, rfl⟩
    .
     have hv' : v ∈ Uᶜ := mem_compl.mpr hv
     have hsub : G.q0 v ⊆ G.kf Uᶜ := by
      intro e he; rw [q1] at he; rw [k4]; rcases he with h1 | h2
      . exact Or.inl (h1.symm ▸ hv')
      . exact Or.inr (h2.symm ▸ hv')
     rw [hM_side2 _ hsub, <- hM2_pm (some ⟨v, hv'⟩)]
     symm
     refine card_bij (fun e _ => e.1) ?_ ?_ ?_
     .
      intro e he
      obtain ⟨heM2, heinc⟩ := mem_inter.mp he; exact mem_inter.mpr
       ⟨mem_image.mpr ⟨e, heM2, rfl⟩, (k8 G Uᶜ ⟨v, hv'⟩ e).mp heinc⟩
     . intro e₁ _ e₂ _ h; exact Subtype.ext h
     .
      intro e he
      obtain ⟨heM2E, heinc⟩ := mem_inter.mp he; obtain ⟨e', he'M2, rfl⟩ := mem_image.mp heM2E; exact ⟨e', mem_inter.mpr ⟨he'M2, (k8 G Uᶜ ⟨v, hv'⟩ e').mpr heinc⟩, rfl⟩
   ·
    intro W₀ hW0_cut
    have hsubU : ∀ A : Finset V, A ⊆ U -> (G.q2 A).card = 3 -> (M ∩ G.q2 A).card = 1 := by
     intro A hAU hA3
     let SA : Finset (Option { x : V // x ∈ U }) :=
      Finset.univ.filter fun o => match o with | some u => u.1 ∈ A | none => False
     have hpre : (Finset.univ.filter fun v => k6 U v ∈ SA) = A := by
      ext v; simp only [mem_filter, mem_univ, true_and, SA, k6]
      split_ifs with hvU
      . simp
      . simp only [false_iff]; exact fun hvA => hvU (hAU hvA)
     have hSA3 : (G₁.q2 SA).card = 3 := by
      rw [kx, hpre, hA3]
     have hM1A := hM1_3cut SA hSA3
     have hA_side : G.q2 A ⊆ G.kf U := by
      intro e he; rw [q3] at he; rw [k4]; rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
      . exact Or.inl (hAU h1)
      . exact Or.inr (hAU h2)
     rw [hM_side1 _ hA_side, <- hM1A]
     symm
     refine card_bij (fun e _ => e.1) ?_ ?_ ?_
     .
      intro e he
      obtain ⟨heM1, hecut⟩ := mem_inter.mp he; refine mem_inter.mpr ⟨mem_image.mpr ⟨e, heM1, rfl⟩, ?_⟩; rw [q3] at hecut ⊢
      have hmem1 : k6 U (G.ends e.1).1 ∈ SA ↔ (G.ends e.1).1 ∈ A := by
       have := congrArg (fun S => (G.ends e.1).1 ∈ S) hpre; simpa using this
      have hmem2 : k6 U (G.ends e.1).2 ∈ SA ↔ (G.ends e.1).2 ∈ A := by
       have := congrArg (fun S => (G.ends e.1).2 ∈ S) hpre; simpa using this
      dsimp only [G₁, k7] at hecut
      rwa [hmem1, hmem2] at hecut
     . intro e₁ _ e₂ _ h; exact Subtype.ext h
     .
      intro e he
      obtain ⟨heM1E, hecut⟩ := mem_inter.mp he; obtain ⟨e', he'M1, rfl⟩ := mem_image.mp heM1E; refine ⟨e', mem_inter.mpr ⟨he'M1, ?_⟩, rfl⟩; rw [q3] at hecut ⊢
      have hmem1 : k6 U (G.ends e'.1).1 ∈ SA ↔ (G.ends e'.1).1 ∈ A := by
       have := congrArg (fun S => (G.ends e'.1).1 ∈ S) hpre; simpa using this
      have hmem2 : k6 U (G.ends e'.1).2 ∈ SA ↔ (G.ends e'.1).2 ∈ A := by
       have := congrArg (fun S => (G.ends e'.1).2 ∈ S) hpre; simpa using this
      dsimp only [G₁, k7]
      rwa [hmem1, hmem2]
    have hsubUc : ∀ D : Finset V, D ⊆ Uᶜ -> (G.q2 D).card = 3 -> (M ∩ G.q2 D).card = 1 := by
     intro D hDUc hD3
     let SD : Finset (Option { x : V // x ∈ Uᶜ }) :=
      Finset.univ.filter fun o => match o with | some u => u.1 ∈ D | none => False
     have hpre : (Finset.univ.filter fun v => k6 Uᶜ v ∈ SD) = D := by
      ext v; simp only [mem_filter, mem_univ, true_and, SD, k6]
      split_ifs with hvUc
      . simp
      . simp only [false_iff]; exact fun hvD => hvUc (hDUc hvD)
     have hSD3 : (G₂.q2 SD).card = 3 := by
      rw [kx, hpre, hD3]
     have hM2D := hM2_3cut SD hSD3
     have hD_side : G.q2 D ⊆ G.kf Uᶜ := by
      intro e he; rw [q3] at he; rw [k4]; rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
      . exact Or.inl (hDUc h1)
      . exact Or.inr (hDUc h2)
     rw [hM_side2 _ hD_side, <- hM2D]
     symm
     refine card_bij (fun e _ => e.1) ?_ ?_ ?_
     .
      intro e he
      obtain ⟨heM2, hecut⟩ := mem_inter.mp he; refine mem_inter.mpr ⟨mem_image.mpr ⟨e, heM2, rfl⟩, ?_⟩; rw [q3] at hecut ⊢
      have hmem1 : k6 Uᶜ (G.ends e.1).1 ∈ SD ↔ (G.ends e.1).1 ∈ D := by
       have := congrArg (fun S => (G.ends e.1).1 ∈ S) hpre; simpa using this
      have hmem2 : k6 Uᶜ (G.ends e.1).2 ∈ SD ↔ (G.ends e.1).2 ∈ D := by
       have := congrArg (fun S => (G.ends e.1).2 ∈ S) hpre; simpa using this
      dsimp only [G₂, k7] at hecut
      rwa [hmem1, hmem2] at hecut
     . intro e₁ _ e₂ _ h; exact Subtype.ext h
     .
      intro e he
      obtain ⟨heM2E, hecut⟩ := mem_inter.mp he; obtain ⟨e', he'M2, rfl⟩ := mem_image.mp heM2E; refine ⟨e', mem_inter.mpr ⟨he'M2, ?_⟩, rfl⟩; rw [q3] at hecut ⊢
      have hmem1 : k6 Uᶜ (G.ends e'.1).1 ∈ SD ↔ (G.ends e'.1).1 ∈ D := by
       have := congrArg (fun S => (G.ends e'.1).1 ∈ S) hpre; simpa using this
      have hmem2 : k6 Uᶜ (G.ends e'.1).2 ∈ SD ↔ (G.ends e'.1).2 ∈ D := by
       have := congrArg (fun S => (G.ends e'.1).2 ∈ S) hpre; simpa using this
      dsimp only [G₂, k7]
      rwa [hmem1, hmem2]
    have hU_odd : Odd U.card := (zh hcubic U).mp (by rw [hU_cut]; exact ⟨1, rfl⟩)
    have hW0_odd : Odd W₀.card := (zh hcubic W₀).mp (by rw [hW0_cut]; exact ⟨1, rfl⟩)
    have hW_exists : ∃ W : Finset V, G.q2 W = G.q2 W₀ /\ Odd (U ∩ W).card /\ Odd (U ∪ W)ᶜ.card := by
     have hevenV := jf hcubic
     have hsplit : (U ∩ W₀).card + (U \ W₀).card = U.card := Finset.card_inter_add_card_sdiff U W₀
     by_cases hoddA : Odd (U ∩ W₀).card
     .
      refine ⟨W₀, rfl, hoddA, ?_⟩
      have h1 := card_union_add_card_inter U W₀
      have h2 := Finset.card_add_card_compl (U ∪ W₀)
      rw [Nat.even_iff] at hevenV; simp only [Nat.odd_iff] at hU_odd hW0_odd hoddA ⊢; omega
     .
      refine ⟨W₀ᶜ, G.qc W₀, ?_, ?_⟩
      .
       have heq : U ∩ W₀ᶜ = U \ W₀ := by ext v; simp [mem_sdiff]
       rw [heq]; simp only [Nat.odd_iff] at hU_odd hoddA ⊢; omega
      .
       have hW0c_odd : Odd W₀ᶜ.card := by
        have := Finset.card_add_card_compl W₀
        rw [Nat.even_iff] at hevenV; simp only [Nat.odd_iff] at hW0_odd ⊢; omega
       have heq : U ∩ W₀ᶜ = U \ W₀ := by ext v; simp [mem_sdiff]
       have h1 := card_union_add_card_inter U W₀ᶜ
       have h2 := Finset.card_add_card_compl (U ∪ W₀ᶜ)
       rw [heq] at h1; rw [Nat.even_iff] at hevenV; simp only [Nat.odd_iff] at hU_odd hW0c_odd hoddA ⊢; omega
    obtain ⟨W, hW_eq, hA_odd, hD_odd⟩ := hW_exists; rw [<- hW_eq]
    have hW_cut : (G.q2 W).card = 3 := by rw [hW_eq, hW0_cut]
    have hA_ge3 := kp hcubic hbridge hA_odd
    have hD_ge3 := kp hcubic hbridge hD_odd
    have hsubmod_all := G.q0p Finset.univ U W
    simp only [univ_inter] at hsubmod_all
    have hA3 : (G.q2 (U ∩ W)).card = 3 := by omega
    have hD3 : (G.q2 (U ∪ W)ᶜ).card = 3 := by omega
    have hBC0 : (G.ja (U \ W) (W \ U)).card = 0 := by omega
    have hMBC0 : (M ∩ G.ja (U \ W) (W \ U)).card = 0 :=
     Nat.eq_zero_of_le_zero ((card_le_card inter_subset_right).trans hBC0.le)
    have hMA1 : (M ∩ G.q2 (U ∩ W)).card = 1 :=
     hsubU (U ∩ W) inter_subset_left hA3
    have hMD1 : (M ∩ G.q2 (U ∪ W)ᶜ).card = 1 := by
     apply hsubUc (U ∪ W)ᶜ _ hD3
     intro v hv; simp only [mem_compl, mem_union, not_or] at hv ⊢; exact hv.1
    have hMU1 : (M ∩ G.q2 U).card = 1 := by
     have hsub : G.q2 U ⊆ G.kf U := by
      intro e he; rw [q3] at he; rw [k4]; tauto
     rw [hM_side1 _ hsub, hM1E_cut, card_singleton]
    have hsubmod_M := G.q0p M U W
    omega
  ·
   push Not at hnontriv; obtain ⟨M, hM_pm, he0_M⟩ := q0f hcubic hbridge e₀; refine ⟨M, hM_pm, he0_M, ?_⟩; intro U hU_cut
   have hU_odd : Odd U.card := (zh hcubic U).mp (by rw [hU_cut]; exact ⟨1, rfl⟩)
   have hevenV := jf hcubic
   have hUc_odd : Odd Uᶜ.card := by
    have := Finset.card_add_card_compl U
    rw [Nat.even_iff] at hevenV; simp only [Nat.odd_iff] at hU_odd ⊢; omega
   have hU_ge1 : 1 ≤ U.card := by obtain ⟨t, ht⟩ := hU_odd; omega
   have hUc_ge1 : 1 ≤ Uᶜ.card := by obtain ⟨t, ht⟩ := hUc_odd; omega
   by_cases hU1 : U.card = 1
   .
    obtain ⟨v, rfl⟩ := card_eq_one.mp hU1
    rw [G.zd v]; exact hM_pm v
   .
    have hU2 : 2 ≤ U.card := by omega
    have hUc_lt2 := hnontriv U hU_cut hU2
    have hUc1 : Uᶜ.card = 1 := by omega
    obtain ⟨v, hv⟩ := card_eq_one.mp hUc1; rw [<- G.qc U, hv, G.zd v]; exact hM_pm v
theorem q0a {G : MG V E}
  (hcubic : G.qv) (hbridge : G.IsBridgeless) (e₀ : E) :
  ∃ M : Finset E, G.IsPerfectMatching M /\ e₀ ∈ M /\
   ∀ U : Finset V, (G.q2 U).card = 3 -> (M ∩ G.q2 U).card = 1 :=
 jt (Fintype.card V) G rfl hcubic hbridge e₀
def zc (G : MG V E) (g : V -> V) : Finset E :=
 Finset.univ.filter fun e => g (G.ends e).1 ≠ g (G.ends e).2
def q6 (G : MG V E) (F : Finset E) : SimpleGraph V where
 Adj u v := ∃ e ∈ F, ((G.ends e).1 = u /\ (G.ends e).2 = v) \/ ((G.ends e).1 = v /\ (G.ends e).2 = u)
 symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
 loopless := ⟨fun _ ⟨e, _, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact G.loopless e (h1.trans h2.symm)⟩
def IsSpanningTree (G : MG V E) (F : Finset E) : Prop :=
 (G.q6 F).IsTree /\ F.card = Fintype.card V - 1
lemma IsSpanningTree.injOn_ends {G : MG V E} {F : Finset E} [Nonempty V] (hF : G.IsSpanningTree F) :
  Set.InjOn (fun e : E => s((G.ends e).1, (G.ends e).2)) (F : Set E) := by
 classical
 set T := G.q6 F
 have himg : F.image (fun e : E => s((G.ends e).1, (G.ends e).2)) = T.edgeSet.toFinset := by
  ext s; simp only [mem_image, Set.mem_toFinset]
  induction s using Sym2.ind with
  | _ u v =>
   constructor
   . rintro ⟨e, heF, heq⟩; exact ⟨e, heF, Sym2.eq_iff.mp heq⟩
   .
    rintro ⟨e, heF, h12⟩; refine ⟨e, heF, ?_⟩; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . rw [h1, h2]
    . rw [h1, h2, Sym2.eq_swap]
 have hcard_img : (F.image (fun e : E => s((G.ends e).1, (G.ends e).2))).card = F.card := by
  rw [himg, <- Set.ncard_eq_toFinset_card']
  have htree := (isTree_iff_connected_and_card.mp hF.1).2
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at htree
  change T.edgeSet.ncard + 1 = Fintype.card V at htree
  have hFc := hF.2; have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos; omega
 exact Finset.injOn_of_card_image_eq hcard_img
abbrev Bag (E : Type) (k : ℕ) := Fin (2 * k + 1) ⊕ E
abbrev BagV (V E : Type) (k : ℕ) := V × Bag E k
def q1c (G : MG V E) (k : ℕ) : SimpleGraph (BagV V E k) where
 Adj p q :=
  (p.1 = q.1 /\ p.2 ≠ q.2) \/
  ∃ e : E, p.2 = Sum.inr e /\ q.2 = Sum.inr e /\
   ((p.1 = (G.ends e).1 /\ q.1 = (G.ends e).2) \/ (p.1 = (G.ends e).2 /\ q.1 = (G.ends e).1))
 symm := ⟨fun _ _ h => by
  rcases h with ⟨h1, h2⟩ | ⟨e, hp2, hq2, h12⟩
  . exact Or.inl ⟨h1.symm, h2.symm⟩
  . exact Or.inr ⟨e, hq2, hp2, h12.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
 loopless := ⟨fun _ h => by
  rcases h with ⟨_, h2⟩ | ⟨e, _, _, h12⟩
  . exact h2 rfl
  .
   rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . exact G.loopless e (h1.symm.trans h2)
   . exact G.loopless e (h2.symm.trans h1)⟩
theorem q0u {B α : Type*} [Fintype B] [DecidableEq B] [DecidableEq α]
  (k : ℕ) (hB : 2 * k + 1 ≤ Fintype.card B) (h : B -> α) :
  k * (#(Finset.univ.image h) - 1) ≤
   ((⊤ : SimpleGraph B) ⊓ (⊤ : SimpleGraph α).comap h).edgeSet.ncard := by
 classical
 set t := #(Finset.univ.image h)
 by_cases ht : t ≤ 1
 . simp [Nat.sub_eq_zero_of_le ht]
 push Not at ht
 set K : SimpleGraph B := (⊤ : SimpleGraph B) ⊓ (⊤ : SimpleGraph α).comap h
 have h2 := K.dart_card_eq_twice_card_edges
 simp only [edgeFinset_card, Fintype.card_eq_nat_card, Nat.card_coe_set_eq] at h2
 have hdart_sum :
   Fintype.card K.Dart =
    ∑ r ∈ Finset.univ.image h,
     #(Finset.univ.filter fun b : B => h b = r) *
      (Fintype.card B - #(Finset.univ.filter fun b : B => h b = r)) := by
  rw [<- Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun d : K.Dart => h d.fst)
   (t := Finset.univ.image h) (fun d _ => mem_image_of_mem _ (mem_univ _))]
  apply Finset.sum_congr rfl
  intro r _
  let A := Finset.univ.filter fun b : B => h b = r
  let Ac := Finset.univ.filter fun b : B => h b ≠ r
  have hAc : Ac.card = Fintype.card B - A.card := by
   have hdisj : Disjoint A Ac := by
    rw [Finset.disjoint_left]; intro b hb1 hb2; exact (mem_filter.mp hb2).2 (mem_filter.mp hb1).2
   have hunion : A ∪ Ac = Finset.univ := by
    ext b; simp [A, Ac, em]
   have hc := congrArg Finset.card hunion
   rw [card_union_of_disjoint hdisj, Finset.card_univ] at hc; omega
  rw [<- hAc, <- Finset.card_product]; refine card_bij (fun d _ => (d.fst, d.snd)) ?_ ?_ ?_
  .
   intro d hd
   have hfst : h d.fst = r := (mem_filter.mp hd).2
   have hadj : d.fst ≠ d.snd /\ h d.fst ≠ h d.snd := d.adj
   exact Finset.mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, hfst⟩,
     mem_filter.mpr ⟨mem_univ _, fun h2 => hadj.2 (hfst.trans h2.symm)⟩⟩
  .
   intro d₁ _ d₂ _ heq
   cases d₁; cases d₂; simp at heq; subst heq; rfl
  .
   intro p hp
   obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
   have h1 : h p.1 = r := (mem_filter.mp hp1).2
   have h2 : h p.2 ≠ r := (mem_filter.mp hp2).2
   have hne_h : h p.1 ≠ h p.2 := fun eq => h2 (eq.symm.trans h1)
   have hne_p : p.1 ≠ p.2 := fun eq => hne_h (congrArg h eq)
   refine ⟨⟨p, ⟨hne_p, hne_h⟩⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩
 have hfib_lb : ∀ r ∈ Finset.univ.image h,
   2 * k ≤ #(Finset.univ.filter fun b : B => h b = r) *
    (Fintype.card B - #(Finset.univ.filter fun b : B => h b = r)) := by
  intro r hr; obtain ⟨a, _, ha⟩ := mem_image.mp hr; obtain ⟨r', hr', hr'r⟩ := exists_mem_ne ht r; obtain ⟨b, _, hb⟩ := mem_image.mp hr'
  set sr := #(Finset.univ.filter fun x : B => h x = r)
  have hsr_pos : 1 ≤ sr := Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hsr_lt : sr < Fintype.card B := by
   have hsub : (Finset.univ.filter fun x : B => h x = r) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]; refine ⟨subset_univ _, fun heq => ?_⟩
    have hb_in : b ∈ Finset.univ.filter (fun x : B => h x = r) := by
     rw [heq]; exact mem_univ b
    exact hr'r (hb.symm.trans (mem_filter.mp hb_in).2)
   simpa [Finset.card_univ] using card_lt_card hsub
  have hprod : Fintype.card B - 1 ≤ sr * (Fintype.card B - sr) := by
   have h1 : 1 ≤ Fintype.card B - sr := by omega
   have h2 : (sr - 1) * (Fintype.card B - sr - 1) ≥ 0 := Nat.zero_le _
   have h3 : sr * (Fintype.card B - sr) =
     (sr - 1) * (Fintype.card B - sr - 1) + (Fintype.card B - 1) := by
    have hs1 : sr = (sr - 1) + 1 := by omega
    have hn1 : Fintype.card B - sr = (Fintype.card B - sr - 1) + 1 := by omega
    have htot : (sr - 1) + (Fintype.card B - sr - 1) + 1 = Fintype.card B - 1 := by omega
    calc sr * (Fintype.card B - sr)
      = ((sr - 1) + 1) * ((Fintype.card B - sr - 1) + 1) := by rw [<- hs1, <- hn1]
     _ = (sr - 1) * (Fintype.card B - sr - 1) + ((sr - 1) + (Fintype.card B - sr - 1) + 1) := by ring
     _ = (sr - 1) * (Fintype.card B - sr - 1) + (Fintype.card B - 1) := by rw [htot]
   omega
  omega
 have hsum_lb : t * (2 * k) ≤ Fintype.card K.Dart := by
  rw [hdart_sum]
  calc t * (2 * k) = ∑ _r ∈ Finset.univ.image h, (2 * k) := by simp [t]
   _ ≤ ∑ r ∈ Finset.univ.image h,
      #(Finset.univ.filter fun b : B => h b = r) *
       (Fintype.card B - #(Finset.univ.filter fun b : B => h b = r)) :=
     sum_le_sum hfib_lb
 have h2k : 2 * (k * (t - 1)) ≤ t * (2 * k) := by
  have : 2 * (k * (t - 1)) = (t - 1) * (2 * k) := by ring
  rw [this]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
 rw [Fintype.card_eq_nat_card] at hsum_lb; rw [h2] at hsum_lb; omega
theorem q0h [Nonempty V] (G : MG V E) (k : ℕ)
  (hNW : ∀ g : V -> V, k * (#(Finset.univ.image g) - 1) ≤ (G.zc g).card)
  (f : BagV V E k -> BagV V E k) :
  k * (#(Finset.univ.image f) - 1) ≤
   (G.q1c k ⊓ (⊤ : SimpleGraph (BagV V E k)).comap f).edgeSet.ncard := by
 classical
 set P := Finset.univ.image f
 set p := P.card
 let Bip : SimpleGraph (V ⊕ ↥P) := {
  Adj := fun x y =>
   match x, y with
   | Sum.inl v, Sum.inr r => ∃ b : Bag E k, f (v, b) = r.1
   | Sum.inr r, Sum.inl v => ∃ b : Bag E k, f (v, b) = r.1
   | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩
 }
 let Pv : V -> Finset (BagV V E k) := fun v => Finset.univ.image (fun b : Bag E k => f (v, b))
 have hBip_edges : Bip.edgeSet.ncard = ∑ v : V, (Pv v).card := by
  rw [Set.ncard_eq_toFinset_card']
  have hsigma : (∑ v : V, (Pv v).card) = (Finset.univ.sigma Pv).card := by
   rw [Finset.card_sigma]
  rw [hsigma]
  symm
  refine card_bij
   (fun (vr : Σ _ : V, BagV V E k) hvr =>
    s(Sum.inl vr.1, Sum.inr ⟨vr.2, by
     have hmem := (Finset.mem_sigma.mp hvr).2
     obtain ⟨b, _, hb⟩ := mem_image.mp hmem; exact mem_image.mpr ⟨(vr.1, b), mem_univ _, hb⟩⟩))
   ?_ ?_ ?_
  .
   intro vr hvr
   rw [Set.mem_toFinset]
   have hmem := (Finset.mem_sigma.mp hvr).2
   obtain ⟨b, _, hb⟩ := mem_image.mp hmem; exact ⟨b, hb⟩
  .
   intro vr₁ _ vr₂ _ heq
   rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
   .
    have hv : vr₁.1 = vr₂.1 := Sum.inl.inj h1
    have hr : vr₁.2 = vr₂.2 := congrArg Subtype.val (Sum.inr.inj h2)
    cases vr₁; cases vr₂; dsimp at hv hr; subst hv; subst hr; rfl
   . simp at h1
  .
   intro s hs
   rw [Set.mem_toFinset] at hs
   induction s using Sym2.ind with
   | _ x y =>
    cases x with
    | inl v =>
     cases y with
     | inl _ => exact False.elim hs
     | inr r =>
      obtain ⟨b, hb⟩ := hs; refine ⟨⟨v, r.1⟩, Finset.mem_sigma.mpr ⟨mem_univ _,
       mem_image.mpr ⟨b, mem_univ _, hb⟩⟩, ?_⟩
      rfl
    | inr r =>
     cases y with
     | inl v =>
      obtain ⟨b, hb⟩ := hs; refine ⟨⟨v, r.1⟩, Finset.mem_sigma.mpr ⟨mem_univ _,
       mem_image.mpr ⟨b, mem_univ _, hb⟩⟩, ?_⟩
      exact Sym2.eq_swap
     | inr _ => exact False.elim hs
 let g₀ : V ⊕ ↥P -> V ⊕ ↥P := fun z => Quot.out (Bip.connectedComponentMk z)
 have hg₀_reach : ∀ z, Bip.Reachable z (g₀ z) := fun z =>
  (ConnectedComponent.exact (Quot.out_eq (Bip.connectedComponentMk z))).symm
 have : Nonempty (V ⊕ ↥P) := ⟨Sum.inl (Classical.arbitrary V)⟩
 have hBip_lb := NWT.nwt_cl Bip g₀ hg₀_reach
 rw [hBip_edges, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_coe] at hBip_lb
 set c := #(Finset.univ.image g₀)
 have hcomp_hits_V : ∀ z : V ⊕ ↥P, ∃ v : V, Bip.Reachable z (Sum.inl v) := by
  intro z
  cases z with
  | inl v => exact ⟨v, Reachable.refl _⟩
  | inr r =>
   obtain ⟨⟨v, b⟩, _, hvb⟩ := mem_image.mp r.2; exact ⟨v, Adj.reachable (show Bip.Adj (Sum.inr r) (Sum.inl v) from ⟨b, hvb⟩)⟩
 let g : V -> V := fun v => Classical.choose (hcomp_hits_V (g₀ (Sum.inl v)))
 have hg_reach : ∀ v : V, Bip.Reachable (Sum.inl v) (Sum.inl (g v)) := fun v =>
  (hg₀_reach (Sum.inl v)).trans (Classical.choose_spec (hcomp_hits_V (g₀ (Sum.inl v))))
 have hg_iff : ∀ u v : V, g u = g v ↔ g₀ (Sum.inl u) = g₀ (Sum.inl v) := by
  intro u v; constructor
  .
   intro h
   have hr : Bip.Reachable (Sum.inl u) (Sum.inl v) :=
    (hg_reach u).trans (h ▸ (hg_reach v).symm)
   simp only [g₀, ConnectedComponent.sound hr]
  .
   intro h
   dsimp only [g]; rw [h]
 have hg_card : #(Finset.univ.image g) = c := by
  refine card_bij
   (fun w hw => g₀ (Sum.inl (Classical.choose (mem_image.mp hw))))
   ?_ ?_ ?_
  .
   intro w hw
   exact mem_image_of_mem _ (mem_univ _)
  .
   intro w₁ hw₁ w₂ hw₂ heq
   have h1 := (Classical.choose_spec (mem_image.mp hw₁)).2
   have h2 := (Classical.choose_spec (mem_image.mp hw₂)).2
   rw [<- h1, <- h2]; exact (hg_iff _ _).mpr heq
  .
   intro z hz
   obtain ⟨x, _, rfl⟩ := mem_image.mp hz; obtain ⟨v, hv⟩ := hcomp_hits_V x
   have hgv : g v ∈ Finset.univ.image g := mem_image_of_mem _ (mem_univ _)
   refine ⟨g v, hgv, ?_⟩
   have hspec := (Classical.choose_spec (mem_image.mp hgv)).2
   have heq1 := (hg_iff _ _).mp hspec
   rw [heq1]; simp only [g₀, ConnectedComponent.sound hv.symm]
 have hPv_pos : ∀ v : V, 1 ≤ (Pv v).card := fun v =>
  Finset.card_pos.mpr ⟨f (v, Sum.inl 0), mem_image_of_mem _ (mem_univ _)⟩
 have hsum_t : (∑ v : V, ((Pv v).card - 1)) + Fintype.card V = ∑ v : V, (Pv v).card := by
  have h1 : ∑ v : V, (((Pv v).card - 1) + 1) = ∑ v : V, (Pv v).card :=
   sum_congr rfl fun v _ => by have := hPv_pos v; omega
  rw [sum_add_distrib] at h1
  simpa using h1
 have hsum_ge_pc : p ≤ (∑ v : V, ((Pv v).card - 1)) + c := by omega
 have hc_pos : 1 ≤ c := Finset.card_pos.mpr ⟨g₀ (Sum.inl (Classical.arbitrary V)),
  mem_image_of_mem _ (mem_univ _)⟩
 set C := (G.q1c k ⊓ (⊤ : SimpleGraph (BagV V E k)).comap f).edgeSet
 let IntSet : V -> Set (Sym2 (BagV V E k)) := fun v =>
  Sym2.map (fun b : Bag E k => (v, b)) ''
   ((⊤ : SimpleGraph (Bag E k)) ⊓ (⊤ : SimpleGraph (BagV V E k)).comap (fun b => f (v, b))).edgeSet
 let ExtSet : Set (Sym2 (BagV V E k)) :=
  (fun e : E => s(((G.ends e).1, Sum.inr e), ((G.ends e).2, Sum.inr e))) ''
   (G.zc g : Set E)
 have hInt_sub : ∀ v : V, IntSet v ⊆ C := by
  intro v s hs; obtain ⟨e, he, rfl⟩ := hs
  induction e using Sym2.ind with
  | _ b₁ b₂ =>
   have he' : b₁ ≠ b₂ /\ f (v, b₁) ≠ f (v, b₂) := he
   exact ⟨Or.inl ⟨rfl, he'.1⟩, he'.2⟩
 have hExt_sub : ExtSet ⊆ C := by
  intro s hs; obtain ⟨e, he, rfl⟩ := hs
  have hcross : g (G.ends e).1 ≠ g (G.ends e).2 := (mem_filter.mp he).2
  have hfne : f ((G.ends e).1, Sum.inr e) ≠ f ((G.ends e).2, Sum.inr e) := by
   intro hfeq
   apply hcross
   rw [hg_iff]
   set r : ↥P := ⟨f ((G.ends e).1, Sum.inr e), mem_image_of_mem _ (mem_univ _)⟩
   have h1 : Bip.Adj (Sum.inl (G.ends e).1) (Sum.inr r) := ⟨Sum.inr e, rfl⟩
   have h2 : Bip.Adj (Sum.inr r) (Sum.inl (G.ends e).2) := ⟨Sum.inr e, hfeq.symm⟩
   simp only [g₀, ConnectedComponent.sound (h1.reachable.trans h2.reachable)]
  exact ⟨Or.inr ⟨e, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, hfne⟩
 have hInt_disj : Pairwise (Disjoint on IntSet) := by
  intro v₁ v₂ hne; rw [Function.onFun, Set.disjoint_left]; intro s hs1 hs2; obtain ⟨e₁, _, rfl⟩ := hs1; obtain ⟨e₂, _, heq⟩ := hs2
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
   induction e₂ using Sym2.ind with
   | _ a₂ b₂ =>
    simp only [Sym2.map_mk] at heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    . exact hne (congrArg Prod.fst h1).symm
    . exact hne (congrArg Prod.fst h1).symm
 have hExt_disj : ∀ v : V, Disjoint (IntSet v) ExtSet := by
  intro v; rw [Set.disjoint_left]; intro s hsI hsE; obtain ⟨e₁, _, rfl⟩ := hsI; obtain ⟨e₂, _, heq⟩ := hsE
  induction e₁ using Sym2.ind with
  | _ a₁ b₁ =>
   simp only [Sym2.map_mk] at heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . exact G.loopless e₂ ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
   . exact G.loopless e₂ ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
 have hBag_card : 2 * k + 1 ≤ Fintype.card (Bag E k) := by
  simp [Bag]
 have hInt_card : ∀ v : V, k * ((Pv v).card - 1) ≤ (IntSet v).ncard := by
  intro v
  have hinj : Function.Injective (Sym2.map (fun b : Bag E k => (v, b))) :=
   Sym2.map.injective (fun _ _ h => congrArg Prod.snd h)
  rw [Set.ncard_image_of_injective _ hinj]; exact q0u k hBag_card (fun b => f (v, b))
 have hExt_card : k * (c - 1) ≤ ExtSet.ncard := by
  have hinj : Function.Injective
    (fun e : E => s(((G.ends e).1, (Sum.inr e : Bag E k)), ((G.ends e).2, Sum.inr e))) := by
   intro e₁ e₂ heq; rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
   . exact Sum.inr.inj (congrArg Prod.snd h1)
   . exact Sum.inr.inj (congrArg Prod.snd h1)
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]; rw [<- hg_card]; exact hNW g
 have hInt_union_disj : Disjoint (⋃ v : V, IntSet v) ExtSet := by
  rw [Set.disjoint_iUnion_left]; exact hExt_disj
 have hsub_C : (⋃ v : V, IntSet v) ∪ ExtSet ⊆ C :=
  Set.union_subset (Set.iUnion_subset hInt_sub) hExt_sub
 have hC_ge : (∑ v : V, (IntSet v).ncard) + ExtSet.ncard ≤ C.ncard := by
  have h1 := Set.ncard_le_ncard hsub_C (Set.toFinite _)
  rw [Set.ncard_union_eq hInt_union_disj (Set.toFinite _) (Set.toFinite _)] at h1
  have h2 := Set.ncard_iUnion_of_finite (s := IntSet) (fun _ => Set.toFinite _) hInt_disj
  rw [finsum_eq_sum_of_fintype] at h2; rw [h2] at h1; exact h1
 calc k * (p - 1) ≤ k * ((∑ v : V, ((Pv v).card - 1)) + (c - 1)) := Nat.mul_le_mul_left _ (by omega)
  _ = (∑ v : V, k * ((Pv v).card - 1)) + k * (c - 1) := by rw [Nat.mul_add, Finset.mul_sum]
  _ ≤ (∑ v : V, (IntSet v).ncard) + ExtSet.ncard := Nat.add_le_add (sum_le_sum fun v _ => hInt_card v) hExt_card
  _ ≤ C.ncard := hC_ge
theorem q0j [Nonempty V] (G : MG V E) (k : ℕ)
  (hNW : ∀ g : V -> V, k * (#(Finset.univ.image g) - 1) ≤ (G.zc g).card) :
  ∃ F : Fin k -> Finset E,
   (∀ i, G.IsSpanningTree (F i)) /\ Pairwise fun i j => Disjoint (F i) (F j) := by
 classical
 have : Nonempty (BagV V E k) := ⟨(Classical.arbitrary V, Sum.inl 0)⟩
 obtain ⟨T, hT, hTdisj⟩ :=
  NWT.nwt_tp (G.q1c k) k (q0h G k hNW)
 let S : Fin k -> Finset E := fun i =>
  Finset.univ.filter fun e => (T i).Adj ((G.ends e).1, Sum.inr e) ((G.ends e).2, Sum.inr e)
 have hS_disj : Pairwise fun i j => Disjoint (S i) (S j) := by
  intro i j hij; rw [Finset.disjoint_left]; intro e he1 he2
  have h1 : (T i).Adj ((G.ends e).1, Sum.inr e) ((G.ends e).2, Sum.inr e) :=
   (mem_filter.mp he1).2
  have h2 : (T j).Adj ((G.ends e).1, Sum.inr e) ((G.ends e).2, Sum.inr e) :=
   (mem_filter.mp he2).2
  exact NWT.nwt_da.mp (hTdisj hij) _ _ h1 h2
 have hS_conn : ∀ i, (G.q6 (S i)).Connected := by
  intro i; refine Connected.mk fun u v => ?_
  have hreach := (hT i).2.connected.preconnected (u, Sum.inl 0) (v, Sum.inl 0)
  exact NWT.nwt_rm Prod.fst (fun p q hpq => by
   have hbag := (hT i).1 hpq
   rcases hbag with ⟨hpq1, _⟩ | ⟨e, hp2, hq2, h12⟩
   . rw [hpq1]
   .
    have heS : e ∈ S i := by
     refine mem_filter.mpr ⟨mem_univ _, ?_⟩; rcases h12 with ⟨hp1, hq1⟩ | ⟨hp1, hq1⟩
     .
      have hp : p = ((G.ends e).1, Sum.inr e) := Prod.ext hp1 hp2
      have hq : q = ((G.ends e).2, Sum.inr e) := Prod.ext hq1 hq2
      rwa [<- hp, <- hq]
     .
      have hp : p = ((G.ends e).2, Sum.inr e) := Prod.ext hp1 hp2
      have hq : q = ((G.ends e).1, Sum.inr e) := Prod.ext hq1 hq2
      exact (hp ▸ hq ▸ hpq).symm
    exact Adj.reachable ⟨e, heS, by rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩; exact Or.inl ⟨h1.symm, h2.symm⟩; exact Or.inr ⟨h2.symm, h1.symm⟩⟩)
   hreach
 have hex_tree : ∀ i, ∃ Fi : Finset E, Fi ⊆ S i /\ G.IsSpanningTree Fi := by
  intro i; obtain ⟨T', hT'le, hT'max⟩ :=
   exists_maximal_isAcyclic_of_le_isAcyclic (bot_le : (⊥ : SimpleGraph V) ≤ G.q6 (S i)) isAcyclic_bot
  have hT'tree : T'.IsTree := by
   refine ⟨?_, hT'max.1.2⟩; refine Connected.mk fun u v => ?_; refine NWT.nwt_rm id (fun a b hab => ?_) ((hS_conn i).preconnected u v)
   by_contra hnr
   have hac : (T' ⊔ edge a b).IsAcyclic := hT'max.1.2.sup_edge_of_not_reachable hnr
   have hle : T' ⊔ edge a b ≤ G.q6 (S i) :=
    sup_le hT'max.1.1 ((edge_le_iff _).mpr (Or.inr hab))
   have heq := hT'max.2 ⟨hle, hac⟩ le_sup_left
   exact hnr (Adj.reachable (heq (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, hab.ne⟩))))
  have hlift : ∀ s : Sym2 V, s ∈ T'.edgeSet -> ∃ e ∈ S i, s((G.ends e).1, (G.ends e).2) = s := by
   intro s hs
   induction s using Sym2.ind with
   | _ a b =>
    obtain ⟨e, heS, h12⟩ := hT'max.1.1 hs; refine ⟨e, heS, ?_⟩; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . rw [h1, h2]
    . rw [h1, h2, Sym2.eq_swap]
  let pick : { s : Sym2 V // s ∈ T'.edgeSet.toFinset } -> E := fun s =>
   Classical.choose (hlift s.1 (Set.mem_toFinset.mp s.2))
  have hpick_mem : ∀ s, pick s ∈ S i := fun s =>
   (Classical.choose_spec (hlift s.1 (Set.mem_toFinset.mp s.2))).1
  have hpick_ends : ∀ s, s((G.ends (pick s)).1, (G.ends (pick s)).2) = s.1 := fun s =>
   (Classical.choose_spec (hlift s.1 (Set.mem_toFinset.mp s.2))).2
  let Fi : Finset E := T'.edgeSet.toFinset.attach.image pick
  have hFi_sub : Fi ⊆ S i := by
   intro e he; obtain ⟨s, _, rfl⟩ := mem_image.mp he; exact hpick_mem s
  have hFi_simple : G.q6 Fi = T' := by
   ext a b; constructor
   .
    rintro ⟨e, heFi, h12⟩
    obtain ⟨s, _, rfl⟩ := mem_image.mp heFi
    have hspec := hpick_ends s
    have hsab : s.1 = s(a, b) := by
     rw [<- hspec]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . rw [h1, h2]
     . rw [h1, h2, Sym2.eq_swap]
    have hs_mem : s(a, b) ∈ T'.edgeSet := hsab ▸ Set.mem_toFinset.mp s.2
    exact hs_mem
   .
    intro hab
    let s : { s : Sym2 V // s ∈ T'.edgeSet.toFinset } :=
     ⟨s(a, b), Set.mem_toFinset.mpr hab⟩
    refine ⟨pick s, mem_image.mpr ⟨s, mem_attach _ _, rfl⟩, ?_⟩; exact Sym2.eq_iff.mp (hpick_ends s)
  have hFi_card : Fi.card = Fintype.card V - 1 := by
   have hpick_inj : Function.Injective pick := by
    intro s₁ s₂ heq
    apply Subtype.ext
    rw [<- hpick_ends s₁, <- hpick_ends s₂, heq]
   have hc1 : Fi.card = T'.edgeSet.ncard := by
    rw [card_image_of_injective _ hpick_inj, Finset.card_attach,
     <- Set.ncard_eq_toFinset_card']
   have hc2 := (isTree_iff_connected_and_card.mp hT'tree).2
   rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hc2; omega
  exact ⟨Fi, hFi_sub, hFi_simple.symm ▸ hT'tree, hFi_card⟩
 choose F hFsub hFtree using hex_tree
 refine ⟨F, hFtree, fun i j hij => (hS_disj hij).mono (hFsub i) (hFsub j)⟩
theorem q11 (T : SimpleGraph V) (hT : T.IsTree)
  (O : Finset V) (hO : Even O.card) :
  ∃ P : SimpleGraph V, P ≤ T /\ P.IsAcyclic /\
   ∀ v : V, Odd (P.neighborSet v).ncard ↔ v ∈ O := by
 classical
 let compOf : V -> V -> Finset V := fun u v =>
  Finset.univ.filter fun x => (T.deleteEdges {s(u, v)}).Reachable u x
 have hsplit : ∀ u v : V, T.Adj u v ->
   Disjoint (compOf u v) (compOf v u) /\ compOf u v ∪ compOf v u = Finset.univ := by
  intro u v huv
  have hnot : ¬ (T.deleteEdges {s(u, v)}).Reachable u v := by
   have hp : (Walk.cons huv Walk.nil).IsPath := by simp [Walk.cons_isPath_iff, huv.ne]
   exact NWT.nwt_nr hT.isAcyclic
    (Walk.cons huv Walk.nil) hp (by simp)
  constructor
  .
   rw [Finset.disjoint_left]
   intro x hxu hxv
   have h1 : (T.deleteEdges {s(u, v)}).Reachable u x := (mem_filter.mp hxu).2
   have h2 : (T.deleteEdges {s(v, u)}).Reachable v x := (mem_filter.mp hxv).2
   have h2' : (T.deleteEdges {s(u, v)}).Reachable v x := by simpa [Sym2.eq_swap] using h2
   exact hnot (h1.trans h2'.symm)
  .
   ext x
   simp only [mem_union, mem_univ, iff_true, compOf, mem_filter, true_and]; obtain ⟨w⟩ := hT.connected.preconnected u x
   set p := w.bypass
   have hp_isPath : p.IsPath := w.bypass_isPath
   by_cases he : s(u, v) ∈ p.edges
   .
    right
    cases hp : p with
    | nil => rw [hp] at he; simp at he
    | cons hadj tail =>
     rename_i a
     rw [hp] at hp_isPath he
     have ha_eq : a = v := by
      by_cases hmem : s(u, v) = s(u, a)
      .
       rcases Sym2.eq_iff.mp hmem with ⟨_, rfl⟩ | ⟨hua, _⟩
       . rfl
       . exact False.elim (hadj.ne hua)
      .
       exfalso
       have htail : s(u, v) ∈ tail.edges := by
        simp only [Walk.edges_cons, List.mem_cons] at he; exact he.resolve_left (fun h => hmem h)
       have hu_supp : u ∈ tail.support := Walk.fst_mem_support_of_mem_edges tail htail
       exact ((Walk.cons_isPath_iff _ _).mp hp_isPath).2 hu_supp
     subst a; refine ⟨tail.transfer (T.deleteEdges {s(v, u)}) fun e he' => ?_⟩; rw [edgeSet_deleteEdges]; refine ⟨tail.edges_subset_edgeSet he', fun hsing => ?_⟩; rw [Set.mem_singleton_iff] at hsing
     have h1 : s(v, u) ∈ tail.edges := hsing ▸ he'
     have hu_supp : u ∈ tail.support := Walk.snd_mem_support_of_mem_edges tail h1
     exact ((Walk.cons_isPath_iff _ _).mp hp_isPath).2 hu_supp
   .
    left
    refine ⟨p.transfer (T.deleteEdges {s(u, v)}) fun e he' => ?_⟩; rw [edgeSet_deleteEdges]; exact ⟨p.edges_subset_edgeSet he', fun h => he (Set.mem_singleton_iff.mp h ▸ he')⟩
 have hsym_odd : ∀ u v : V, T.Adj u v ->
   (Odd (O ∩ compOf u v).card ↔ Odd (O ∩ compOf v u).card) := by
  intro u v huv; obtain ⟨hd, hu⟩ := hsplit u v huv
  have hdisj : Disjoint (O ∩ compOf u v) (O ∩ compOf v u) :=
   hd.mono inter_subset_right inter_subset_right
  have hunion : (O ∩ compOf u v) ∪ (O ∩ compOf v u) = O := by
   rw [<- Finset.inter_union_distrib_left, hu, Finset.inter_univ]
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj] at hcard; rw [Nat.even_iff] at hO; simp only [Nat.odd_iff]; omega
 let P : SimpleGraph V := {
  Adj := fun u v => T.Adj u v /\ Odd (O ∩ compOf u v).card
  symm := ⟨fun u v ⟨huv, hodd⟩ => ⟨huv.symm, (hsym_odd u v huv).mp hodd⟩⟩
  loopless := ⟨fun u ⟨huu, _⟩ => T.ne_of_adj huu rfl⟩
 }
 have hPle : P ≤ T := fun _ _ h => h.1
 refine ⟨P, hPle, hT.isAcyclic.anti hPle, ?_⟩; intro v
 let Nv : Finset V := Finset.univ.filter fun w => T.Adj v w
 have hNv_disj : Set.PairwiseDisjoint (Nv : Set V) (fun w => compOf w v) := by
  intro w₁ hw₁ w₂ hw₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
  have h1 : (T.deleteEdges {s(w₁, v)}).Reachable w₁ x := (mem_filter.mp hx1).2
  have h2 : (T.deleteEdges {s(w₂, v)}).Reachable w₂ x := (mem_filter.mp hx2).2
  have hno_v : ∀ w ∈ Nv, ¬ (T.deleteEdges {s(w, v)}).Reachable w v := by
   intro w hw
   have hvw : T.Adj v w := (mem_filter.mp hw).2
   have hp : (Walk.cons hvw.symm Walk.nil).IsPath := by simp [Walk.cons_isPath_iff, hvw.ne.symm]
   exact NWT.nwt_nr hT.isAcyclic
    (Walk.cons hvw.symm Walk.nil) hp (by simp)
  have hvw1 : T.Adj v w₁ := (mem_filter.mp hw₁).2
  have hvw2 : T.Adj v w₂ := (mem_filter.mp hw₂).2
  obtain ⟨q₁⟩ := h1; obtain ⟨q₂⟩ := h2
  have hq1_nov : v ∉ q₁.support := fun hv => hno_v w₁ hw₁ ⟨q₁.takeUntil v hv⟩
  have hq2_nov : v ∉ q₂.support := fun hv => hno_v w₂ hw₂ ⟨q₂.takeUntil v hv⟩
  let q : T.Walk w₁ w₂ := (q₁.mapLe (deleteEdges_le _)).append (q₂.reverse.mapLe (deleteEdges_le _))
  have hq_nov : v ∉ q.support := by
   intro hv; rw [Walk.support_append] at hv; rcases List.mem_append.mp hv with h | h
   . exact hq1_nov (by simpa using h)
   . exact hq2_nov (by simpa using List.mem_of_mem_tail h)
  have hpath2 : (Walk.cons hvw1.symm (Walk.cons hvw2 Walk.nil)).IsPath := by
   simp [Walk.cons_isPath_iff, hvw1.ne.symm, hvw2.ne, hne]
  have heq := (hT.isAcyclic.subsingleton_path w₁ w₂).elim
   ⟨q.bypass, q.bypass_isPath⟩ ⟨_, hpath2⟩
  simp only [Subtype.mk.injEq] at heq
  have hv_in : v ∈ q.bypass.support := by rw [heq]; simp
  exact hq_nov (Walk.support_bypass_subset_support q hv_in)
 have hNv_union : insert v (Nv.biUnion fun w => compOf w v) = Finset.univ := by
  ext x; simp only [mem_insert, mem_biUnion, mem_univ, iff_true]
  by_cases hxv : x = v
  . exact Or.inl hxv
  .
   right
   obtain ⟨p⟩ := hT.connected.preconnected v x
   set q := p.bypass
   have hq_path : q.IsPath := p.bypass_isPath
   cases hq : q with
   | nil => exact False.elim (hxv rfl)
   | cons hadj tail =>
    rename_i w
    rw [hq] at hq_path; refine ⟨w, mem_filter.mpr ⟨mem_univ _, hadj⟩, ?_⟩; refine mem_filter.mpr ⟨mem_univ _, ?_⟩; refine ⟨tail.transfer (T.deleteEdges {s(w, v)}) fun e he => ?_⟩; rw [edgeSet_deleteEdges]
    refine ⟨tail.edges_subset_edgeSet he, fun hsing => ?_⟩; rw [Set.mem_singleton_iff] at hsing
    have hv_supp : v ∈ tail.support := Walk.snd_mem_support_of_mem_edges tail (hsing ▸ he)
    exact ((Walk.cons_isPath_iff _ _).mp hq_path).2 hv_supp
 have hv_not_biUnion : v ∉ Nv.biUnion fun w => compOf w v := by
  intro hmem; obtain ⟨w, hw, hvw_reach⟩ := mem_biUnion.mp hmem
  have hvw : T.Adj v w := (mem_filter.mp hw).2
  have hp : (Walk.cons hvw.symm Walk.nil).IsPath := by simp [Walk.cons_isPath_iff, hvw.ne.symm]
  exact NWT.nwt_nr hT.isAcyclic
   (Walk.cons hvw.symm Walk.nil) hp (by simp) (mem_filter.mp hvw_reach).2
 have hO_sum : (O ∩ {v}).card + ∑ w ∈ Nv, (O ∩ compOf w v).card = O.card := by
  have h1 : (O ∩ {v}) ∪ (Nv.biUnion fun w => O ∩ compOf w v) = O := by
   have hbi : (Nv.biUnion fun w => O ∩ compOf w v) = O ∩ (Nv.biUnion fun w => compOf w v) := by
    ext x; simp only [mem_biUnion, mem_inter]; exact ⟨fun ⟨a, ha, hxO, hxa⟩ => ⟨hxO, a, ha, hxa⟩, fun ⟨hxO, a, ha, hxa⟩ => ⟨a, ha, hxO, hxa⟩⟩
   rw [hbi, <- Finset.inter_union_distrib_left]
   have hun : ({v} : Finset V) ∪ (Nv.biUnion fun w => compOf w v) = Finset.univ := by
    rw [<- Finset.insert_eq]; exact hNv_union
   rw [hun, Finset.inter_univ]
  have hd1 : Disjoint (O ∩ {v}) (Nv.biUnion fun w => O ∩ compOf w v) := by
   rw [Finset.disjoint_left]; intro x hx1 hx2
   have hxv : x = v := mem_singleton.mp (mem_inter.mp hx1).2
   subst hxv; obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx2; exact hv_not_biUnion (mem_biUnion.mpr ⟨w, hw, (mem_inter.mp hxw).2⟩)
  have hd2 : Set.PairwiseDisjoint (Nv : Set V) (fun w => O ∩ compOf w v) := fun w₁ hw₁ w₂ hw₂ hne =>
   (hNv_disj hw₁ hw₂ hne).mono inter_subset_right inter_subset_right
  have hc := congrArg Finset.card h1
  rw [card_union_of_disjoint hd1, card_biUnion hd2] at hc; exact hc
 have hdeg_eq : (P.neighborSet v).toFinset = Nv.filter fun w => Odd (O ∩ compOf w v).card := by
  ext w; simp only [Set.mem_toFinset, mem_neighborSet, mem_filter, mem_univ, true_and, Nv, P]; constructor
  . rintro ⟨hvw, hodd⟩; exact ⟨hvw, (hsym_odd v w hvw).mp hodd⟩
  . rintro ⟨hvw, hodd⟩; exact ⟨hvw, (hsym_odd v w hvw).mpr hodd⟩
 have hodd_sum : ∀ (S : Finset V) (g : V -> ℕ),
   Odd (∑ w ∈ S, g w) ↔ Odd (S.filter fun w => Odd (g w)).card := by
  intro S g
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
   rw [Finset.sum_insert has, Finset.filter_insert]
   by_cases ha : Odd (g a)
   .
    rw [if_pos ha, card_insert_of_notMem (by simp [has])]
    simp only [Nat.odd_iff] at ha ih ⊢; omega
   .
    rw [if_neg ha]
    simp only [Nat.odd_iff] at ha ih ⊢; omega
 rw [Set.ncard_eq_toFinset_card', hdeg_eq, <- hodd_sum]
 have hv_card : (O ∩ {v}).card = if v ∈ O then 1 else 0 := by
  by_cases hvO : v ∈ O
  .
   have : O ∩ {v} = {v} := by ext x; simp [hvO]
   rw [if_pos hvO, this, card_singleton]
  .
   have : O ∩ {v} = ∅ := by ext x; simp [hvO]
   rw [if_neg hvO, this, Finset.card_empty]
 rw [hv_card] at hO_sum; rw [Nat.even_iff] at hO
 by_cases hvO : v ∈ O <;> simp [hvO, Nat.odd_iff] at hO_sum ⊢ <;> omega
def ke (G : MG V E) : Prop :=
 ∀ U : Finset V, U.Nonempty -> U ≠ Finset.univ -> 3 ≤ (G.q2 U).card
omit [DecidableEq E] in
lemma j7 {G : MG V E} (h3ec : G.ke) :
  G.IsBridgeless := by
 intro U h1
 have hUne : U.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
  have : G.q2 ∅ = ∅ := by ext e; simp [q3]
  rw [this, Finset.card_empty] at h1; omega
 have hUfull : U ≠ Finset.univ := by
  intro hfull; subst hfull
  have : G.q2 Finset.univ = ∅ := by ext e; simp [q3]
  rw [this, Finset.card_empty] at h1; omega
 have := h3ec U hUne hUfull
 omega
def qj (G : MG V E) (M : Finset E) (F : Finset E) :
  SimpleGraph (G.q6 Mᶜ).ConnectedComponent :=
 let q := (G.q6 Mᶜ).connectedComponentMk
 { Adj := fun c₁ c₂ =>
    c₁ ≠ c₂ /\ ∃ e ∈ F, (q (G.ends e).1 = c₁ /\ q (G.ends e).2 = c₂) \/
     (q (G.ends e).1 = c₂ /\ q (G.ends e).2 = c₁)
   symm := ⟨fun _ _ ⟨hne, e, he, h⟩ => ⟨hne.symm, e, he, h.symm⟩⟩
   loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
def qx (G : MG V E) (M : Finset E)
  (c : (G.q6 Mᶜ).ConnectedComponent) : Set E :=
 { e : E | ((G.ends e).1 ∈ c.supp /\ (G.ends e).2 ∉ c.supp) \/
      ((G.ends e).1 ∉ c.supp /\ (G.ends e).2 ∈ c.supp) }
structure kw (G : MG V E) (e₀ : E) where
 M : Finset E
 T₁ : Finset E
 T₂ : Finset E
 S₁ : Finset E
 S₂ : Finset E
 hM_pm : G.IsPerfectMatching M
 he0_M : e₀ ∈ M
 hT1_sub : T₁ ⊆ S₁
 hT2_sub : T₂ ⊆ S₂
 hS1_M : S₁ ⊆ M
 hS2_M : S₂ ⊆ M
 hdisj12 : Disjoint S₁ T₂
 hdisj21 : Disjoint S₂ T₁
 he0_S1 : e₀ ∉ S₁
 he0_S2 : e₀ ∉ S₂
 hS1_nl : ∀ e ∈ S₁, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 ≠
  (G.q6 Mᶜ).connectedComponentMk (G.ends e).2
 hS2_nl : ∀ e ∈ S₂, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 ≠
  (G.q6 Mᶜ).connectedComponentMk (G.ends e).2
 hS1_inj : Set.InjOn (fun e => s((G.q6 Mᶜ).connectedComponentMk (G.ends e).1,
  (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)) (S₁ : Set E)
 hS2_inj : Set.InjOn (fun e => s((G.q6 Mᶜ).connectedComponentMk (G.ends e).1,
  (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)) (S₂ : Set E)
 hS1_ac : (G.qj M S₁).IsAcyclic
 hS2_ac : (G.qj M S₂).IsAcyclic
 hS1_reach : (G.qj M S₁).Reachable
  ((G.q6 Mᶜ).connectedComponentMk (G.ends e₀).1)
  ((G.q6 Mᶜ).connectedComponentMk (G.ends e₀).2)
 hS2_reach : (G.qj M S₂).Reachable
  ((G.q6 Mᶜ).connectedComponentMk (G.ends e₀).1)
  ((G.q6 Mᶜ).connectedComponentMk (G.ends e₀).2)
 hT1_odd : ∀ c : (G.q6 Mᶜ).ConnectedComponent,
  Odd ((T₁ : Set E) ∩ G.qx M c).ncard ↔ Odd c.supp.ncard
 hT2_odd : ∀ c : (G.q6 Mᶜ).ConnectedComponent,
  Odd ((T₂ : Set E) ∩ G.qx M c).ncard ↔ Odd c.supp.ncard
def kw.swap {G : MG V E} {e₀ : E}
  (D : kw G e₀) : kw G e₀ where
 M := D.M; T₁ := D.T₂; T₂ := D.T₁; S₁ := D.S₂; S₂ := D.S₁
 hM_pm := D.hM_pm; he0_M := D.he0_M
 hT1_sub := D.hT2_sub; hT2_sub := D.hT1_sub
 hS1_M := D.hS2_M; hS2_M := D.hS1_M
 hdisj12 := D.hdisj21; hdisj21 := D.hdisj12
 he0_S1 := D.he0_S2; he0_S2 := D.he0_S1
 hS1_nl := D.hS2_nl; hS2_nl := D.hS1_nl
 hS1_inj := D.hS2_inj; hS2_inj := D.hS1_inj
 hS1_ac := D.hS2_ac; hS2_ac := D.hS1_ac
 hS1_reach := D.hS2_reach; hS2_reach := D.hS1_reach
 hT1_odd := D.hT2_odd; hT2_odd := D.hT1_odd
theorem zn {G : MG V E}
  (hcubic : G.qv) (h3ec : G.ke) (e₀ : E) :
  Nonempty (kw G e₀) := by
 classical
 have hbridge : G.IsBridgeless := j7 h3ec
 obtain ⟨M, hM_pm, he0_M, hM_3cut⟩ := q0a hcubic hbridge e₀
 set Gc := G.q6 Mᶜ
 set q : V -> Gc.ConnectedComponent := Gc.connectedComponentMk
 have hq_surj : Function.Surjective q := fun c =>
  c.nonempty_supp.imp fun v hv => (ConnectedComponent.mem_supp_iff _ _).mp hv
 have : Nonempty V := ⟨(G.ends e₀).1⟩
 have : Nonempty Gc.ConnectedComponent := ⟨q (G.ends e₀).1⟩
 have hC_closed : ∀ e : E, e ∉ M -> q (G.ends e).1 = q (G.ends e).2 := by
  intro e heM
  have hadj : Gc.Adj (G.ends e).1 (G.ends e).2 :=
   ⟨e, mem_compl.mpr heM, Or.inl ⟨rfl, rfl⟩⟩
  exact ConnectedComponent.sound hadj.reachable
 let E_del := { e : E // e ∈ M /\ e ≠ e₀ /\ q (G.ends e).1 ≠ q (G.ends e).2 }
 let H_del : MG Gc.ConnectedComponent E_del := {
  ends := fun e => (q (G.ends e.1).1, q (G.ends e.1).2)
  loopless := fun e => e.2.2.2
 }
 have h4ec : ∀ S : Finset Gc.ConnectedComponent,
   S.Nonempty -> S ≠ Finset.univ ->
   4 ≤ (G.q2 (Finset.univ.filter fun v => q v ∈ S)).card := by
  intro S hSne hSfull
  let U : Finset V := Finset.univ.filter fun v => q v ∈ S
  have hUne : U.Nonempty := by
   obtain ⟨c, hc⟩ := hSne; obtain ⟨v, rfl⟩ := hq_surj c; exact ⟨v, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  have hUfull : U ≠ Finset.univ := by
   intro hfull
   apply hSfull
   ext c; simp only [mem_univ, iff_true]; obtain ⟨v, rfl⟩ := hq_surj c
   have hv : v ∈ U := by rw [hfull]; exact mem_univ v
   exact (mem_filter.mp hv).2
  have hge3 : 3 ≤ (G.q2 U).card := h3ec U hUne hUfull
  have hsubM : G.q2 U ⊆ M := by
   intro e he
   by_contra hnotM
   have hqeq := hC_closed e hnotM
   rw [q3] at he; simp only [U, mem_filter, mem_univ, true_and, hqeq] at he
   tauto
  have hne3 : (G.q2 U).card ≠ 3 := by
   intro h3
   have h1 := hM_3cut U h3
   have hinter : M ∩ G.q2 U = G.q2 U := Finset.inter_eq_right.mpr hsubM
   rw [hinter, h3] at h1; omega
  change 4 ≤ (G.q2 U).card; omega
 have hNW2 : ∀ g : Gc.ConnectedComponent -> Gc.ConnectedComponent,
   2 * (#(Finset.univ.image g) - 1) ≤ (H_del.zc g).card := by
  intro g
  set P := Finset.univ.image g
  set p := P.card
  by_cases hp : p ≤ 1
  . simp [Nat.sub_eq_zero_of_le hp]
  push Not at hp
  let CrossG : Finset E := Finset.univ.filter fun e => g (q (G.ends e).1) ≠ g (q (G.ends e).2)
  have hdouble :
    ∑ r ∈ P, (G.q2 (Finset.univ.filter fun v => g (q v) = r)).card = 2 * CrossG.card := by
   have h1 : ∀ e : E,
     (P.filter fun r => e ∈ G.q2 (Finset.univ.filter fun v => g (q v) = r)).card =
      if e ∈ CrossG then 2 else 0 := by
    intro e
    by_cases hcross : g (q (G.ends e).1) ≠ g (q (G.ends e).2)
    .
     have hmem : e ∈ CrossG := mem_filter.mpr ⟨mem_univ _, hcross⟩
     rw [if_pos hmem]
     have heq : (P.filter fun r =>
       e ∈ G.q2 (Finset.univ.filter fun v => g (q v) = r)) =
       {g (q (G.ends e).1), g (q (G.ends e).2)} := by
      ext r; simp only [mem_filter, q3, mem_univ, true_and,
       mem_insert, mem_singleton]
      constructor
      .
       rintro ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
       . exact Or.inl h1.symm
       . exact Or.inr h2.symm
      .
       rintro (rfl | rfl)
       . exact ⟨mem_image_of_mem _ (mem_univ _), Or.inl ⟨rfl, Ne.symm hcross⟩⟩
       . exact ⟨mem_image_of_mem _ (mem_univ _), Or.inr ⟨hcross, rfl⟩⟩
     rw [heq, card_pair hcross]
    .
     push Not at hcross
     rw [if_neg (by simp [CrossG, hcross])]; rw [card_eq_zero, Finset.filter_eq_empty_iff]; intro r _; simp only [q3, mem_filter, mem_univ, true_and, hcross]
     tauto
   calc ∑ r ∈ P, (G.q2 (Finset.univ.filter fun v => g (q v) = r)).card = ∑ r ∈ P, ∑ e : E, if e ∈ G.q2 (Finset.univ.filter fun v => g (q v) = r) then 1 else 0 :=
      Finset.sum_congr rfl fun r _ => by rw [Finset.card_eq_sum_ones, <- sum_filter]; simp
    _ = ∑ e : E, ∑ r ∈ P, if e ∈ G.q2 (Finset.univ.filter fun v => g (q v) = r) then 1 else 0 := Finset.sum_comm
    _ = ∑ e : E, (P.filter fun r => e ∈ G.q2 (Finset.univ.filter fun v => g (q v) = r)).card :=
      Finset.sum_congr rfl fun e _ => by rw [card_filter]
    _ = ∑ e : E, if e ∈ CrossG then 2 else 0 := Finset.sum_congr rfl fun e _ => h1 e
    _ = 2 * CrossG.card := by simp [Nat.mul_comm]
  have h4p : 4 * p ≤ ∑ r ∈ P, (G.q2 (Finset.univ.filter fun v => g (q v) = r)).card := by
   calc 4 * p = ∑ _r ∈ P, 4 := by simp [p, Nat.mul_comm]
    _ ≤ ∑ r ∈ P, (G.q2 (Finset.univ.filter fun v => g (q v) = r)).card := by
      apply sum_le_sum
      intro r hr
      let Sr : Finset Gc.ConnectedComponent := Finset.univ.filter fun c => g c = r
      have hSr_ne : Sr.Nonempty := by
       obtain ⟨c, _, hc⟩ := mem_image.mp hr; exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
      have hSr_full : Sr ≠ Finset.univ := by
       obtain ⟨r', hr', hr'r⟩ := exists_mem_ne hp r; obtain ⟨c', _, hc'⟩ := mem_image.mp hr'; intro hfull
       have hc'_in : c' ∈ Sr := by rw [hfull]; exact mem_univ c'
       exact hr'r (hc'.symm.trans (mem_filter.mp hc'_in).2)
      have hpre : (Finset.univ.filter fun v => q v ∈ Sr) =
        (Finset.univ.filter fun v => g (q v) = r) := by
       ext v; simp [Sr]
      rw [<- hpre]; exact h4ec Sr hSr_ne hSr_full
  have hbij : (CrossG.erase e₀).card = (H_del.zc g).card := by
   symm
   refine card_bij (fun e _ => e.1) ?_ ?_ ?_
   .
    intro e he
    have hcross : g (q (G.ends e.1).1) ≠ g (q (G.ends e.1).2) := (mem_filter.mp he).2
    exact mem_erase.mpr ⟨e.2.2.1, mem_filter.mpr ⟨mem_univ _, hcross⟩⟩
   . intro e₁ _ e₂ _ h; exact Subtype.ext h
   .
    intro e he
    obtain ⟨hne0, hcross'⟩ := mem_erase.mp he
    have hcross : g (q (G.ends e).1) ≠ g (q (G.ends e).2) := (mem_filter.mp hcross').2
    have hqne : q (G.ends e).1 ≠ q (G.ends e).2 := fun h => hcross (congrArg g h)
    have heM : e ∈ M := by
     by_contra hnotM
     exact hqne (hC_closed e hnotM)
    exact ⟨⟨e, heM, hne0, hqne⟩, mem_filter.mpr ⟨mem_univ _, hcross⟩, rfl⟩
  have herase : CrossG.card - 1 ≤ (CrossG.erase e₀).card := by
   by_cases hmem : e₀ ∈ CrossG
   . have := Finset.card_erase_add_one hmem; omega
   . rw [erase_eq_of_notMem hmem]; omega
  omega
 obtain ⟨S, hStree, hSdisj⟩ := q0j H_del 2 hNW2
 let oddCycles : Finset Gc.ConnectedComponent :=
  Finset.univ.filter fun c => Odd c.supp.ncard
 have hodd_even : Even oddCycles.card := by
  have h1 := SimpleGraph.odd_ncard_oddComponents (G := Gc)
  have h2 : Even (Fintype.card V) := jf hcubic
  have hcard_eq : oddCycles.card = Gc.oddComponents.ncard := by
   rw [Set.ncard_eq_toFinset_card']
   congr 1
   ext c; simp only [oddCycles, mem_filter, mem_univ, true_and, Set.mem_toFinset,
    SimpleGraph.oddComponents, Set.mem_ofPred_eq]
  rw [Nat.card_eq_fintype_card] at h1; rw [<- hcard_eq] at h1; rw [Nat.even_iff] at h2 ⊢; simp only [Nat.odd_iff] at h1; omega
 have extractForest : ∀ i : Fin 2,
   ∃ Ti : Finset E,
    Ti ⊆ (S i).image Subtype.val /\
    (G.qj M Ti).IsAcyclic /\
    (∀ c : Gc.ConnectedComponent,
     Odd ((Ti : Set E) ∩ G.qx M c).ncard ↔ Odd c.supp.ncard) := by
  intro i; obtain ⟨Pi, hPi_le, hPi_acyc, hPi_odd⟩ :=
   q11 (H_del.q6 (S i)) (hStree i).1 oddCycles hodd_even
  let Ti_sub : Finset E_del := (S i).filter fun e => Pi.Adj (H_del.ends e).1 (H_del.ends e).2
  let Ti : Finset E := Ti_sub.image Subtype.val
  have hTi_sub : Ti ⊆ (S i).image Subtype.val :=
   image_subset_image (filter_subset _ _)
  have hTi_quot : G.qj M Ti = Pi := by
   ext c₁ c₂; constructor
   .
    rintro ⟨_, e, heTi, h12⟩
    obtain ⟨e', he'sub, rfl⟩ := mem_image.mp heTi
    have hadj : Pi.Adj (q (G.ends e'.1).1) (q (G.ends e'.1).2) := (mem_filter.mp he'sub).2
    change (q (G.ends e'.1).1 = c₁ /\ q (G.ends e'.1).2 = c₂) \/
        (q (G.ends e'.1).1 = c₂ /\ q (G.ends e'.1).2 = c₁) at h12
    rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . rwa [h1, h2] at hadj
    . rw [h1, h2] at hadj; exact hadj.symm
   .
    intro hadj
    have hadjS : (H_del.q6 (S i)).Adj c₁ c₂ := hPi_le hadj
    obtain ⟨e', he'S, h12⟩ := hadjS
    have he'Pi : Pi.Adj (H_del.ends e').1 (H_del.ends e').2 := by
     rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . rwa [h1, h2]
     . rw [h1, h2]; exact hadj.symm
    refine ⟨Pi.ne_of_adj hadj, e'.1,
     mem_image.mpr ⟨e', mem_filter.mpr ⟨he'S, he'Pi⟩, rfl⟩, h12⟩
  refine ⟨Ti, hTi_sub, hTi_quot.symm ▸ hPi_acyc, ?_⟩; intro c
  have hinj := (hStree i).injOn_ends
  have hdeg_eq : ((Ti : Set E) ∩ G.qx M c).ncard = (Pi.neighborSet c).ncard := by
   rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']; refine card_bij
    (fun e _ => if q (G.ends e).1 = c then q (G.ends e).2 else q (G.ends e).1)
    ?_ ?_ ?_
   .
    intro e he
    rw [Set.mem_toFinset] at he; obtain ⟨heTi, hecut⟩ := he; obtain ⟨e', he'sub, rfl⟩ := mem_image.mp heTi
    have hadj : Pi.Adj (q (G.ends e'.1).1) (q (G.ends e'.1).2) := (mem_filter.mp he'sub).2
    have hecut' : (q (G.ends e'.1).1 = c /\ q (G.ends e'.1).2 ≠ c) \/
      (q (G.ends e'.1).1 ≠ c /\ q (G.ends e'.1).2 = c) := by
     simpa only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff, q, Gc] using hecut
    rw [Set.mem_toFinset, mem_neighborSet]
    split_ifs with h1
    . rwa [h1] at hadj
    .
     rcases hecut' with ⟨h1', _⟩ | ⟨_, h2'⟩
     . exact False.elim (h1 h1')
     . rw [h2'] at hadj; exact hadj.symm
   .
    intro e₁ he₁ e₂ he₂ heq
    rw [Set.mem_toFinset] at he₁ he₂; obtain ⟨he1Ti, he1cut⟩ := he₁; obtain ⟨he2Ti, he2cut⟩ := he₂; obtain ⟨e₁', he1'sub, rfl⟩ := mem_image.mp he1Ti; obtain ⟨e₂', he2'sub, rfl⟩ := mem_image.mp he2Ti
    have he1'S : e₁' ∈ S i := (mem_filter.mp he1'sub).1
    have he2'S : e₂' ∈ S i := (mem_filter.mp he2'sub).1
    have he1cut' : (q (G.ends e₁'.1).1 = c /\ q (G.ends e₁'.1).2 ≠ c) \/
      (q (G.ends e₁'.1).1 ≠ c /\ q (G.ends e₁'.1).2 = c) := by
     simpa only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff, q, Gc] using he1cut
    have he2cut' : (q (G.ends e₂'.1).1 = c /\ q (G.ends e₂'.1).2 ≠ c) \/
      (q (G.ends e₂'.1).1 ≠ c /\ q (G.ends e₂'.1).2 = c) := by
     simpa only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff, q, Gc] using he2cut
    have hsym_eq : s((H_del.ends e₁').1, (H_del.ends e₁').2) =
      s((H_del.ends e₂').1, (H_del.ends e₂').2) := by
     dsimp only [H_del]
     by_cases h1 : q (G.ends e₁'.1).1 = c <;> by_cases h2 : q (G.ends e₂'.1).1 = c
     .
      simp only [if_pos h1, if_pos h2] at heq
      rw [h1, h2, heq]
     .
      simp only [if_pos h1, if_neg h2] at heq
      rcases he2cut' with ⟨h2a, _⟩ | ⟨_, h2b⟩
      . exact False.elim (h2 h2a)
      . rw [h1, h2b, heq, Sym2.eq_swap]
     .
      simp only [if_neg h1, if_pos h2] at heq
      rcases he1cut' with ⟨h1a, _⟩ | ⟨_, h1b⟩
      . exact False.elim (h1 h1a)
      . rw [h1b, h2, heq, Sym2.eq_swap]
     .
      simp only [if_neg h1, if_neg h2] at heq
      rcases he1cut' with ⟨h1a, _⟩ | ⟨_, h1b⟩
      . exact False.elim (h1 h1a)
      .
       rcases he2cut' with ⟨h2a, _⟩ | ⟨_, h2b⟩
       . exact False.elim (h2 h2a)
       . rw [h1b, h2b, heq]
    exact congrArg Subtype.val (hinj he1'S he2'S hsym_eq)
   .
    intro c' hc'
    rw [Set.mem_toFinset, mem_neighborSet] at hc'
    have hadjS : (H_del.q6 (S i)).Adj c c' := hPi_le hc'
    obtain ⟨e', he'S, h12⟩ := hadjS
    have he'Pi : Pi.Adj (H_del.ends e').1 (H_del.ends e').2 := by
     rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . rwa [h1, h2]
     . rw [h1, h2]; exact hc'.symm
    have he'Ti : e'.1 ∈ Ti :=
     mem_image.mpr ⟨e', mem_filter.mpr ⟨he'S, he'Pi⟩, rfl⟩
    have hcne : c ≠ c' := Pi.ne_of_adj hc'
    have h12' : (q (G.ends e'.1).1 = c /\ q (G.ends e'.1).2 = c') \/
      (q (G.ends e'.1).1 = c' /\ q (G.ends e'.1).2 = c) := h12
    have he'cut : e'.1 ∈ G.qx M c := by
     simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; change (q (G.ends e'.1).1 = c /\ q (G.ends e'.1).2 ≠ c) \/
         (q (G.ends e'.1).1 ≠ c /\ q (G.ends e'.1).2 = c)
     rcases h12' with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . exact Or.inl ⟨h1, h2.symm ▸ hcne.symm⟩
     . exact Or.inr ⟨h1.symm ▸ hcne.symm, h2⟩
    refine ⟨e'.1, Set.mem_toFinset.mpr ⟨he'Ti, he'cut⟩, ?_⟩; rcases h12' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . rw [if_pos h1, h2]
    . rw [if_neg (h1.symm ▸ hcne.symm), h1]
  rw [hdeg_eq, hPi_odd c]; simp [oddCycles]
 obtain ⟨T₁, hT1_sub, hT1_acyc, hT1_odd⟩ := extractForest 0; obtain ⟨T₂, hT2_sub, hT2_acyc, hT2_odd⟩ := extractForest 1
 have hS_props : ∀ (i : Fin 2) (e : E), e ∈ (S i).image Subtype.val ->
   e ∈ M /\ e ≠ e₀ /\ q (G.ends e).1 ≠ q (G.ends e).2 := by
  intro i e he; obtain ⟨e', _, rfl⟩ := mem_image.mp he; exact e'.2
 have hS_inj : ∀ (i : Fin 2),
   Set.InjOn (fun e : E => s(q (G.ends e).1, q (G.ends e).2)) (((S i).image Subtype.val : Finset E) : Set E) := by
  intro i e₁ he₁ e₂ he₂ heq; obtain ⟨e₁', he1'S, rfl⟩ := mem_image.mp he₁; obtain ⟨e₂', he2'S, rfl⟩ := mem_image.mp he₂; exact congrArg Subtype.val ((hStree i).injOn_ends he1'S he2'S heq)
 have hS_quot_eq : ∀ i : Fin 2, G.qj M ((S i).image Subtype.val) = H_del.q6 (S i) := by
  intro i; ext c₁ c₂; simp only [qj, q6]; constructor
  .
   rintro ⟨hne, e, heimg, h12⟩
   obtain ⟨e', he'S, rfl⟩ := mem_image.mp heimg; exact ⟨e', he'S, h12⟩
  .
   rintro ⟨e', he'S, h12⟩
   refine ⟨?_, e'.1, mem_image.mpr ⟨e', he'S, rfl⟩, h12⟩; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . exact h1 ▸ h2 ▸ e'.2.2.2
   . exact h1 ▸ h2 ▸ e'.2.2.2.symm
 have hS_disj_img : Disjoint ((S 0).image Subtype.val) ((S 1).image Subtype.val) := by
  rw [Finset.disjoint_left]; intro e he1 he2; obtain ⟨e₁', he1'S, rfl⟩ := mem_image.mp he1; obtain ⟨e₂', he2'S, heq⟩ := mem_image.mp he2
  have hsub_eq : e₁' = e₂' := Subtype.ext heq.symm
  subst hsub_eq; exact Finset.disjoint_left.mp (hSdisj (by decide : (0 : Fin 2) ≠ 1)) he1'S he2'S
 refine ⟨{
  M := M
  T₁ := T₁
  T₂ := T₂
  S₁ := (S 0).image Subtype.val
  S₂ := (S 1).image Subtype.val
  hM_pm := hM_pm
  he0_M := he0_M
  hT1_sub := hT1_sub
  hT2_sub := hT2_sub
  hS1_M := fun e he => (hS_props 0 e he).1
  hS2_M := fun e he => (hS_props 1 e he).1
  hdisj12 := hS_disj_img.mono_right hT2_sub
  hdisj21 := hS_disj_img.symm.mono_right hT1_sub
  he0_S1 := fun h => (hS_props 0 e₀ h).2.1 rfl
  he0_S2 := fun h => (hS_props 1 e₀ h).2.1 rfl
  hS1_nl := fun e he => (hS_props 0 e he).2.2
  hS2_nl := fun e he => (hS_props 1 e he).2.2
  hS1_inj := hS_inj 0
  hS2_inj := hS_inj 1
  hS1_ac := (hS_quot_eq 0).symm ▸ (hStree 0).1.isAcyclic
  hS2_ac := (hS_quot_eq 1).symm ▸ (hStree 1).1.isAcyclic
  hS1_reach := (hS_quot_eq 0).symm ▸ (hStree 0).1.connected.preconnected _ _
  hS2_reach := (hS_quot_eq 1).symm ▸ (hStree 1).1.connected.preconnected _ _
  hT1_odd := hT1_odd
  hT2_odd := hT2_odd
 }⟩
def b13 : Finset (Finset (Fin 13)) :=
 (Finset.univ : Finset (Fin 13)).image (fun t => {t, t + 1, t + 4}) ∪
 (Finset.univ : Finset (Fin 13)).image (fun t => {t, t + 2, t + 7})
def qw (G : MG V E) (color : E -> Fin 13) : Prop :=
 ∀ v : V, (G.q0 v).image color ∈ b13
def kb (b₁ b₂ : Bool) : Fin 13 :=
 match b₁, b₂ with
 | false, false => 1
 | false, true  => 2
 | true,  false => 7
 | true,  true  => 4
theorem q12 {G : MG V E} (hcubic : G.qv)
  {M : Finset E} (hM_pm : G.IsPerfectMatching M)
  (c : (G.q6 Mᶜ).ConnectedComponent)
  (B : Finset V) (hBsub : ∀ v ∈ B, v ∈ c.supp) (hBeven : Even B.card) :
  ∃ b : E -> Bool, ∀ v : V, v ∈ c.supp ->
   ∀ f₁ f₂ : E, f₁ ∈ Mᶜ -> f₂ ∈ Mᶜ -> f₁ ∈ G.q0 v -> f₂ ∈ G.q0 v -> f₁ ≠ f₂ ->
    (b f₁ ≠ b f₂ ↔ v ∈ B) := by
 classical
 let Gc := G.q6 Mᶜ
 let Vc : Finset V := c.supp.toFinset
 let Ec : Finset E := Mᶜ.filter fun e => (G.ends e).1 ∈ Vc /\ (G.ends e).2 ∈ Vc
 have hinc_sub : ∀ v ∈ Vc, Mᶜ ∩ G.q0 v ⊆ Ec := by
  intro v hv e he; obtain ⟨heMc, hev⟩ := mem_inter.mp he; refine mem_filter.mpr ⟨heMc, ?_, ?_⟩
  .
   rw [q1] at hev
   rcases hev with h1 | h2
   . rwa [h1]
   .
    have hadj : Gc.Adj (G.ends e).1 v := ⟨e, heMc, Or.inl ⟨rfl, h2⟩⟩
    rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hv ⊢; exact (ConnectedComponent.sound hadj.reachable).trans hv
  .
   rw [q1] at hev
   rcases hev with h1 | h2
   .
    have hadj : Gc.Adj v (G.ends e).2 := ⟨e, heMc, Or.inl ⟨h1, rfl⟩⟩
    rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hv ⊢; exact (ConnectedComponent.sound hadj.reachable.symm).trans hv
   . rwa [h2]
 have hdeg2 : ∀ v ∈ Vc, (Ec ∩ G.q0 v).card = 2 := by
  intro v hv
  have heq : Ec ∩ G.q0 v = Mᶜ ∩ G.q0 v := by
   apply Finset.Subset.antisymm
   . exact inter_subset_inter_right (filter_subset (fun e => (G.ends e).1 ∈ Vc /\ (G.ends e).2 ∈ Vc) Mᶜ)
   . exact subset_inter (hinc_sub v hv) inter_subset_right
  rw [heq]
  have hdisj : Disjoint (M ∩ G.q0 v) (Mᶜ ∩ G.q0 v) :=
   disjoint_compl_right.mono inter_subset_left inter_subset_left
  have hunion : (M ∩ G.q0 v) ∪ (Mᶜ ∩ G.q0 v) = G.q0 v := by
   rw [<- union_inter_distrib_right, union_compl, univ_inter]
  have hc := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, hM_pm v, hcubic v] at hc; omega
 have hVc_ne : Vc.Nonempty := by
  obtain ⟨v, hv⟩ := c.nonempty_supp; exact ⟨v, Set.mem_toFinset.mpr hv⟩
 obtain ⟨v_seed, hv_seed⟩ := hVc_ne
 have hEc_ne : Ec.Nonempty := by
  have hpos : 0 < (Ec ∩ G.q0 v_seed).card := by rw [hdeg2 v_seed hv_seed]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos; exact ⟨e, (mem_inter.mp he).1⟩
 obtain ⟨e₀, he₀⟩ := hEc_ne
 let Ec' : Finset E := Ec.erase e₀
 let u₀ : ↥Vc := ⟨(G.ends e₀).1, (mem_filter.mp he₀).2.1⟩
 let v₀ : ↥Vc := ⟨(G.ends e₀).2, (mem_filter.mp he₀).2.2⟩
 have hu0v0_ne : u₀ ≠ v₀ := fun h => G.loopless e₀ (congrArg Subtype.val h)
 let Gc_sub : SimpleGraph ↥Vc := {
  Adj := fun a b => ∃ e ∈ Ec', ((G.ends e).1 = a.1 /\ (G.ends e).2 = b.1) \/
   ((G.ends e).1 = b.1 /\ (G.ends e).2 = a.1)
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun _ ⟨e, _, h⟩ => by
   rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact G.loopless e (h1.trans h2.symm)⟩
 }
 have hEc_cut_even : ∀ S : Finset V, S ⊆ Vc -> Even (Ec ∩ G.q2 S).card := by
  intro S hSVc
  let G_Ec : MG V ↥Ec := {
   ends := fun e => G.ends e.1
   loopless := fun e => G.loopless e.1
  }
  have hhs := G_Ec.zs S
  have hdeg_eq : ∀ v ∈ S, (G_Ec.q0 v).card = 2 := by
   intro v hv; rw [<- hdeg2 v (hSVc hv)]; refine card_bij (fun e _ => e.1) ?_ ?_ ?_
   .
    intro e he
    rw [q1] at he; exact mem_inter.mpr ⟨e.2, (q1 G v e.1).mpr he⟩
   . intro e₁ _ e₂ _ h; exact Subtype.ext h
   .
    intro e he
    obtain ⟨heEc, heinc⟩ := mem_inter.mp he; exact ⟨⟨e, heEc⟩, (q1 G_Ec v ⟨e, heEc⟩).mpr ((q1 G v e).mp heinc), rfl⟩
  have hcut_eq : (G_Ec.q2 S).card = (Ec ∩ G.q2 S).card := by
   refine card_bij (fun e _ => e.1) ?_ ?_ ?_
   .
    intro e he
    rw [q3] at he; exact mem_inter.mpr ⟨e.2, (q3 G S e.1).mpr he⟩
   . intro e₁ _ e₂ _ h; exact Subtype.ext h
   .
    intro e he
    obtain ⟨heEc, hecut⟩ := mem_inter.mp he; exact ⟨⟨e, heEc⟩, (q3 G_Ec S ⟨e, heEc⟩).mpr ((q3 G S e).mp hecut), rfl⟩
  have hsum : ∑ v ∈ S, (G_Ec.q0 v).card = 2 * S.card := by
   calc ∑ v ∈ S, (G_Ec.q0 v).card = ∑ _v ∈ S, 2 := sum_congr rfl hdeg_eq
    _ = 2 * S.card := by simp [Nat.mul_comm]
  rw [hsum, hcut_eq] at hhs; rw [Nat.even_iff]; omega
 have hGc_sub_conn : Gc_sub.Connected := by
  have : Nonempty ↥Vc := ⟨u₀⟩
  let S : Finset V := Finset.univ.filter fun x => ∃ hx : x ∈ Vc, Gc_sub.Reachable u₀ ⟨x, hx⟩
  have hSsub : S ⊆ Vc := fun x hx => (mem_filter.mp hx).2.1
  have hu0S : u₀.1 ∈ S := mem_filter.mpr ⟨mem_univ _, u₀.2, Reachable.refl u₀⟩
  have hcut_sub : Ec ∩ G.q2 S ⊆ {e₀} := by
   intro e he; obtain ⟨heEc, hecut⟩ := mem_inter.mp he; rw [mem_singleton]
   by_contra hne0
   have heEc' : e ∈ Ec' := mem_erase.mpr ⟨hne0, heEc⟩
   have h1Vc : (G.ends e).1 ∈ Vc := (mem_filter.mp heEc).2.1
   have h2Vc : (G.ends e).2 ∈ Vc := (mem_filter.mp heEc).2.2
   have hadj : Gc_sub.Adj ⟨(G.ends e).1, h1Vc⟩ ⟨(G.ends e).2, h2Vc⟩ :=
    ⟨e, heEc', Or.inl ⟨rfl, rfl⟩⟩
   rw [q3] at hecut; rcases hecut with ⟨h1S, h2nS⟩ | ⟨h1nS, h2S⟩
   .
    have hr1 := (mem_filter.mp h1S).2.2
    exact h2nS (mem_filter.mpr ⟨mem_univ _, h2Vc, hr1.trans hadj.reachable⟩)
   .
    have hr2 := (mem_filter.mp h2S).2.2
    exact h1nS (mem_filter.mpr ⟨mem_univ _, h1Vc, hr2.trans hadj.symm.reachable⟩)
  have hcut_empty : Ec ∩ G.q2 S = ∅ := by
   have heven := hEc_cut_even S hSsub
   have hle1 : (Ec ∩ G.q2 S).card ≤ 1 :=
    (card_le_card hcut_sub).trans (by simp)
   rw [Nat.even_iff] at heven; exact card_eq_zero.mp (by omega)
  have hSVc_eq : S = Vc := by
   apply Finset.Subset.antisymm hSsub
   intro x hxVc
   have hreach : Gc.Reachable u₀.1 x := by
    have h1 : Gc.connectedComponentMk u₀.1 = c :=
     (ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp u₀.2)
    have h2 : Gc.connectedComponentMk x = c :=
     (ConnectedComponent.mem_supp_iff _ _).mp (Set.mem_toFinset.mp hxVc)
    exact ConnectedComponent.exact (h1.trans h2.symm)
   refine NWT.nwt_rc (fun y => y ∈ S) (fun a b hab haS => ?_) hreach hu0S; obtain ⟨e, heMc, h12⟩ := hab
   have haVc : a ∈ Vc := hSsub haS
   have heEc : e ∈ Ec := hinc_sub a haVc (mem_inter.mpr ⟨heMc, (q1 G a e).mpr
    (by rcases h12 with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2)⟩)
   by_contra hbnot
   have hecut : e ∈ G.q2 S := by
    rw [q3]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . exact Or.inl ⟨by rwa [h1], by rwa [h2]⟩
    . exact Or.inr ⟨by rwa [h1], by rwa [h2]⟩
   have : e ∈ Ec ∩ G.q2 S := mem_inter.mpr ⟨heEc, hecut⟩
   rw [hcut_empty] at this; exact notMem_empty e this
  refine Connected.mk fun a b => ?_
  have haS : a.1 ∈ S := by rw [hSVc_eq]; exact a.2
  have hbS : b.1 ∈ S := by rw [hSVc_eq]; exact b.2
  have ha : Gc_sub.Reachable u₀ a := (mem_filter.mp haS).2.2
  have hb : Gc_sub.Reachable u₀ b := (mem_filter.mp hbS).2.2
  exact ha.symm.trans hb
 have hEc_card : Ec.card = Vc.card := by
  let G_Ec : MG V ↥Ec := { ends := fun e => G.ends e.1, loopless := fun e => G.loopless e.1 }
  have hhs := G_Ec.zs Vc
  have hcut0 : G_Ec.q2 Vc = ∅ := by
   ext ⟨e, heEc⟩; simp only [q3, notMem_empty, iff_false]
   have h1 := (mem_filter.mp heEc).2.1
   have h2 := (mem_filter.mp heEc).2.2
   dsimp [G_Ec]; tauto
  have hint : (G_Ec.q4 Vc).card = Ec.card := by
   have heq : G_Ec.q4 Vc = Finset.univ := by
    ext ⟨e, heEc⟩; simp only [q4, mem_filter, mem_univ, true_and, iff_true]; exact (mem_filter.mp heEc).2
   rw [heq, Finset.card_univ, Fintype.card_coe]
  have hsum : ∑ v ∈ Vc, (G_Ec.q0 v).card = 2 * Vc.card := by
   have h1 : ∑ v ∈ Vc, (G_Ec.q0 v).card = ∑ _v ∈ Vc, 2 := sum_congr rfl fun v hv => by
    rw [<- hdeg2 v hv]; refine card_bij (fun e _ => e.1) ?_ ?_ ?_
    . intro e he; exact mem_inter.mpr ⟨e.2, (q1 G v e.1).mpr ((q1 G_Ec v e).mp he)⟩
    . intro e₁ _ e₂ _ h; exact Subtype.ext h
    .
     intro e he
     obtain ⟨heEc, heinc⟩ := mem_inter.mp he; exact ⟨⟨e, heEc⟩, (q1 G_Ec v ⟨e, heEc⟩).mpr ((q1 G v e).mp heinc), rfl⟩
   rw [h1]; simp [Nat.mul_comm]
  rw [hsum, hint, hcut0, Finset.card_empty, add_zero] at hhs; omega
 have hEc'_card : Ec'.card + 1 = Vc.card := by
  have h1 : Ec'.card + 1 = Ec.card := Finset.card_erase_add_one he₀
  omega
 have hGc_sub_edge_le : Gc_sub.edgeSet.ncard ≤ Ec'.card := by
  let mapE : E -> Sym2 ↥Vc := fun e =>
   if h : (G.ends e).1 ∈ Vc /\ (G.ends e).2 ∈ Vc then
    s(⟨(G.ends e).1, h.1⟩, ⟨(G.ends e).2, h.2⟩)
   else s(u₀, u₀)
  have hsub : Gc_sub.edgeSet ⊆ mapE '' (Ec' : Set E) := by
   intro s hs
   induction s using Sym2.ind with
   | _ a b =>
    obtain ⟨e, heEc', h12⟩ := hs
    have h12Vc : (G.ends e).1 ∈ Vc /\ (G.ends e).2 ∈ Vc :=
     (mem_filter.mp (Finset.mem_of_mem_erase heEc')).2
    refine ⟨e, heEc', ?_⟩; simp only [mapE, dif_pos h12Vc]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . congr 1 <;> exact Subtype.ext (by assumption)
    . rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption)
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
   ((Set.ncard_image_le (Set.toFinite _)).trans (by rw [Set.ncard_coe_finset]))
 have hGc_sub_card_ge := hGc_sub_conn.card_vert_le_card_edgeSet_add_one
 rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hGc_sub_card_ge
 have hGc_sub_tree : Gc_sub.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe]; exact ⟨hGc_sub_conn, by omega⟩
 let compU0 : Sym2 ↥Vc -> Finset V := fun s =>
  Finset.univ.filter fun x => ∃ hx : x ∈ Vc, (Gc_sub.deleteEdges {s}).Reachable u₀ ⟨x, hx⟩
 let b : E -> Bool := fun e =>
  if h : e ∈ Ec' then
   have h12 : (G.ends e).1 ∈ Vc /\ (G.ends e).2 ∈ Vc :=
    (mem_filter.mp (Finset.mem_of_mem_erase h)).2
   decide (Odd (B ∩ compU0 s(⟨(G.ends e).1, h12.1⟩, ⟨(G.ends e).2, h12.2⟩)).card)
  else false
 have hEc'_inj : ∀ e₁ ∈ Ec', ∀ e₂ ∈ Ec',
   s((G.ends e₁).1, (G.ends e₁).2) = s((G.ends e₂).1, (G.ends e₂).2) -> e₁ = e₂ := by
  let mapE : E -> Sym2 ↥Vc := fun e =>
   if h : (G.ends e).1 ∈ Vc /\ (G.ends e).2 ∈ Vc then
    s(⟨(G.ends e).1, h.1⟩, ⟨(G.ends e).2, h.2⟩)
   else s(u₀, u₀)
  have hImg : Ec'.image mapE = Gc_sub.edgeSet.toFinset := by
   ext s; simp only [mem_image, Set.mem_toFinset]
   induction s using Sym2.ind with
   | _ a b =>
    constructor
    .
     rintro ⟨e, heEc', heq⟩
     have h12 : (G.ends e).1 ∈ Vc /\ (G.ends e).2 ∈ Vc :=
      (mem_filter.mp (Finset.mem_of_mem_erase heEc')).2
     simp only [mapE, dif_pos h12] at heq; rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . exact ⟨e, heEc', Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
     . exact ⟨e, heEc', Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩⟩
    .
     rintro ⟨e, heEc', h12⟩
     have h12Vc : (G.ends e).1 ∈ Vc /\ (G.ends e).2 ∈ Vc :=
      (mem_filter.mp (Finset.mem_of_mem_erase heEc')).2
     refine ⟨e, heEc', ?_⟩; simp only [mapE, dif_pos h12Vc]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . congr 1 <;> exact Subtype.ext (by assumption)
     . rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption)
  have hinj := Finset.injOn_of_card_image_eq (s := Ec') (f := mapE) (by
   rw [hImg, <- Set.ncard_eq_toFinset_card']; omega)
  intro e₁ he1 e₂ he2 hsym
  apply hinj he1 he2
  have h1 : (G.ends e₁).1 ∈ Vc /\ (G.ends e₁).2 ∈ Vc :=
   (mem_filter.mp (Finset.mem_of_mem_erase he1)).2
  have h2 : (G.ends e₂).1 ∈ Vc /\ (G.ends e₂).2 ∈ Vc :=
   (mem_filter.mp (Finset.mem_of_mem_erase he2)).2
  simp only [mapE, dif_pos h1, dif_pos h2]; rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
  . congr 1 <;> exact Subtype.ext (by assumption)
  . rw [Sym2.eq_swap]; congr 1 <;> exact Subtype.ext (by assumption)
 have hGc_sub_deg : ∀ a : ↥Vc,
   (Gc_sub.neighborSet a).toFinset.card = if a = u₀ \/ a = v₀ then 1 else 2 := by
  intro a
  have hcard_inc : (Ec' ∩ G.q0 a.1).card = if a = u₀ \/ a = v₀ then 1 else 2 := by
   have he0_inc : e₀ ∈ G.q0 a.1 ↔ a = u₀ \/ a = v₀ := by
    rw [q1]; simp only [u₀, v₀, Subtype.ext_iff]; tauto
   have h2 := hdeg2 a.1 a.2
   by_cases h : a = u₀ \/ a = v₀
   .
    rw [if_pos h]
    have hmem : e₀ ∈ Ec ∩ G.q0 a.1 := mem_inter.mpr ⟨he₀, he0_inc.mpr h⟩
    have heq : Ec' ∩ G.q0 a.1 = (Ec ∩ G.q0 a.1).erase e₀ := by
     ext e; simp [Ec', mem_erase, mem_inter]
    rw [heq]; have := Finset.card_erase_add_one hmem; omega
   .
    rw [if_neg h]
    have hnot : e₀ ∉ Ec ∩ G.q0 a.1 := fun hm => h (he0_inc.mp (mem_inter.mp hm).2)
    have heq : Ec' ∩ G.q0 a.1 = Ec ∩ G.q0 a.1 := by
     ext e; simp only [Ec', mem_inter, mem_erase]; constructor
     . rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
     . rintro ⟨h1, h2⟩; exact ⟨⟨fun heq => hnot (heq ▸ mem_inter.mpr ⟨h1, h2⟩), h1⟩, h2⟩
    rw [heq, h2]
  rw [<- hcard_inc]
  symm
  refine card_bij
   (fun e he =>
    have h12 := (mem_filter.mp (Finset.mem_of_mem_erase (mem_inter.mp he).1)).2
    if (G.ends e).1 = a.1 then ⟨(G.ends e).2, h12.2⟩ else ⟨(G.ends e).1, h12.1⟩)
   ?_ ?_ ?_
  .
   intro e he
   obtain ⟨heEc', heinc⟩ := mem_inter.mp he; rw [Set.mem_toFinset, mem_neighborSet]; rw [q1] at heinc
   split_ifs with h1
   . exact ⟨e, heEc', Or.inl ⟨h1, rfl⟩⟩
   . exact ⟨e, heEc', Or.inr ⟨rfl, heinc.resolve_left h1⟩⟩
  .
   intro e₁ he1 e₂ he2 heq
   obtain ⟨he1Ec', he1inc⟩ := mem_inter.mp he1; obtain ⟨he2Ec', he2inc⟩ := mem_inter.mp he2; rw [q1] at he1inc he2inc
   apply hEc'_inj e₁ he1Ec' e₂ he2Ec'
   by_cases h1 : (G.ends e₁).1 = a.1 <;> by_cases h2 : (G.ends e₂).1 = a.1
   .
    simp only [if_pos h1, if_pos h2, Subtype.mk.injEq] at heq
    rw [h1, h2, heq]
   .
    simp only [if_pos h1, if_neg h2, Subtype.mk.injEq] at heq
    rw [h1, he2inc.resolve_left h2, heq, Sym2.eq_swap]
   .
    simp only [if_neg h1, if_pos h2, Subtype.mk.injEq] at heq
    rw [he1inc.resolve_left h1, h2, heq, Sym2.eq_swap]
   .
    simp only [if_neg h1, if_neg h2, Subtype.mk.injEq] at heq
    rw [he1inc.resolve_left h1, he2inc.resolve_left h2, heq]
  .
   intro x hx
   rw [Set.mem_toFinset, mem_neighborSet] at hx; obtain ⟨e, heEc', h12⟩ := hx
   have heinc : e ∈ G.q0 a.1 := by
    rw [q1]; rcases h12 with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
   refine ⟨e, mem_inter.mpr ⟨heEc', heinc⟩, ?_⟩; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . simp [h1, h2]
   .
    have hne : (G.ends e).1 ≠ a.1 := fun heq => G.loopless e (heq.trans h2.symm)
    rw [if_neg hne]; exact Subtype.ext h1
 refine ⟨b, ?_⟩; intro v hv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12
 have hvVc : v ∈ Vc := Set.mem_toFinset.mpr hv
 let av : ↥Vc := ⟨v, hvVc⟩
 have hf1Ec : f₁ ∈ Ec := hinc_sub v hvVc (mem_inter.mpr ⟨hf1Mc, hf1v⟩)
 have hf2Ec : f₂ ∈ Ec := hinc_sub v hvVc (mem_inter.mpr ⟨hf2Mc, hf2v⟩)
 have hb_of_Ec' : ∀ f ∈ Ec', f ∈ G.q0 v ->
   ∃ w : ↥Vc, Gc_sub.Adj av w /\
    s((G.ends f).1, (G.ends f).2) = s(v, w.1) /\
    b f = decide (Odd (B ∩ compU0 s(av, w)).card) := by
  intro f hfEc' hfv
  have h12Vc := (mem_filter.mp (Finset.mem_of_mem_erase hfEc')).2
  rw [q1] at hfv; rcases hfv with h1 | h2
  .
   let w : ↥Vc := ⟨(G.ends f).2, h12Vc.2⟩
   have hadj : Gc_sub.Adj av w := ⟨f, hfEc', Or.inl ⟨h1, rfl⟩⟩
   refine ⟨w, hadj, by rw [h1], ?_⟩; simp only [b, dif_pos hfEc']
   have heq : (⟨(G.ends f).1, h12Vc.1⟩ : ↥Vc) = av := Subtype.ext h1
   rw [heq]
  .
   let w : ↥Vc := ⟨(G.ends f).1, h12Vc.1⟩
   have hadj : Gc_sub.Adj av w := ⟨f, hfEc', Or.inr ⟨rfl, h2⟩⟩
   refine ⟨w, hadj, by rw [h2, Sym2.eq_swap], ?_⟩; simp only [b, dif_pos hfEc']
   have heq : (⟨(G.ends f).2, h12Vc.2⟩ : ↥Vc) = av := Subtype.ext h2
   rw [heq, Sym2.eq_swap]
 have hleaf_comp : ∀ (x w : ↥Vc), Gc_sub.Adj x w -> (Gc_sub.neighborSet x).toFinset.card = 1 ->
   ∀ y : ↥Vc, (Gc_sub.deleteEdges {s(x, w)}).Reachable x y ↔ y = x := by
  intro x w hxw hdeg1 y
  have hsing : (Gc_sub.neighborSet x).toFinset = {w} := by
   obtain ⟨z, hz⟩ := card_eq_one.mp hdeg1
   have hw : w ∈ (Gc_sub.neighborSet x).toFinset := Set.mem_toFinset.mpr hxw
   rw [hz, mem_singleton] at hw; rw [hz, hw]
  constructor
  .
   rintro ⟨p⟩
   cases p with
   | nil => rfl
   | cons hadj _ =>
    rename_i z _
    rw [deleteEdges_adj] at hadj
    have hz : z ∈ (Gc_sub.neighborSet x).toFinset := Set.mem_toFinset.mpr hadj.1
    rw [hsing, mem_singleton] at hz; subst hz; exact False.elim (hadj.2 (Set.mem_singleton _))
  . intro hy; rw [hy]
 by_cases havu : av = u₀
 ·
  have hdeg1 : (Gc_sub.neighborSet u₀).toFinset.card = 1 := by
   rw [hGc_sub_deg u₀, if_pos (Or.inl rfl)]
  have hstep_u0 : ∀ f ∈ Ec', f ∈ G.q0 v -> (b f ≠ false ↔ v ∈ B) := by
   intro f hfEc' hfv; obtain ⟨w, hadj, _, hbf⟩ := hb_of_Ec' f hfEc' hfv; rw [havu] at hadj hbf
   have hcomp_eq : compU0 s(u₀, w) = {v} := by
    ext x; simp only [compU0, mem_filter, mem_univ, true_and, mem_singleton]; constructor
    .
     rintro ⟨hxVc, hr⟩
     have := (hleaf_comp u₀ w hadj hdeg1 ⟨x, hxVc⟩).mp hr
     exact (congrArg Subtype.val this).trans (congrArg Subtype.val havu.symm)
    .
     intro hxv; rw [hxv]
     exact ⟨hvVc, by rw [show (⟨v, hvVc⟩ : ↥Vc) = u₀ from havu]⟩
   rw [hbf, hcomp_eq]
   by_cases hvB : v ∈ B
   .
    have : B ∩ {v} = {v} := by ext z; simp [hvB]
    simp [this, hvB]
   .
    have : B ∩ {v} = ∅ := by ext z; simp [hvB]
    simp [this, hvB]
  have hboth : f₁ = e₀ \/ f₂ = e₀ := by
   have he0v : e₀ ∈ Ec ∩ G.q0 v := mem_inter.mpr
    ⟨he₀, (q1 G v e₀).mpr (Or.inl (congrArg Subtype.val havu.symm))⟩
   have hsub : {f₁, f₂} ⊆ Ec ∩ G.q0 v := by
    intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl
    . exact mem_inter.mpr ⟨hf1Ec, hf1v⟩
    . exact mem_inter.mpr ⟨hf2Ec, hf2v⟩
   have heq : {f₁, f₂} = Ec ∩ G.q0 v :=
    eq_of_subset_of_card_le hsub (by rw [card_pair hf12, hdeg2 v hvVc])
   rw [<- heq, mem_insert, mem_singleton] at he0v; exact he0v.imp Eq.symm Eq.symm
  rcases hboth with hf1e0 | hf2e0
  .
   have hf2' : f₂ ∈ Ec' := mem_erase.mpr ⟨fun h => hf12 (hf1e0.trans h.symm), hf2Ec⟩
   have hbe0 : b f₁ = false := by rw [hf1e0]; dsimp only [b]; rw [dif_neg (notMem_erase e₀ Ec)]
   rw [hbe0, ne_comm]; exact hstep_u0 f₂ hf2' hf2v
  .
   have hf1' : f₁ ∈ Ec' := mem_erase.mpr ⟨fun h => hf12 (h.trans hf2e0.symm), hf1Ec⟩
   have hbe0 : b f₂ = false := by rw [hf2e0]; dsimp only [b]; rw [dif_neg (notMem_erase e₀ Ec)]
   rw [hbe0]; exact hstep_u0 f₁ hf1' hf1v
 .
  by_cases havv : av = v₀
  ·
   have hdeg1 : (Gc_sub.neighborSet v₀).toFinset.card = 1 := by
    rw [hGc_sub_deg v₀, if_pos (Or.inr rfl)]
   have hstep_v0 : ∀ f ∈ Ec', f ∈ G.q0 v -> (b f ≠ false ↔ v ∈ B) := by
    intro f hfEc' hfv; obtain ⟨w, hadj, _, hbf⟩ := hb_of_Ec' f hfEc' hfv; rw [havv] at hadj hbf
    have hcomp_eq : compU0 s(v₀, w) = Vc.erase v := by
     ext x; simp only [compU0, mem_filter, mem_univ, true_and, mem_erase]; constructor
     .
      rintro ⟨hxVc, hr⟩
      refine ⟨fun hxv => ?_, hxVc⟩
      have hxv0 : (⟨x, hxVc⟩ : ↥Vc) = v₀ := Subtype.ext (hxv.trans (congrArg Subtype.val havv))
      rw [hxv0] at hr
      have hu0_eq := (hleaf_comp v₀ w hadj hdeg1 u₀).mp hr.symm
      exact hu0v0_ne hu0_eq
     .
      rintro ⟨hxv, hxVc⟩
      refine ⟨hxVc, ?_⟩; obtain ⟨p⟩ := Gc_sub.connected_iff.mp hGc_sub_conn |>.1 u₀ ⟨x, hxVc⟩
      set q := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      refine ⟨q.transfer (Gc_sub.deleteEdges {s(v₀, w)}) fun e he => ?_⟩; rw [edgeSet_deleteEdges]; refine ⟨q.edges_subset_edgeSet he, fun hsing => ?_⟩; rw [Set.mem_singleton_iff] at hsing
      have hv0_supp : v₀ ∈ q.support := Walk.fst_mem_support_of_mem_edges q (hsing ▸ he)
      have hne_end : (⟨x, hxVc⟩ : ↥Vc) ≠ v₀ := fun h => hxv ((congrArg Subtype.val h).trans (congrArg Subtype.val havv.symm))
      have hsing_w : (Gc_sub.neighborSet v₀).toFinset = {w} := by
       obtain ⟨z, hz⟩ := card_eq_one.mp hdeg1
       have hw : w ∈ (Gc_sub.neighborSet v₀).toFinset := Set.mem_toFinset.mpr hadj
       rw [hz, mem_singleton] at hw; rw [hz, hw]
      have hpen : ∀ {a b : ↥Vc} (r : Gc_sub.Walk a b), r.IsPath -> v₀ ∈ r.support -> a ≠ v₀ -> b ≠ v₀ -> False := by
       intro a b r hr hv0 ha hb
       induction r with
       | nil => simp at hv0; exact ha hv0.symm
       | @cons a₁ a₂ b₁ h12 tail ih =>
        by_cases ha2 : a₂ = v₀
        .
         subst ha2
         cases tail with
         | nil => exact hb rfl
         | @cons _ a₃ _ h23 tail' =>
          have ha1_w : a₁ = w := by
           have : a₁ ∈ (Gc_sub.neighborSet v₀).toFinset := Set.mem_toFinset.mpr h12.symm
           rwa [hsing_w, mem_singleton] at this
          have ha3_w : a₃ = w := by
           have : a₃ ∈ (Gc_sub.neighborSet v₀).toFinset := Set.mem_toFinset.mpr h23
           rwa [hsing_w, mem_singleton] at this
          have hne13 : a₁ ≠ a₃ := fun h =>
           ((Walk.cons_isPath_iff _ _).mp hr).2 (by rw [h]; simp)
          exact hne13 (ha1_w.trans ha3_w.symm)
        .
         have hv0_tail : v₀ ∈ tail.support := by
          simp only [Walk.support_cons, List.mem_cons] at hv0; exact hv0.resolve_left ha.symm
         exact ih ((Walk.cons_isPath_iff _ _).mp hr).1 hv0_tail ha2 hb
      exact hpen q hq_path hv0_supp hu0v0_ne hne_end
    rw [hbf, hcomp_eq]
    have hBsubVc : B ⊆ Vc := fun z hz => Set.mem_toFinset.mpr (hBsub z hz)
    have hBeq : B ∩ Vc.erase v = B.erase v := by
     ext z; simp only [mem_inter, mem_erase]; exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, hBsubVc h2⟩⟩
    rw [hBeq]; rw [Nat.even_iff] at hBeven
    by_cases hvB : v ∈ B
    .
     have := Finset.card_erase_add_one hvB
     simp [hvB, Nat.odd_iff]; omega
    .
     rw [erase_eq_of_notMem hvB]
     simp [hvB, Nat.odd_iff]; omega
   have hboth : f₁ = e₀ \/ f₂ = e₀ := by
    have he0v : e₀ ∈ Ec ∩ G.q0 v := mem_inter.mpr
     ⟨he₀, (q1 G v e₀).mpr (Or.inr (congrArg Subtype.val havv.symm))⟩
    have hsub : {f₁, f₂} ⊆ Ec ∩ G.q0 v := by
     intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl
     . exact mem_inter.mpr ⟨hf1Ec, hf1v⟩
     . exact mem_inter.mpr ⟨hf2Ec, hf2v⟩
    have heq : {f₁, f₂} = Ec ∩ G.q0 v :=
     eq_of_subset_of_card_le hsub (by rw [card_pair hf12, hdeg2 v hvVc])
    rw [<- heq, mem_insert, mem_singleton] at he0v; exact he0v.imp Eq.symm Eq.symm
   rcases hboth with hf1e0 | hf2e0
   .
    have hf2' : f₂ ∈ Ec' := mem_erase.mpr ⟨fun h => hf12 (hf1e0.trans h.symm), hf2Ec⟩
    have hbe0 : b f₁ = false := by rw [hf1e0]; dsimp only [b]; rw [dif_neg (notMem_erase e₀ Ec)]
    rw [hbe0, ne_comm]; exact hstep_v0 f₂ hf2' hf2v
   .
    have hf1' : f₁ ∈ Ec' := mem_erase.mpr ⟨fun h => hf12 (h.trans hf2e0.symm), hf1Ec⟩
    have hbe0 : b f₂ = false := by rw [hf2e0]; dsimp only [b]; rw [dif_neg (notMem_erase e₀ Ec)]
    rw [hbe0]; exact hstep_v0 f₁ hf1' hf1v
  ·
   have hf1' : f₁ ∈ Ec' := mem_erase.mpr ⟨fun heq => by
    subst heq; rw [q1] at hf1v; rcases hf1v with h1 | h2
    . exact havu (Subtype.ext h1.symm)
    . exact havv (Subtype.ext h2.symm), hf1Ec⟩
   have hf2' : f₂ ∈ Ec' := mem_erase.mpr ⟨fun heq => by
    subst heq; rw [q1] at hf2v; rcases hf2v with h1 | h2
    . exact havu (Subtype.ext h1.symm)
    . exact havv (Subtype.ext h2.symm), hf2Ec⟩
   obtain ⟨w₁, hw1_adj, hw1_sym, hbf1⟩ := hb_of_Ec' f₁ hf1' hf1v; obtain ⟨w₂, hw2_adj, hw2_sym, hbf2⟩ := hb_of_Ec' f₂ hf2' hf2v
   have hw12_ne : w₁ ≠ w₂ := by
    intro heq; subst heq; exact hf12 (hEc'_inj f₁ hf1' f₂ hf2' (hw1_sym.trans hw2_sym.symm))
   have hdeg2_av : (Gc_sub.neighborSet av).toFinset = {w₁, w₂} := by
    have hcard2 : (Gc_sub.neighborSet av).toFinset.card = 2 := by
     rw [hGc_sub_deg av, if_neg (by tauto)]
    have hsub : {w₁, w₂} ⊆ (Gc_sub.neighborSet av).toFinset := by
     intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
     . exact Set.mem_toFinset.mpr hw1_adj
     . exact Set.mem_toFinset.mpr hw2_adj
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hw12_ne, hcard2])).symm
   have hdiff_by_v : ∀ (wa wb : ↥Vc),
     Gc_sub.Adj av wa -> Gc_sub.Adj av wb -> wa ≠ wb ->
     (Gc_sub.neighborSet av).toFinset = {wa, wb} ->
     (Gc_sub.deleteEdges {s(av, wa)}).Reachable u₀ wa ->
     compU0 s(av, wb) = insert v (compU0 s(av, wa)) /\ v ∉ compU0 s(av, wa) := by
    intro wa wb hwa hwb hwab hnb hr_wa
    have hnot_av : ¬ (Gc_sub.deleteEdges {s(av, wa)}).Reachable av wa := by
     have hp : (Walk.cons hwa Walk.nil).IsPath := by simp [Walk.cons_isPath_iff, hwa.ne]
     exact NWT.nwt_nr hGc_sub_tree.isAcyclic
      (Walk.cons hwa Walk.nil) hp (by simp)
    have hv_notin : v ∉ compU0 s(av, wa) := by
     intro hmem
     have hr_av : (Gc_sub.deleteEdges {s(av, wa)}).Reachable u₀ av := (mem_filter.mp hmem).2.2
     exact hnot_av (hr_av.symm.trans hr_wa)
    have hwa_u0_nb : (Gc_sub.deleteEdges {s(av, wb)}).Reachable u₀ wa := by
     obtain ⟨p⟩ := hr_wa
     set q := p.bypass
     have hq_path : q.IsPath := p.bypass_isPath
     refine ⟨q.transfer (Gc_sub.deleteEdges {s(av, wb)}) fun e he => ?_⟩; rw [edgeSet_deleteEdges]; refine ⟨edgeSet_mono (deleteEdges_le _) (q.edges_subset_edgeSet he), fun hsing => ?_⟩
     rw [Set.mem_singleton_iff] at hsing
     have hav_supp : av ∈ q.support := Walk.fst_mem_support_of_mem_edges q (hsing ▸ he)
     exact hv_notin (mem_filter.mpr ⟨mem_univ _, hvVc, ⟨q.takeUntil av hav_supp⟩⟩)
    have hwa_av_nb : (Gc_sub.deleteEdges {s(av, wb)}).Adj wa av :=
     deleteEdges_adj.mpr ⟨hwa.symm, fun hsing => by
      rw [Set.mem_singleton_iff] at hsing; rcases Sym2.eq_iff.mp hsing with ⟨h1, _⟩ | ⟨h1, _⟩
      . exact hwa.ne h1.symm
      . exact hwab h1⟩
    have hr_av_wb : (Gc_sub.deleteEdges {s(av, wb)}).Reachable u₀ av :=
     hwa_u0_nb.trans hwa_av_nb.reachable
    refine ⟨?_, hv_notin⟩; ext x; simp only [compU0, mem_insert, mem_filter, mem_univ, true_and]; constructor
    .
     rintro ⟨hxVc, hrx⟩
     by_cases hxv : x = v
     . exact Or.inl hxv
     .
      right
      refine ⟨hxVc, ?_⟩; obtain ⟨p⟩ := hrx
      set q := p.bypass
      have hq_path : q.IsPath := p.bypass_isPath
      refine ⟨q.transfer (Gc_sub.deleteEdges {s(av, wa)}) fun e he => ?_⟩; rw [edgeSet_deleteEdges]; refine ⟨edgeSet_mono (deleteEdges_le _) (q.edges_subset_edgeSet he), fun hsing => ?_⟩
      rw [Set.mem_singleton_iff] at hsing
      have hav_supp : av ∈ q.support := Walk.fst_mem_support_of_mem_edges q (hsing ▸ he)
      have hne_x : (⟨x, hxVc⟩ : ↥Vc) ≠ av := fun h => hxv (congrArg Subtype.val h)
      have hno_int : ∀ {a b : ↥Vc} (r : (Gc_sub.deleteEdges {s(av, wb)}).Walk a b),
        r.IsPath -> av ∈ r.support -> a ≠ av -> b ≠ av -> False := by
       intro a b r hr hav ha hb
       induction r with
       | nil => simp at hav; exact ha hav.symm
       | @cons a₁ a₂ b₁ h12 tail ih =>
        by_cases ha2 : a₂ = av
        .
         subst ha2
         cases tail with
         | nil => exact hb rfl
         | @cons _ a₃ _ h23 tail' =>
          have hnb1 : a₁ = wa := by
           rw [deleteEdges_adj] at h12
           have hm : a₁ ∈ (Gc_sub.neighborSet av).toFinset := Set.mem_toFinset.mpr h12.1.symm
           rw [hnb, mem_insert, mem_singleton] at hm; exact hm.resolve_right fun h => h12.2 (by rw [h, Sym2.eq_swap]; exact Set.mem_singleton _)
          have hnb3 : a₃ = wa := by
           rw [deleteEdges_adj] at h23
           have hm : a₃ ∈ (Gc_sub.neighborSet av).toFinset := Set.mem_toFinset.mpr h23.1
           rw [hnb, mem_insert, mem_singleton] at hm; exact hm.resolve_right fun h => h23.2 (by rw [h]; exact Set.mem_singleton _)
          have hne13 : a₁ ≠ a₃ := fun h =>
           ((Walk.cons_isPath_iff _ _).mp hr).2 (by rw [h]; simp)
          exact hne13 (hnb1.trans hnb3.symm)
        .
         have hav_tail : av ∈ tail.support := by
          simp only [Walk.support_cons, List.mem_cons] at hav; exact hav.resolve_left ha.symm
         exact ih ((Walk.cons_isPath_iff _ _).mp hr).1 hav_tail ha2 hb
      exact hno_int q hq_path hav_supp (Ne.symm havu) hne_x
    .
     rintro (rfl | ⟨hxVc, hrx⟩)
     . exact ⟨hvVc, hr_av_wb⟩
     .
      refine ⟨hxVc, ?_⟩
      obtain ⟨p⟩ := hrx
      set q := p.bypass
      refine ⟨q.transfer (Gc_sub.deleteEdges {s(av, wb)}) fun e he => ?_⟩; rw [edgeSet_deleteEdges]; refine ⟨edgeSet_mono (deleteEdges_le _) (q.edges_subset_edgeSet he), fun hsing => ?_⟩
      rw [Set.mem_singleton_iff] at hsing
      have hav_supp : av ∈ q.support := Walk.fst_mem_support_of_mem_edges q (hsing ▸ he)
      exact hv_notin (mem_filter.mpr ⟨mem_univ _, hvVc, ⟨q.takeUntil av hav_supp⟩⟩)
   have heither : (Gc_sub.deleteEdges {s(av, w₁)}).Reachable u₀ w₁ \/
     (Gc_sub.deleteEdges {s(av, w₂)}).Reachable u₀ w₂ := by
    have hgen : ∀ (dst : ↥Vc) (r : Gc_sub.Walk av dst), r.IsPath -> dst = u₀ ->
      (Gc_sub.deleteEdges {s(av, w₁)}).Reachable u₀ w₁ \/
      (Gc_sub.deleteEdges {s(av, w₂)}).Reachable u₀ w₂ := by
     intro dst r hr hdst
     cases r with
     | nil => exact False.elim (havu hdst)
     | @cons _ w _ hadj tail =>
      subst hdst
      have hw_mem : w ∈ (Gc_sub.neighborSet av).toFinset := Set.mem_toFinset.mpr hadj
      rw [hdeg2_av, mem_insert, mem_singleton] at hw_mem
      have hreach_w : (Gc_sub.deleteEdges {s(av, w)}).Reachable w u₀ := by
       refine ⟨tail.transfer (Gc_sub.deleteEdges {s(av, w)}) fun e he => ?_⟩; rw [edgeSet_deleteEdges]; refine ⟨tail.edges_subset_edgeSet he, fun hsing => ?_⟩; rw [Set.mem_singleton_iff] at hsing
       have hav_supp : av ∈ tail.support := Walk.fst_mem_support_of_mem_edges tail (hsing ▸ he)
       exact ((Walk.cons_isPath_iff _ _).mp hr).2 hav_supp
      rcases hw_mem with rfl | rfl
      . exact Or.inl hreach_w.symm
      . exact Or.inr hreach_w.symm
    obtain ⟨p⟩ := Gc_sub.connected_iff.mp hGc_sub_conn |>.1 av u₀; exact hgen u₀ p.bypass p.bypass_isPath rfl
   rw [hbf1, hbf2]; rcases heither with hr1 | hr2
   .
    obtain ⟨hins, hni⟩ := hdiff_by_v w₁ w₂ hw1_adj hw2_adj hw12_ne hdeg2_av hr1
    rw [hins]
    by_cases hvB : v ∈ B
    .
     have heq : B ∩ insert v (compU0 s(av, w₁)) = insert v (B ∩ compU0 s(av, w₁)) := by
      ext z; simp [mem_inter, mem_insert, hvB]
     rw [heq, card_insert_of_notMem (fun hm => hni (mem_inter.mp hm).2)]; simp [hvB, Nat.odd_iff]; omega
    .
     have heq : B ∩ insert v (compU0 s(av, w₁)) = B ∩ compU0 s(av, w₁) := by
      ext z; simp only [mem_inter, mem_insert]; exact ⟨fun ⟨hzB, h⟩ => ⟨hzB, h.resolve_left (fun heq => hvB (heq ▸ hzB))⟩,
       fun ⟨hzB, hzC⟩ => ⟨hzB, Or.inr hzC⟩⟩
     rw [heq]; simp [hvB]
   .
    have hdeg2_av' : (Gc_sub.neighborSet av).toFinset = {w₂, w₁} := by
     rw [hdeg2_av, pair_comm]
    obtain ⟨hins, hni⟩ := hdiff_by_v w₂ w₁ hw2_adj hw1_adj hw12_ne.symm hdeg2_av' hr2; rw [hins]
    by_cases hvB : v ∈ B
    .
     have heq : B ∩ insert v (compU0 s(av, w₂)) = insert v (B ∩ compU0 s(av, w₂)) := by
      ext z; simp [mem_inter, mem_insert, hvB]
     rw [heq, card_insert_of_notMem (fun hm => hni (mem_inter.mp hm).2)]; simp [hvB, Nat.odd_iff]; omega
    .
     have heq : B ∩ insert v (compU0 s(av, w₂)) = B ∩ compU0 s(av, w₂) := by
      ext z; simp only [mem_inter, mem_insert]; exact ⟨fun ⟨hzB, h⟩ => ⟨hzB, h.resolve_left (fun heq => hvB (heq ▸ hzB))⟩,
       fun ⟨hzB, hzC⟩ => ⟨hzB, Or.inr hzC⟩⟩
     rw [heq]; simp [hvB]
theorem q0t {W : Type*} [Fintype W] (F : SimpleGraph W) (hF : F.IsAcyclic)
  (want : Sym2 W -> Bool) :
  ∃ flip : W -> Bool, ∀ u v : W, F.Adj u v -> xor (flip u) (flip v) = want s(u, v) := by
 classical
 let r : W -> W := fun u => Quot.out (F.connectedComponentMk u)
 have hr : ∀ u : W, F.Reachable (r u) u := fun u =>
  ConnectedComponent.exact (Quot.out_eq (F.connectedComponentMk u))
 let pathTo : ∀ u : W, F.Walk (r u) u := fun u => (Classical.choice (hr u)).bypass
 have hpath_isPath : ∀ u : W, (pathTo u).IsPath := fun u => (Classical.choice (hr u)).bypass_isPath
 let foldXor : List (Sym2 W) -> Bool := List.foldl (fun acc s => xor acc (want s)) false
 have hfold_append : ∀ l₁ l₂ : List (Sym2 W), foldXor (l₁ ++ l₂) = xor (foldXor l₁) (foldXor l₂) := by
  have hgen : ∀ (l : List (Sym2 W)) (init : Bool),
    List.foldl (fun acc s => xor acc (want s)) init l = xor init (foldXor l) := by
   intro l
   induction l with
   | nil => intro init; cases init <;> rfl
   | cons a t ih =>
    intro init; simp only [foldXor, List.foldl_cons]; rw [ih, ih (xor false (want a))]
    cases init <;> cases want a <;> cases foldXor t <;> rfl
  intro l₁ l₂; simp only [foldXor, List.foldl_append]; exact hgen l₂ _
 let flip : W -> Bool := fun u => foldXor (pathTo u).edges
 refine ⟨flip, ?_⟩; intro u v huv
 have hreq : r u = r v := by simp only [r, ConnectedComponent.sound huv.reachable]
 let p_u : F.Walk (r v) u := hreq ▸ pathTo u
 have hpath_cast : ∀ {a b : W} (h : a = b) (p : F.Walk a u), (h ▸ p).IsPath ↔ p.IsPath := by rintro _ _ rfl _; rfl
 have hedge_cast : ∀ {a b : W} (h : a = b) (p : F.Walk a u), (h ▸ p).edges = p.edges := by rintro _ _ rfl _; rfl
 have hp_u_isPath : p_u.IsPath := (hpath_cast hreq (pathTo u)).mpr (hpath_isPath u)
 have hp_u_edges : p_u.edges = (pathTo u).edges := hedge_cast hreq (pathTo u)
 let p_ext : F.Walk (r v) v := p_u.append (Walk.cons huv Walk.nil)
 by_cases hv_on : v ∈ p_u.support
 ·
  have htake_eq : p_u.takeUntil v hv_on = pathTo v := by
   have := (hF.subsingleton_path (r v) v).elim
    ⟨p_u.takeUntil v hv_on, hp_u_isPath.takeUntil hv_on⟩ ⟨pathTo v, hpath_isPath v⟩
   exact congrArg Subtype.val this
  have hdrop_eq : p_u.dropUntil v hv_on = Walk.cons huv.symm Walk.nil := by
   have h1 : (Walk.cons huv.symm Walk.nil).IsPath := by simp [Walk.cons_isPath_iff, huv.ne.symm]
   have := (hF.subsingleton_path v u).elim
    ⟨p_u.dropUntil v hv_on, hp_u_isPath.dropUntil hv_on⟩ ⟨_, h1⟩
   exact congrArg Subtype.val this
  have hspec := Walk.take_spec p_u hv_on
  have hedges := congrArg Walk.edges hspec
  rw [Walk.edges_append, htake_eq, hdrop_eq] at hedges; simp only [Walk.edges_cons, Walk.edges_nil] at hedges
  have hfu : flip u = xor (flip v) (want s(u, v)) := by
   dsimp only [flip]; rw [<- hp_u_edges, <- hedges, hfold_append]; simp [foldXor, Sym2.eq_swap]
  rw [hfu]
  cases flip v <;> cases want s(u, v) <;> rfl
 ·
  have hext_isPath : p_ext.IsPath := by
   rw [Walk.isPath_def]
   have hsupp : p_ext.support = p_u.support ++ [v] := by
    simp [p_ext, Walk.support_append]
   rw [hsupp, List.nodup_append]; refine ⟨hp_u_isPath.support_nodup, List.nodup_singleton v, fun a ha b hb => ?_⟩; rw [List.mem_singleton.mp hb]; intro hab; exact hv_on (hab ▸ ha)
  have hext_eq : p_ext = pathTo v := by
   have := (hF.subsingleton_path (r v) v).elim ⟨p_ext, hext_isPath⟩ ⟨pathTo v, hpath_isPath v⟩
   exact congrArg Subtype.val this
  have hedges := congrArg Walk.edges hext_eq
  rw [show p_ext.edges = p_u.edges ++ [s(u, v)] by simp [p_ext, Walk.edges_append]] at hedges
  have hfv : flip v = xor (flip u) (want s(u, v)) := by
   dsimp only [flip]; rw [<- hedges, hfold_append, hp_u_edges]; simp [foldXor]
  rw [hfv]
  cases flip u <;> cases want s(u, v) <;> rfl
theorem ks {G : MG V E} (hcubic : G.qv)
  {M T : Finset E} (hM_pm : G.IsPerfectMatching M) (hTM : T ⊆ M)
  (hT_noloop : ∀ e ∈ T,
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)
  (hT_inj : Set.InjOn (fun e : E =>
   s((G.q6 Mᶜ).connectedComponentMk (G.ends e).1,
    (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)) (T : Set E))
  (hT_acyc : (G.qj M T).IsAcyclic)
  (hT_odd : ∀ c : (G.q6 Mᶜ).ConnectedComponent,
   Odd ((T : Set E) ∩ G.qx M c).ncard ↔ Odd c.supp.ncard) :
  ∃ (b : E -> Bool) (tVal : E -> Bool),
   ∀ v : V, ∀ m ∈ M, m ∈ G.q0 v ->
    ∀ f₁ f₂ : E, f₁ ∈ Mᶜ -> f₂ ∈ Mᶜ -> f₁ ∈ G.q0 v -> f₂ ∈ G.q0 v -> f₁ ≠ f₂ ->
     (m ∉ T -> b f₁ ≠ b f₂) /\
     (m ∈ T -> b f₁ = tVal m /\ b f₂ = tVal m) := by
 classical
 set Gc := G.q6 Mᶜ
 set q : V -> Gc.ConnectedComponent := Gc.connectedComponentMk
 let incT : V -> Prop := fun v => ∃ e ∈ T, e ∈ G.q0 v
 have hBc_even : ∀ c : Gc.ConnectedComponent,
   Even (c.supp.toFinset.filter fun v => ¬ incT v).card := by
  intro c
  let Ac : Finset V := c.supp.toFinset.filter fun v => incT v
  let Bc : Finset V := c.supp.toFinset.filter fun v => ¬ incT v
  have hAc_eq : Ac.card = ((T : Set E) ∩ G.qx M c).ncard := by
   rw [Set.ncard_eq_toFinset_card']
   symm
   refine card_bij
    (fun e he =>
     if (G.ends e).1 ∈ c.supp then (G.ends e).1 else (G.ends e).2)
    ?_ ?_ ?_
   .
    intro e he
    rw [Set.mem_toFinset] at he; obtain ⟨heT, hecut⟩ := he; refine mem_filter.mpr ⟨Set.mem_toFinset.mpr ?_, ?_⟩
    .
     split_ifs with h1
     . exact h1
     . rcases hecut with ⟨h1', _⟩ | ⟨_, h2'⟩; exact False.elim (h1 h1'); exact h2'
    .
     refine ⟨e, heT, (q1 G _ e).mpr ?_⟩
     split_ifs <;> simp
   .
    intro e₁ he1 e₂ he2 heq
    rw [Set.mem_toFinset] at he1 he2
    set v := if (G.ends e₁).1 ∈ c.supp then (G.ends e₁).1 else (G.ends e₁).2
    have he1v : e₁ ∈ M ∩ G.q0 v := mem_inter.mpr
     ⟨hTM he1.1, (q1 G v e₁).mpr (by dsimp [v]; split_ifs <;> simp)⟩
    have he2v : e₂ ∈ M ∩ G.q0 v := mem_inter.mpr
     ⟨hTM he2.1, (q1 G v e₂).mpr (by
      have hv2 : v = if (G.ends e₂).1 ∈ c.supp then (G.ends e₂).1 else (G.ends e₂).2 := heq
      rw [hv2]; split_ifs <;> simp)⟩
    obtain ⟨e_star, he_star⟩ := card_eq_one.mp (hM_pm v); rw [he_star, mem_singleton] at he1v he2v; exact he1v.trans he2v.symm
   .
    intro v hv
    obtain ⟨hvc, e, heT, hev⟩ := mem_filter.mp hv
    have hvc' : v ∈ c.supp := Set.mem_toFinset.mp hvc
    have hne_comp := hT_noloop e heT
    have hecut : e ∈ G.qx M c := by
     rw [q1] at hev; simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]
     have hvq : q v = c := (ConnectedComponent.mem_supp_iff _ _).mp hvc'
     rcases hev with h1 | h2
     . exact Or.inl ⟨h1.symm ▸ hvq, fun h2 => hne_comp ((h1.symm ▸ hvq).trans h2.symm)⟩
     . exact Or.inr ⟨fun h1 => hne_comp (h1.trans (h2.symm ▸ hvq).symm), h2.symm ▸ hvq⟩
    refine ⟨e, Set.mem_toFinset.mpr ⟨heT, hecut⟩, ?_⟩; rw [q1] at hev; rcases hev with h1 | h2
    . rw [if_pos (h1.symm ▸ hvc'), h1]
    .
     have hnot1 : (G.ends e).1 ∉ c.supp := by
      intro h1
      have hq1 : q (G.ends e).1 = c := (ConnectedComponent.mem_supp_iff _ _).mp h1
      have hq2 : q (G.ends e).2 = c := (ConnectedComponent.mem_supp_iff _ _).mp (h2.symm ▸ hvc')
      exact hne_comp (hq1.trans hq2.symm)
     rw [if_neg hnot1, h2]
  have hsplit : Ac.card + Bc.card = c.supp.ncard := by
   rw [Set.ncard_eq_toFinset_card']; exact card_filter_add_card_filter_not _
  have hodd := hT_odd c
  rw [<- hAc_eq] at hodd; change Even Bc.card; rw [Nat.even_iff]; simp only [Nat.odd_iff] at hodd; omega
 have hcyc_ex : ∀ c : Gc.ConnectedComponent,
   ∃ bc : E -> Bool, ∀ v : V, v ∈ c.supp ->
    ∀ f₁ f₂ : E, f₁ ∈ Mᶜ -> f₂ ∈ Mᶜ -> f₁ ∈ G.q0 v -> f₂ ∈ G.q0 v -> f₁ ≠ f₂ ->
     (bc f₁ ≠ bc f₂ ↔ ¬ incT v) := by
  intro c; obtain ⟨bc, hbc⟩ := q12 hcubic hM_pm c
   (c.supp.toFinset.filter fun v => ¬ incT v)
   (fun v hv => Set.mem_toFinset.mp (mem_filter.mp hv).1)
   (hBc_even c)
  refine ⟨bc, fun v hv f₁ f₂ h1 h2 h3 h4 h5 => ?_⟩; rw [hbc v hv f₁ f₂ h1 h2 h3 h4 h5]; simp [Set.mem_toFinset.mpr hv]
 choose bc hbc using hcyc_ex
 let b₀ : E -> Bool := fun f => bc (q (G.ends f).1) f
 have hb₀_cycle : ∀ (v : V) (f : E), f ∈ Mᶜ -> f ∈ G.q0 v -> b₀ f = bc (q v) f := by
  intro v f hfMc hfv
  have hq_eq : q (G.ends f).1 = q v := by
   rw [q1] at hfv; rcases hfv with h1 | h2
   . rw [h1]
   . exact ConnectedComponent.sound (Adj.reachable ⟨f, hfMc, Or.inl ⟨rfl, h2⟩⟩)
  simp only [b₀, hq_eq]
 have hrep_ex : ∀ v : V, ∃ f : E, f ∈ Mᶜ /\ f ∈ G.q0 v := by
  intro v
  have hdisj : Disjoint (M ∩ G.q0 v) (Mᶜ ∩ G.q0 v) :=
   disjoint_compl_right.mono inter_subset_left inter_subset_left
  have hunion : (M ∩ G.q0 v) ∪ (Mᶜ ∩ G.q0 v) = G.q0 v := by
   rw [<- union_inter_distrib_right, union_compl, univ_inter]
  have hc := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, hM_pm v, hcubic v] at hc
  have hpos : 0 < (Mᶜ ∩ G.q0 v).card := by omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos; exact ⟨f, mem_inter.mp hf⟩
 let localBit : V -> Bool := fun v => b₀ (Classical.choose (hrep_ex v))
 have hlocal_const : ∀ v : V, incT v -> ∀ f : E, f ∈ Mᶜ -> f ∈ G.q0 v -> b₀ f = localBit v := by
  intro v hvT f hfMc hfv
  set f₀ := Classical.choose (hrep_ex v)
  obtain ⟨hf0Mc, hf0v⟩ := Classical.choose_spec (hrep_ex v)
  by_cases hff0 : f = f₀
  . rw [hff0]
  .
   have hiff := hbc (q v) v ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) f f₀ hfMc hf0Mc hfv hf0v hff0
   rw [<- hb₀_cycle v f hfMc hfv, <- hb₀_cycle v f₀ hf0Mc hf0v] at hiff
   by_contra hne
   exact (hiff.mp hne) hvT
 let want : Sym2 Gc.ConnectedComponent -> Bool := fun s =>
  if h : ∃ e ∈ T, s(q (G.ends e).1, q (G.ends e).2) = s then
   let e := Classical.choose h
   xor (localBit (G.ends e).1) (localBit (G.ends e).2)
  else false
 have hwant_spec : ∀ e ∈ T,
   want s(q (G.ends e).1, q (G.ends e).2) = xor (localBit (G.ends e).1) (localBit (G.ends e).2) := by
  intro e heT
  have hex : ∃ e' ∈ T, s(q (G.ends e').1, q (G.ends e').2) = s(q (G.ends e).1, q (G.ends e).2) :=
   ⟨e, heT, rfl⟩
  simp only [want, dif_pos hex]; obtain ⟨he'T, he'sym⟩ := Classical.choose_spec hex
  have heq : Classical.choose hex = e := hT_inj he'T heT he'sym
  rw [heq]
 obtain ⟨flip, hflip⟩ := q0t (G.qj M T) hT_acyc want
 let b : E -> Bool := fun f => xor (flip (q (G.ends f).1)) (b₀ f)
 let tVal : E -> Bool := fun e => xor (flip (q (G.ends e).1)) (localBit (G.ends e).1)
 have hb_at_v : ∀ (v : V) (f : E), f ∈ Mᶜ -> f ∈ G.q0 v ->
   b f = xor (flip (q v)) (b₀ f) := by
  intro v f hfMc hfv
  have hq_eq : q (G.ends f).1 = q v := by
   rw [q1] at hfv; rcases hfv with h1 | h2
   . rw [h1]
   . exact ConnectedComponent.sound (Adj.reachable ⟨f, hfMc, Or.inl ⟨rfl, h2⟩⟩)
  simp only [b, hq_eq]
 refine ⟨b, tVal, ?_⟩; intro v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12; rw [hb_at_v v f₁ hf1Mc hf1v, hb_at_v v f₂ hf2Mc hf2v]; constructor
 .
  intro hmNotT
  have hvNotT : ¬ incT v := by
   rintro ⟨e, heT, hev⟩
   have hevM : e ∈ M ∩ G.q0 v := mem_inter.mpr ⟨hTM heT, hev⟩
   have hmvM : m ∈ M ∩ G.q0 v := mem_inter.mpr ⟨hmM, hmv⟩
   obtain ⟨e_star, he_star⟩ := card_eq_one.mp (hM_pm v); rw [he_star, mem_singleton] at hevM hmvM; exact hmNotT (hmvM.trans hevM.symm ▸ heT)
  have hne0 : b₀ f₁ ≠ b₀ f₂ := by
   have hiff := hbc (q v) v ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12
   rw [<- hb₀_cycle v f₁ hf1Mc hf1v, <- hb₀_cycle v f₂ hf2Mc hf2v] at hiff; exact hiff.mpr hvNotT
  cases flip (q v) <;> cases h1 : b₀ f₁ <;> cases h2 : b₀ f₂ <;> simp_all
 .
  intro hmT
  have hvT : incT v := ⟨m, hmT, hmv⟩
  rw [hlocal_const v hvT f₁ hf1Mc hf1v, hlocal_const v hvT f₂ hf2Mc hf2v, and_self]; rw [q1] at hmv; rcases hmv with h1 | h2
  . simp only [tVal, h1]
  .
   have hadj : (G.qj M T).Adj (q (G.ends m).1) (q (G.ends m).2) :=
    ⟨hT_noloop m hmT, m, hmT, Or.inl ⟨rfl, rfl⟩⟩
   have hpot := hflip _ _ hadj
   rw [hwant_spec m hmT] at hpot; rw [<- h2]; dsimp only [tVal]
   generalize flip (q (G.ends m).1) = a1 at hpot ⊢
   generalize flip (q (G.ends m).2) = a2 at hpot ⊢
   generalize localBit (G.ends m).1 = l1 at hpot ⊢
   generalize localBit (G.ends m).2 = l2 at hpot ⊢
   cases a1 <;> cases a2 <;> cases l1 <;> cases l2 <;> simp_all
private lemma qk {a b : Bool} (h : a ≠ b) : b = !a := by
 cases a <;> cases b <;> simp_all
theorem ko (t : Fin 13) :
  ∀ B ∈ b13, B.image (. + t) ∈ b13 := by
 intro B hB; simp only [b13, mem_union, mem_image, mem_univ, true_and] at hB ⊢; rcases hB with ⟨s, rfl⟩ | ⟨s, rfl⟩
 .
  left
  refine ⟨s + t, ?_⟩; ext x; simp only [mem_image, mem_insert, mem_singleton]; constructor
  .
   rintro (rfl | rfl | rfl)
   . exact ⟨s, Or.inl rfl, rfl⟩
   . exact ⟨s + 1, Or.inr (Or.inl rfl), add_right_comm s 1 t⟩
   . exact ⟨s + 4, Or.inr (Or.inr rfl), add_right_comm s 4 t⟩
  .
   rintro ⟨y, rfl | rfl | rfl, rfl⟩
   . exact Or.inl rfl
   . exact Or.inr (Or.inl (add_right_comm s 1 t))
   . exact Or.inr (Or.inr (add_right_comm s 4 t))
 .
  right
  refine ⟨s + t, ?_⟩; ext x; simp only [mem_image, mem_insert, mem_singleton]; constructor
  .
   rintro (rfl | rfl | rfl)
   . exact ⟨s, Or.inl rfl, rfl⟩
   . exact ⟨s + 2, Or.inr (Or.inl rfl), add_right_comm s 2 t⟩
   . exact ⟨s + 7, Or.inr (Or.inr rfl), add_right_comm s 7 t⟩
  .
   rintro ⟨y, rfl | rfl | rfl, rfl⟩
   . exact Or.inl rfl
   . exact Or.inr (Or.inl (add_right_comm s 2 t))
   . exact Or.inr (Or.inr (add_right_comm s 7 t))
omit [Fintype V] [DecidableEq E] in
theorem qw.translate {G : MG V E} {color : E -> Fin 13}
  (hcol : G.qw color) (t : Fin 13) :
  G.qw (fun e => color e + t) := by
 intro v
 have h1 : (G.q0 v).image (fun e => color e + t) =
   ((G.q0 v).image color).image (. + t) := by
  rw [Finset.image_image]; rfl
 rw [h1]; exact ko t _ (hcol v)
def q0n : Finset (Finset (Fin 13)) :=
 {{0, 1, 4}, {0, 2, 7}, {1, 2, 5}, {4, 7, 3}, {2, 4, 9}, {1, 7, 9}}
def q7 (G : MG V E) : Prop :=
 ∀ U : Finset V, U.Nonempty -> Uᶜ.Nonempty -> 2 ≤ (G.q2 U).card
omit [Fintype V] [DecidableEq E] in
lemma q5 (G : MG V E) (U : Finset V) (e : E) :
  e ∈ G.q4 U ↔ (G.ends e).1 ∈ U /\ (G.ends e).2 ∈ U := by
 simp [q4]
def q8 (G : MG V E) (U : Finset V) (e : E) : V :=
 if (G.ends e).1 ∈ U then (G.ends e).1 else (G.ends e).2
omit [Fintype V] [DecidableEq E] in
lemma k3 {G : MG V E} {U : Finset V} {e : E} (he : e ∈ G.q2 U) :
  G.q8 U e ∈ U := by
 rw [q3] at he; unfold q8; rcases he with ⟨h1, _⟩ | ⟨h1, h2⟩
 . rwa [if_pos h1]
 . rwa [if_neg h1]
omit [Fintype V] [DecidableEq E] in
lemma q9 {G : MG V E} {U : Finset V} {e : E} {v : V}
  (he : e ∈ G.q2 U) (hv : v ∈ U) :
  e ∈ G.q0 v ↔ v = G.q8 U e := by
 rw [q3] at he; rw [q1]; unfold q8; rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
 .
  rw [if_pos h1]
  constructor
  .
   rintro (rfl | rfl)
   . rfl
   . exact False.elim (h2 hv)
  . rintro rfl; exact Or.inl rfl
 .
  rw [if_neg h1]
  constructor
  .
   rintro (rfl | rfl)
   . exact False.elim (h1 hv)
   . rfl
  . rintro rfl; exact Or.inr rfl
omit [Fintype V] [DecidableEq E] in
lemma qi {G : MG V E} {U : Finset V} {e : E} (he : e ∈ G.q2 U) :
  e ∈ G.q0 (G.q8 U e) :=
 (q9 he (k3 he)).mpr rfl
lemma zj {G : MG V E}
  (hcubic : G.qv) (h2ec : G.q7)
  {U : Finset V} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty)
  {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hcut : G.q2 U = {e₁, e₂}) :
  2 ≤ U.card /\ G.q8 U e₁ ≠ G.q8 U e₂ := by
 have hU_ge2 : 2 ≤ U.card := by
  by_contra hlt
  have h1 : U.card = 1 := by
   have hpos : 0 < U.card := Finset.card_pos.mpr hU
   omega
  obtain ⟨v, rfl⟩ := card_eq_one.mp h1
  have hcs := G.zd v
  rw [hcut] at hcs
  have hc := congrArg Finset.card hcs
  rw [card_pair hne, hcubic v] at hc; omega
 refine ⟨hU_ge2, ?_⟩; intro heq
 set u : V := G.q8 U e₁
 have he1_cut : e₁ ∈ G.q2 U := hcut ▸ mem_insert_self e₁ {e₂}
 have he2_cut : e₂ ∈ G.q2 U := hcut ▸ mem_insert_of_mem (mem_singleton_self e₂)
 have huU : u ∈ U := k3 he1_cut
 have he1_inc : e₁ ∈ G.q0 u := qi he1_cut
 have he2_inc : e₂ ∈ G.q0 u := by
  rw [heq]; exact qi he2_cut
 set U' : Finset V := U.erase u
 have hU'_ne : U'.Nonempty := by
  rw [nonempty_iff_ne_empty]; intro hemp
  have hc : U'.card = U.card - 1 := card_erase_of_mem huU
  rw [hemp, Finset.card_empty] at hc; omega
 have hU'c_ne : U'ᶜ.Nonempty := ⟨u, mem_compl.mpr (notMem_erase u U)⟩
 have hcut'_ge2 : 2 ≤ (G.q2 U').card := h2ec U' hU'_ne hU'c_ne
 have hcut'_sub : G.q2 U' ⊆ ((G.q0 u).erase e₁).erase e₂ := by
  intro e he
  have he1_ne : e ≠ e₁ := by
   intro h; rw [h] at he; rw [q3] at he he1_cut; rcases he1_cut with ⟨h1U, h2nU⟩ | ⟨h1nU, h2U⟩
   .
    have h1u : (G.ends e₁).1 = u := by unfold u q8; rw [if_pos h1U]
    have h1nU' : (G.ends e₁).1 ∉ U' := by rw [h1u]; exact notMem_erase u U
    have h2nU' : (G.ends e₁).2 ∉ U' := fun hm => h2nU (Finset.mem_of_mem_erase hm)
    tauto
   .
    have h2u : (G.ends e₁).2 = u := by unfold u q8; rw [if_neg h1nU]
    have h1nU' : (G.ends e₁).1 ∉ U' := fun hm => h1nU (Finset.mem_of_mem_erase hm)
    have h2nU' : (G.ends e₁).2 ∉ U' := by rw [h2u]; exact notMem_erase u U
    tauto
  have he2_ne : e ≠ e₂ := by
   intro h; rw [h] at he; rw [q3] at he he2_cut; rcases he2_cut with ⟨h1U, h2nU⟩ | ⟨h1nU, h2U⟩
   .
    have h1u : (G.ends e₂).1 = u := by
     have : G.q8 U e₂ = (G.ends e₂).1 := by unfold q8; rw [if_pos h1U]
     exact this.symm.trans heq.symm
    have h1nU' : (G.ends e₂).1 ∉ U' := by rw [h1u]; exact notMem_erase u U
    have h2nU' : (G.ends e₂).2 ∉ U' := fun hm => h2nU (Finset.mem_of_mem_erase hm)
    tauto
   .
    have h2u : (G.ends e₂).2 = u := by
     have : G.q8 U e₂ = (G.ends e₂).2 := by unfold q8; rw [if_neg h1nU]
     exact this.symm.trans heq.symm
    have h1nU' : (G.ends e₂).1 ∉ U' := fun hm => h1nU (Finset.mem_of_mem_erase hm)
    have h2nU' : (G.ends e₂).2 ∉ U' := by rw [h2u]; exact notMem_erase u U
    tauto
  refine mem_erase.mpr ⟨he2_ne, mem_erase.mpr ⟨he1_ne, ?_⟩⟩
  by_contra hnotinc
  rw [q1] at hnotinc; push Not at hnotinc; rw [q3] at he
  have heU : e ∈ G.q2 U := by
   rw [q3]; rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . refine Or.inl ⟨Finset.mem_of_mem_erase h1, fun hm => h2 (mem_erase.mpr ⟨hnotinc.2, hm⟩)⟩
   . refine Or.inr ⟨fun hm => h1 (mem_erase.mpr ⟨hnotinc.1, hm⟩), Finset.mem_of_mem_erase h2⟩
  rw [hcut, mem_insert, mem_singleton] at heU; rcases heU with rfl | rfl
  . exact he1_ne rfl
  . exact he2_ne rfl
 have hle1 : (G.q2 U').card ≤ 1 := by
  have hsub := card_le_card hcut'_sub
  have h2in : e₂ ∈ (G.q0 u).erase e₁ := mem_erase.mpr ⟨hne.symm, he2_inc⟩
  have hc2 := card_erase_of_mem h2in
  have hc1 := card_erase_of_mem he1_inc
  rw [hcubic u] at hc1; omega
 omega
theorem z6 {G : MG V E}
  (hcubic : G.qv) (h2ec : G.q7)
  {U : Finset V} (hU : U.Nonempty) (hUc : Uᶜ.Nonempty)
  {e₁ e₂ : E} (hne : e₁ ≠ e₂) (hcut : G.q2 U = {e₁, e₂}) :
  2 ≤ U.card /\ 2 ≤ Uᶜ.card /\
  G.q8 U e₁ ≠ G.q8 U e₂ /\
  G.q8 Uᶜ e₁ ≠ G.q8 Uᶜ e₂ := by
 obtain ⟨hU2, hUdisj⟩ := zj hcubic h2ec hU hUc hne hcut
 have hcutc : G.q2 Uᶜ = {e₁, e₂} := (G.qc U).trans hcut
 have hUcc : (Uᶜ)ᶜ.Nonempty := by rwa [compl_compl]
 obtain ⟨hUc2, hUcdisj⟩ := zj hcubic h2ec hUc hUcc hne hcutc; exact ⟨hU2, hUc2, hUdisj, hUcdisj⟩
def ka (G : MG V E) (U : Finset V) (e₁ e₂ : E)
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisj : G.q8 U e₁ ≠ G.q8 U e₂) :
  MG ↥U (Option ↥(G.q4 U)) where
 ends := fun
  | none => (⟨G.q8 U e₁, k3 he₁⟩, ⟨G.q8 U e₂, k3 he₂⟩)
  | some e =>
    (⟨(G.ends e.1).1, ((q5 G U e.1).mp e.2).1⟩,
     ⟨(G.ends e.1).2, ((q5 G U e.1).mp e.2).2⟩)
 loopless := fun
  | none => fun h => hdisj (congrArg Subtype.val h)
  | some e => fun h => G.loopless e.1 (congrArg Subtype.val h)
theorem zb {U : Finset V} (hUc : Uᶜ.Nonempty) :
  Fintype.card ↥U < Fintype.card V := by
 rw [Fintype.card_coe]
 have hadd : U.card + Uᶜ.card = Fintype.card V := Finset.card_add_card_compl U
 have hpos : 0 < Uᶜ.card := Finset.card_pos.mpr hUc
 omega
omit [Fintype V] in
theorem q07 {G : MG V E}
  (hcubic : G.qv) {U : Finset V} {e₁ e₂ : E}
  (hcut : G.q2 U = {e₁, e₂})
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisj : G.q8 U e₁ ≠ G.q8 U e₂) :
  (G.ka U e₁ e₂ he₁ he₂ hdisj).qv := by
 set G_L := G.ka U e₁ e₂ he₁ he₂ hdisj
 intro u; rw [<- hcubic u.1]
 by_cases hu1 : u.1 = G.q8 U e₁
 ·
  refine card_bij
   (fun oe _ => match oe with | none => e₁ | some e => e.1) ?_ ?_ ?_
  .
   intro oe hoe
   cases oe with
   | none =>
    rw [hu1]; exact qi he₁
   | some e =>
    rw [q1] at hoe ⊢; rcases hoe with h1 | h2
    . exact Or.inl (congrArg Subtype.val h1)
    . exact Or.inr (congrArg Subtype.val h2)
  .
   intro oe₁ hoe₁ oe₂ hoe₂ heq
   cases oe₁ with
   | none =>
    cases oe₂ with
    | none => rfl
    | some e =>
     exfalso; dsimp only at heq
     have he1_int : e₁ ∈ G.q4 U := heq ▸ e.2
     rw [q5] at he1_int; rw [q3] at he₁
     tauto
   | some e =>
    cases oe₂ with
    | none =>
     exfalso; dsimp only at heq
     have he1_int : e₁ ∈ G.q4 U := heq.symm ▸ e.2
     rw [q5] at he1_int; rw [q3] at he₁
     tauto
    | some e' =>
     dsimp only at heq; exact congrArg some (Subtype.ext heq)
  .
   intro e he
   by_cases h1 : e = e₁
   .
    subst h1
    refine ⟨none, ?_, rfl⟩; rw [q1]; exact Or.inl (Subtype.ext hu1.symm)
   .
    have hnotcut : e ∉ G.q2 U := by
     intro hc; rw [hcut, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
     . exact h1 rfl
     .
      have := (q9 he₂ u.2).mp he
      exact hdisj (hu1.symm.trans this)
    have hint : e ∈ G.q4 U := by
     rw [q5]; rw [q3] at hnotcut; rw [q1] at he; rcases he with ha | hb
     . exact ⟨ha.symm ▸ u.2, by by_contra hn; exact hnotcut (Or.inl ⟨ha.symm ▸ u.2, hn⟩)⟩
     . exact ⟨by by_contra hn; exact hnotcut (Or.inr ⟨hn, hb.symm ▸ u.2⟩), hb.symm ▸ u.2⟩
    refine ⟨some ⟨e, hint⟩, ?_, rfl⟩; rw [q1] at he ⊢; rcases he with ha | hb
    . exact Or.inl (Subtype.ext ha)
    . exact Or.inr (Subtype.ext hb)
 .
  by_cases hu2 : u.1 = G.q8 U e₂
  ·
   refine card_bij
    (fun oe _ => match oe with | none => e₂ | some e => e.1) ?_ ?_ ?_
   .
    intro oe hoe
    cases oe with
    | none =>
     rw [hu2]; exact qi he₂
    | some e =>
     rw [q1] at hoe ⊢; rcases hoe with h1 | h2
     . exact Or.inl (congrArg Subtype.val h1)
     . exact Or.inr (congrArg Subtype.val h2)
   .
    intro oe₁ hoe₁ oe₂ hoe₂ heq
    cases oe₁ with
    | none =>
     cases oe₂ with
     | none => rfl
     | some e =>
      exfalso; dsimp only at heq
      have he2_int : e₂ ∈ G.q4 U := heq ▸ e.2
      rw [q5] at he2_int; rw [q3] at he₂; tauto
    | some e =>
     cases oe₂ with
     | none =>
      exfalso; dsimp only at heq
      have he2_int : e₂ ∈ G.q4 U := heq.symm ▸ e.2
      rw [q5] at he2_int; rw [q3] at he₂; tauto
     | some e' =>
      dsimp only at heq; exact congrArg some (Subtype.ext heq)
   .
    intro e he
    by_cases h2 : e = e₂
    .
     subst h2
     refine ⟨none, ?_, rfl⟩; rw [q1]; exact Or.inr (Subtype.ext hu2.symm)
    .
     have hnotcut : e ∉ G.q2 U := by
      intro hc; rw [hcut, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
      . exact hu1 ((q9 he₁ u.2).mp he)
      . exact h2 rfl
     have hint : e ∈ G.q4 U := by
      rw [q5]; rw [q3] at hnotcut; rw [q1] at he; rcases he with ha | hb
      . exact ⟨ha.symm ▸ u.2, by by_contra hn; exact hnotcut (Or.inl ⟨ha.symm ▸ u.2, hn⟩)⟩
      . exact ⟨by by_contra hn; exact hnotcut (Or.inr ⟨hn, hb.symm ▸ u.2⟩), hb.symm ▸ u.2⟩
     refine ⟨some ⟨e, hint⟩, ?_, rfl⟩; rw [q1] at he ⊢; rcases he with ha | hb
     . exact Or.inl (Subtype.ext ha)
     . exact Or.inr (Subtype.ext hb)
  ·
   refine card_bij
    (fun oe _ => match oe with | none => e₁ | some e => e.1) ?_ ?_ ?_
   .
    intro oe hoe
    cases oe with
    | none =>
     exfalso; rw [q1] at hoe; rcases hoe with h1 | h2
     . exact hu1 (congrArg Subtype.val h1.symm)
     . exact hu2 (congrArg Subtype.val h2.symm)
    | some e =>
     rw [q1] at hoe ⊢; rcases hoe with h1 | h2
     . exact Or.inl (congrArg Subtype.val h1)
     . exact Or.inr (congrArg Subtype.val h2)
   .
    intro oe₁ hoe₁ oe₂ hoe₂ heq
    cases oe₁ with
    | none =>
     exfalso; rw [q1] at hoe₁; rcases hoe₁ with h1 | h2
     . exact hu1 (congrArg Subtype.val h1.symm)
     . exact hu2 (congrArg Subtype.val h2.symm)
    | some e =>
     cases oe₂ with
     | none =>
      exfalso; rw [q1] at hoe₂; rcases hoe₂ with h1 | h2
      . exact hu1 (congrArg Subtype.val h1.symm)
      . exact hu2 (congrArg Subtype.val h2.symm)
     | some e' =>
      dsimp only at heq; exact congrArg some (Subtype.ext heq)
   .
    intro e he
    have hnotcut : e ∉ G.q2 U := by
     intro hc; rw [hcut, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
     . exact hu1 ((q9 he₁ u.2).mp he)
     . exact hu2 ((q9 he₂ u.2).mp he)
    have hint : e ∈ G.q4 U := by
     rw [q5]; rw [q3] at hnotcut; rw [q1] at he; rcases he with ha | hb
     . exact ⟨ha.symm ▸ u.2, by by_contra hn; exact hnotcut (Or.inl ⟨ha.symm ▸ u.2, hn⟩)⟩
     . exact ⟨by by_contra hn; exact hnotcut (Or.inr ⟨hn, hb.symm ▸ u.2⟩), hb.symm ▸ u.2⟩
    refine ⟨some ⟨e, hint⟩, ?_, rfl⟩; rw [q1] at he ⊢; rcases he with ha | hb
    . exact Or.inl (Subtype.ext ha)
    . exact Or.inr (Subtype.ext hb)
theorem zq {G : MG V E}
  (h2ec : G.q7) {U : Finset V} (hUc : Uᶜ.Nonempty)
  {e₁ e₂ : E} (hcut : G.q2 U = {e₁, e₂})
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisj : G.q8 U e₁ ≠ G.q8 U e₂) :
  (G.ka U e₁ e₂ he₁ he₂ hdisj).q7 := by
 set G_L := G.ka U e₁ e₂ he₁ he₂ hdisj
 let u₁ : ↥U := ⟨G.q8 U e₁, k3 he₁⟩
 let u₂ : ↥U := ⟨G.q8 U e₂, k3 he₂⟩
 have hmain : ∀ A : Finset ↥U, A.Nonempty -> Aᶜ.Nonempty -> u₂ ∉ A ->
   2 ≤ (G_L.q2 A).card := by
  intro A hA hAc hu2nA
  let A_V : Finset V := A.map ⟨Subtype.val, Subtype.val_injective⟩
  have hAV_mem : ∀ x : V, x ∈ A_V ↔ ∃ hx : x ∈ U, (⟨x, hx⟩ : ↥U) ∈ A := by
   intro x; simp only [A_V, mem_map, Function.Embedding.coeFn_mk]; exact ⟨fun ⟨⟨a, ha'⟩, ha, hax⟩ => by dsimp only at hax; subst hax; exact ⟨ha', ha⟩,
       fun ⟨hx, ha⟩ => ⟨⟨x, hx⟩, ha, rfl⟩⟩
  have hAV_sub : A_V ⊆ U := fun x hx => ((hAV_mem x).mp hx).1
  have hAV_ne : A_V.Nonempty := by
   obtain ⟨a, ha⟩ := hA; exact ⟨a.1, (hAV_mem a.1).mpr ⟨a.2, ha⟩⟩
  have hAVc_ne : A_Vᶜ.Nonempty := by
   obtain ⟨w, hw⟩ := hUc; exact ⟨w, mem_compl.mpr fun hm => (mem_compl.mp hw) (hAV_sub hm)⟩
  have hGge2 : 2 ≤ (G.q2 A_V).card := h2ec A_V hAV_ne hAVc_ne
  have hcard_eq : (G_L.q2 A).card = (G.q2 A_V).card := by
   refine card_bij
    (fun oe _ => match oe with | none => e₁ | some e => e.1) ?_ ?_ ?_
   .
    intro oe hoe
    cases oe with
    | none =>
     rw [q3] at hoe
     have hu1A : u₁ ∈ A := by
      rcases hoe with ⟨h1, _⟩ | ⟨_, h2⟩
      . exact h1
      . exact False.elim (hu2nA h2)
     rw [q3] at he₁ ⊢; rcases he₁ with ⟨h1U, h2nU⟩ | ⟨h1nU, h2U⟩
     .
      refine Or.inl ⟨(hAV_mem _).mpr ⟨h1U, ?_⟩, fun hm => h2nU (hAV_sub hm)⟩
      have : (⟨(G.ends e₁).1, h1U⟩ : ↥U) = u₁ :=
       Subtype.ext (show (G.ends e₁).1 = G.q8 U e₁ by unfold q8; rw [if_pos h1U])
      rwa [this]
     .
      refine Or.inr ⟨fun hm => h1nU (hAV_sub hm), (hAV_mem _).mpr ⟨h2U, ?_⟩⟩
      have : (⟨(G.ends e₁).2, h2U⟩ : ↥U) = u₁ :=
       Subtype.ext (show (G.ends e₁).2 = G.q8 U e₁ by unfold q8; rw [if_neg h1nU])
      rwa [this]
    | some e =>
     rw [q3] at hoe ⊢; rcases hoe with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . refine Or.inl ⟨(hAV_mem _).mpr ⟨_, h1⟩, fun hm => h2 ((hAV_mem _).mp hm).2⟩
     . refine Or.inr ⟨fun hm => h1 ((hAV_mem _).mp hm).2, (hAV_mem _).mpr ⟨_, h2⟩⟩
   .
    intro oe₁ hoe₁ oe₂ hoe₂ heq
    cases oe₁ with
    | none =>
     cases oe₂ with
     | none => rfl
     | some e =>
      exfalso; dsimp only at heq
      have h1 : e₁ ∈ G.q4 U := heq ▸ e.2
      rw [q5] at h1; rw [q3] at he₁; tauto
    | some e =>
     cases oe₂ with
     | none =>
      exfalso; dsimp only at heq
      have h1 : e₁ ∈ G.q4 U := heq.symm ▸ e.2
      rw [q5] at h1; rw [q3] at he₁; tauto
     | some e' =>
      dsimp only at heq; exact congrArg some (Subtype.ext heq)
   .
    intro e he
    by_cases heU : e ∈ G.q2 U
    .
     rw [hcut, mem_insert, mem_singleton] at heU
     rcases heU with heq1 | heq2
     ·
      rw [heq1] at he ⊢
      have hu1A : u₁ ∈ A := by
       rw [q3] at he he₁; rcases he₁ with ⟨h1U, h2nU⟩ | ⟨h1nU, h2U⟩
       .
        have h1AV : (G.ends e₁).1 ∈ A_V := by
         rcases he with ⟨ha, _⟩ | ⟨_, hb⟩
         . exact ha
         . exact False.elim (h2nU (hAV_sub hb))
        have : (⟨(G.ends e₁).1, h1U⟩ : ↥U) = u₁ :=
         Subtype.ext (show (G.ends e₁).1 = G.q8 U e₁ by unfold q8; rw [if_pos h1U])
        rw [<- this]; exact ((hAV_mem _).mp h1AV).2
       .
        have h2AV : (G.ends e₁).2 ∈ A_V := by
         rcases he with ⟨ha, _⟩ | ⟨_, hb⟩
         . exact False.elim (h1nU (hAV_sub ha))
         . exact hb
        have : (⟨(G.ends e₁).2, h2U⟩ : ↥U) = u₁ :=
         Subtype.ext (show (G.ends e₁).2 = G.q8 U e₁ by unfold q8; rw [if_neg h1nU])
        rw [<- this]; exact ((hAV_mem _).mp h2AV).2
      refine ⟨none, ?_, rfl⟩; rw [q3]; exact Or.inl ⟨hu1A, hu2nA⟩
     ·
      exfalso; rw [heq2] at he; rw [q3] at he he₂; rcases he₂ with ⟨h1U, h2nU⟩ | ⟨h1nU, h2U⟩
      .
       rcases he with ⟨ha, _⟩ | ⟨_, hb⟩
       .
        have : (⟨(G.ends e₂).1, h1U⟩ : ↥U) = u₂ :=
         Subtype.ext (show (G.ends e₂).1 = G.q8 U e₂ by unfold q8; rw [if_pos h1U])
        exact hu2nA (this ▸ ((hAV_mem _).mp ha).2)
       . exact h2nU (hAV_sub hb)
      .
       rcases he with ⟨ha, _⟩ | ⟨_, hb⟩
       . exact h1nU (hAV_sub ha)
       .
        have : (⟨(G.ends e₂).2, h2U⟩ : ↥U) = u₂ :=
         Subtype.ext (show (G.ends e₂).2 = G.q8 U e₂ by unfold q8; rw [if_neg h1nU])
        exact hu2nA (this ▸ ((hAV_mem _).mp hb).2)
    ·
     have hint : e ∈ G.q4 U := by
      rw [q5]; rw [q3] at he heU; rcases he with ⟨h1AV, _⟩ | ⟨_, h2AV⟩
      . exact ⟨hAV_sub h1AV, by by_contra hn; exact heU (Or.inl ⟨hAV_sub h1AV, hn⟩)⟩
      . exact ⟨by by_contra hn; exact heU (Or.inr ⟨hn, hAV_sub h2AV⟩), hAV_sub h2AV⟩
     refine ⟨some ⟨e, hint⟩, ?_, rfl⟩; rw [q3] at he ⊢; rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . exact Or.inl ⟨((hAV_mem _).mp h1).2, fun hm => h2 ((hAV_mem _).mpr ⟨_, hm⟩)⟩
     . exact Or.inr ⟨fun hm => h1 ((hAV_mem _).mpr ⟨_, hm⟩), ((hAV_mem _).mp h2).2⟩
  omega
 intro A hA hAc
 by_cases hu2 : u₂ ∈ A
 .
  rw [<- G_L.qc A]
  exact hmain Aᶜ hAc (by rwa [compl_compl]) (fun hm => (mem_compl.mp hm) hu2)
 . exact hmain A hA hAc hu2
omit [Fintype V] in
lemma zg {G : MG V E}
  {U : Finset V} {e₁ e₂ : E}
  (hcut : G.q2 U = {e₁, e₂})
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisj : G.q8 U e₁ ≠ G.q8 U e₂)
  (color_L : Option ↥(G.q4 U) -> Fin 13) (color : E -> Fin 13)
  (hagree_int : ∀ (e : E) (he : e ∈ G.q4 U), color e = color_L (some ⟨e, he⟩))
  (hagree_e1 : color e₁ = color_L none)
  (hagree_e2 : color e₂ = color_L none)
  (u : ↥U) :
  (G.q0 u.1).image color =
   ((G.ka U e₁ e₂ he₁ he₂ hdisj).q0 u).image color_L := by
 ext c; simp only [mem_image]; constructor
 .
  rintro ⟨e, he, rfl⟩
  by_cases hecut : e ∈ G.q2 U
  .
   rw [hcut, mem_insert, mem_singleton] at hecut
   rcases hecut with heq1 | heq2
   .
    rw [heq1] at he ⊢
    have hu1 : u.1 = G.q8 U e₁ := (q9 he₁ u.2).mp he
    refine ⟨none, ?_, hagree_e1.symm⟩; rw [q1]; exact Or.inl (Subtype.ext hu1.symm)
   .
    rw [heq2] at he ⊢
    have hu2 : u.1 = G.q8 U e₂ := (q9 he₂ u.2).mp he
    refine ⟨none, ?_, hagree_e2.symm⟩; rw [q1]; exact Or.inr (Subtype.ext hu2.symm)
  .
   have hint : e ∈ G.q4 U := by
    rw [q5]; rw [q3] at hecut; rw [q1] at he; rcases he with ha | hb
    . exact ⟨ha.symm ▸ u.2, by by_contra hn; exact hecut (Or.inl ⟨ha.symm ▸ u.2, hn⟩)⟩
    . exact ⟨by by_contra hn; exact hecut (Or.inr ⟨hn, hb.symm ▸ u.2⟩), hb.symm ▸ u.2⟩
   refine ⟨some ⟨e, hint⟩, ?_, (hagree_int e hint).symm⟩; rw [q1] at he ⊢; rcases he with ha | hb
   . exact Or.inl (Subtype.ext ha)
   . exact Or.inr (Subtype.ext hb)
 .
  rintro ⟨oe, hoe, rfl⟩
  cases oe with
  | none =>
   rw [q1] at hoe; rcases hoe with h1 | h2
   .
    have hu1 : u.1 = G.q8 U e₁ := (congrArg Subtype.val h1).symm
    exact ⟨e₁, hu1.symm ▸ qi he₁, hagree_e1⟩
   .
    have hu2 : u.1 = G.q8 U e₂ := (congrArg Subtype.val h2).symm
    exact ⟨e₂, hu2.symm ▸ qi he₂, hagree_e2⟩
  | some e =>
   refine ⟨e.1, ?_, hagree_int e.1 e.2⟩; rw [q1] at hoe ⊢; rcases hoe with h1 | h2
   . exact Or.inl (congrArg Subtype.val h1)
   . exact Or.inr (congrArg Subtype.val h2)
def q17 (G : MG V E) (color : E -> Fin 13) : Prop :=
 ∀ v : V, (G.q0 v).image color ∈ q0n
lemma q01 (b₁ b₂ : Bool) :
  ({0, kb b₁ b₂, kb (!b₁) (!b₂)} : Finset (Fin 13)) ∈ q0n := by
 cases b₁ <;> cases b₂ <;> decide
lemma q0r (b₁ b₂ : Bool) :
  ({if b₁ then (3 : Fin 13) else 5, kb b₁ b₂, kb b₁ (!b₂)} : Finset (Fin 13)) ∈ q0n := by
 cases b₁ <;> cases b₂ <;> decide
lemma q0q (b₁ b₂ : Bool) :
  ({9, kb b₁ b₂, kb (!b₁) b₂} : Finset (Fin 13)) ∈ q0n := by
 cases b₁ <;> cases b₂ <;> decide
theorem j6 {G : MG V E}
  (hcubic : G.qv) {e₀ : E} (D : kw G e₀) :
  ∃ color : E -> Fin 13, G.q17 color /\ color e₀ = 0 := by
 classical
 have hle1 : G.qj D.M D.T₁ ≤ G.qj D.M D.S₁ := fun _ _ ⟨hne, e, he, h⟩ =>
  ⟨hne, e, D.hT1_sub he, h⟩
 have hle2 : G.qj D.M D.T₂ ≤ G.qj D.M D.S₂ := fun _ _ ⟨hne, e, he, h⟩ =>
  ⟨hne, e, D.hT2_sub he, h⟩
 obtain ⟨b₁, tVal₁, hb₁⟩ := ks hcubic D.hM_pm
  (D.hT1_sub.trans D.hS1_M) (fun e he => D.hS1_nl e (D.hT1_sub he))
  (D.hS1_inj.mono D.hT1_sub) (D.hS1_ac.anti hle1) D.hT1_odd
 obtain ⟨b₂, tVal₂, hb₂⟩ := ks hcubic D.hM_pm
  (D.hT2_sub.trans D.hS2_M) (fun e he => D.hS2_nl e (D.hT2_sub he))
  (D.hS2_inj.mono D.hT2_sub) (D.hS2_ac.anti hle2) D.hT2_odd
 have hdisjT : Disjoint D.T₁ D.T₂ := D.hdisj12.mono_left D.hT1_sub
 let color : E -> Fin 13 := fun e =>
  if e ∈ D.M then
   if e ∈ D.T₁ then (if tVal₁ e then 3 else 5)
   else if e ∈ D.T₂ then 9
   else 0
  else
   kb (b₁ e) (b₂ e)
 refine ⟨color, ?_, ?_⟩
 .
  intro v
  obtain ⟨m, hm_eq⟩ := card_eq_one.mp (D.hM_pm v)
  have hm_mem : m ∈ D.M ∩ G.q0 v := hm_eq.symm ▸ mem_singleton_self m
  have hmM : m ∈ D.M := (mem_inter.mp hm_mem).1
  have hmv : m ∈ G.q0 v := (mem_inter.mp hm_mem).2
  have hMc_card : (D.Mᶜ ∩ G.q0 v).card = 2 := by
   have hdisj : Disjoint (D.M ∩ G.q0 v) (D.Mᶜ ∩ G.q0 v) :=
    disjoint_compl_right.mono inter_subset_left inter_subset_left
   have hunion : (D.M ∩ G.q0 v) ∪ (D.Mᶜ ∩ G.q0 v) = G.q0 v := by
    rw [<- union_inter_distrib_right, union_compl, univ_inter]
   have hc := congrArg Finset.card hunion
   rw [card_union_of_disjoint hdisj, D.hM_pm v, hcubic v] at hc; omega
  obtain ⟨f₁, f₂, hf12, hMc_eq⟩ := card_eq_two.mp hMc_card
  have hf1_mem : f₁ ∈ D.Mᶜ ∩ G.q0 v := hMc_eq.symm ▸ mem_insert_self f₁ {f₂}
  have hf2_mem : f₂ ∈ D.Mᶜ ∩ G.q0 v :=
   hMc_eq.symm ▸ mem_insert_of_mem (mem_singleton_self f₂)
  have hf1Mc : f₁ ∈ D.Mᶜ := (mem_inter.mp hf1_mem).1
  have hf1v : f₁ ∈ G.q0 v := (mem_inter.mp hf1_mem).2
  have hf2Mc : f₂ ∈ D.Mᶜ := (mem_inter.mp hf2_mem).1
  have hf2v : f₂ ∈ G.q0 v := (mem_inter.mp hf2_mem).2
  have hinc_eq : G.q0 v = {m, f₁, f₂} := by
   have hunion : (D.M ∩ G.q0 v) ∪ (D.Mᶜ ∩ G.q0 v) = G.q0 v := by
    rw [<- union_inter_distrib_right, union_compl, univ_inter]
   rw [<- hunion, hm_eq, hMc_eq]; ext e; simp only [mem_union, mem_insert, mem_singleton]
  rw [hinc_eq, image_insert, image_insert, image_singleton]
  have hcf1 : color f₁ = kb (b₁ f₁) (b₂ f₁) := by
   dsimp only [color]; rw [if_neg (mem_compl.mp hf1Mc)]
  have hcf2 : color f₂ = kb (b₁ f₂) (b₂ f₂) := by
   dsimp only [color]; rw [if_neg (mem_compl.mp hf2Mc)]
  rw [hcf1, hcf2]; obtain ⟨h1_out, h1_in⟩ := hb₁ v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12; obtain ⟨h2_out, h2_in⟩ := hb₂ v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12
  by_cases hmT1 : m ∈ D.T₁
  .
   have hmNotT2 : m ∉ D.T₂ := Finset.disjoint_left.mp hdisjT hmT1
   obtain ⟨hb1_1, hb1_2⟩ := h1_in hmT1
   have hb2_eq : b₂ f₂ = !(b₂ f₁) := qk (h2_out hmNotT2)
   have hcm : color m = if tVal₁ m then 3 else 5 := by
    dsimp only [color]; rw [if_pos hmM, if_pos hmT1]
   rw [hcm, hb1_1, hb1_2, hb2_eq]; exact q0r (tVal₁ m) (b₂ f₁)
  .
   by_cases hmT2 : m ∈ D.T₂
   .
    obtain ⟨hb2_1, hb2_2⟩ := h2_in hmT2
    have hb1_eq : b₁ f₂ = !(b₁ f₁) := qk (h1_out hmT1)
    have hcm : color m = 9 := by
     dsimp only [color]; rw [if_pos hmM, if_neg hmT1, if_pos hmT2]
    rw [hcm, hb1_eq, hb2_1, hb2_2]; exact q0q (b₁ f₁) (tVal₂ m)
   .
    have hb1_eq : b₁ f₂ = !(b₁ f₁) := qk (h1_out hmT1)
    have hb2_eq : b₂ f₂ = !(b₂ f₁) := qk (h2_out hmT2)
    have hcm : color m = 0 := by
     dsimp only [color]; rw [if_pos hmM, if_neg hmT1, if_neg hmT2]
    rw [hcm, hb1_eq, hb2_eq]; exact q01 (b₁ f₁) (b₂ f₁)
 .
  dsimp only [color]
  rw [if_pos D.he0_M, if_neg (fun h => D.he0_S1 (D.hT1_sub h)),
    if_neg (fun h => D.he0_S2 (D.hT2_sub h))]
def j2 (G : MG V E) : Prop :=
 ∃ col : E -> Fin 3, ∀ v : V, ∀ e₁ ∈ G.q0 v, ∀ e₂ ∈ G.q0 v, e₁ ≠ e₂ -> col e₁ ≠ col e₂
def qm (G : MG V E) (e₀ : E) (c_h : Fin 13)
  (color : E -> Fin 13) (c₁ c₂ : Fin 13) : Prop :=
 (∀ v : V, v ≠ (G.ends e₀).1 -> v ≠ (G.ends e₀).2 -> (G.q0 v).image color ∈ b13) /\
 insert c₁ (((G.q0 (G.ends e₀).1).erase e₀).image color) ∈ b13 /\
 insert c₂ (((G.q0 (G.ends e₀).2).erase e₀).image color) ∈ b13 /\
 ({c₁, c₂, c_h} : Finset (Fin 13)) ∈ b13
omit [Fintype V] in
lemma qm.translate {G : MG V E} {e₀ : E} {c_h : Fin 13}
  {color : E -> Fin 13} {c₁ c₂ : Fin 13}
  (h : G.qm e₀ c_h color c₁ c₂) (t : Fin 13) :
  G.qm e₀ (c_h + t) (fun e => color e + t) (c₁ + t) (c₂ + t) := by
 obtain ⟨hother, hx, hy, hvstar⟩ := h; refine ⟨?_, ?_, ?_, ?_⟩
 .
  intro v h1 h2
  have heq : (G.q0 v).image (fun e => color e + t) =
    ((G.q0 v).image color).image (. + t) := by rw [Finset.image_image]; rfl
  rw [heq]; exact ko t _ (hother v h1 h2)
 .
  have heq : insert (c₁ + t) (((G.q0 (G.ends e₀).1).erase e₀).image (fun e => color e + t)) =
    (insert c₁ (((G.q0 (G.ends e₀).1).erase e₀).image color)).image (. + t) := by
   rw [image_insert, Finset.image_image]; rfl
  rw [heq]; exact ko t _ hx
 .
  have heq : insert (c₂ + t) (((G.q0 (G.ends e₀).2).erase e₀).image (fun e => color e + t)) =
    (insert c₂ (((G.q0 (G.ends e₀).2).erase e₀).image color)).image (. + t) := by
   rw [image_insert, Finset.image_image]; rfl
  rw [heq]; exact ko t _ hy
 .
  have heq : ({c₁ + t, c₂ + t, c_h + t} : Finset (Fin 13)) =
    ({c₁, c₂, c_h} : Finset (Fin 13)).image (. + t) := by
   simp [image_insert]
  rw [heq]; exact ko t _ hvstar
lemma zz {G : MG V E}
  (hcubic : G.qv) {M : Finset E} (hM_pm : G.IsPerfectMatching M)
  (hnot3 : ¬ G.j2) :
  ∃ c : (G.q6 Mᶜ).ConnectedComponent, Odd c.supp.ncard := by
 classical
 by_contra hno
 push Not at hno
 have hacyc : (G.qj M ∅).IsAcyclic := by
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ => obtain ⟨_, _, hm, _⟩ := hadj; exact notMem_empty _ hm
 have hodd : ∀ c : (G.q6 Mᶜ).ConnectedComponent,
   Odd ((∅ : Set E) ∩ G.qx M c).ncard ↔ Odd c.supp.ncard := fun c => by
  simp [hno c]
 obtain ⟨b, _, hb⟩ := ks hcubic hM_pm (empty_subset M)
  (by simp) (by simp) hacyc (by simpa using hodd)
 apply hnot3
 refine ⟨fun e => if e ∈ M then 0 else if b e then 1 else 2, ?_⟩; intro v e₁ he1 e₂ he2 hne; obtain ⟨m, hm_eq⟩ := card_eq_one.mp (hM_pm v)
 have hm_mem : m ∈ M ∩ G.q0 v := hm_eq.symm ▸ mem_singleton_self m
 have hmM : m ∈ M := (mem_inter.mp hm_mem).1
 have hmv : m ∈ G.q0 v := (mem_inter.mp hm_mem).2
 by_cases h1M : e₁ ∈ M
 .
  have h1eq : e₁ = m := mem_singleton.mp (hm_eq ▸ mem_inter.mpr ⟨h1M, he1⟩)
  by_cases h2M : e₂ ∈ M
  .
   have h2eq : e₂ = m := mem_singleton.mp (hm_eq ▸ mem_inter.mpr ⟨h2M, he2⟩)
   exact False.elim (hne (h1eq.trans h2eq.symm))
  . simp only [if_pos h1M, if_neg h2M]; split_ifs <;> decide
 .
  by_cases h2M : e₂ ∈ M
  . simp only [if_neg h1M, if_pos h2M]; split_ifs <;> decide
  .
   simp only [if_neg h1M, if_neg h2M]
   have hne_b : b e₁ ≠ b e₂ :=
    (hb v m hmM hmv e₁ e₂ (mem_compl.mpr h1M) (mem_compl.mpr h2M) he1 he2 hne).1
     (notMem_empty m)
   cases hb1 : b e₁ <;> cases hb2 : b e₂ <;> simp_all
def k5 (G : MG V E) (M T : Finset E) (b tVal : E -> Bool) : Prop :=
 ∀ v : V, ∀ m ∈ M, m ∈ G.q0 v ->
  ∀ f₁ f₂ : E, f₁ ∈ Mᶜ -> f₂ ∈ Mᶜ -> f₁ ∈ G.q0 v -> f₂ ∈ G.q0 v -> f₁ ≠ f₂ ->
   (m ∉ T -> b f₁ ≠ b f₂) /\
   (m ∈ T -> b f₁ = tVal m /\ b f₂ = tVal m)
omit [Fintype V] in
lemma qg {G : MG V E} {M : Finset E} {v : V} {f : E}
  (hfMc : f ∈ Mᶜ) (hfv : f ∈ G.q0 v) :
  (G.q6 Mᶜ).connectedComponentMk (G.ends f).1 = (G.q6 Mᶜ).connectedComponentMk v /\
  (G.q6 Mᶜ).connectedComponentMk (G.ends f).2 = (G.q6 Mᶜ).connectedComponentMk v := by
 have hadj : (G.q6 Mᶜ).Adj (G.ends f).1 (G.ends f).2 := ⟨f, hfMc, Or.inl ⟨rfl, rfl⟩⟩
 have h12 : (G.q6 Mᶜ).connectedComponentMk (G.ends f).1 =
   (G.q6 Mᶜ).connectedComponentMk (G.ends f).2 := ConnectedComponent.sound hadj.reachable
 rcases (q1 G v f).mp hfv with h | h
 . exact ⟨congrArg _ h, h12.symm.trans (congrArg _ h)⟩
 . exact ⟨h12.trans (congrArg _ h), congrArg _ h⟩
omit [Fintype V] in
lemma kj {G : MG V E} {M T : Finset E} {b tVal : E -> Bool}
  (hb : G.k5 M T b tVal)
  (K : (G.q6 Mᶜ).ConnectedComponent -> Prop) [DecidablePred K]
  (hK_closed : ∀ e ∈ T,
   K ((G.q6 Mᶜ).connectedComponentMk (G.ends e).1) ↔
   K ((G.q6 Mᶜ).connectedComponentMk (G.ends e).2)) :
  G.k5 M T
   (fun e => if K ((G.q6 Mᶜ).connectedComponentMk (G.ends e).1) then !(b e) else b e)
   (fun e => if K ((G.q6 Mᶜ).connectedComponentMk (G.ends e).1) then !(tVal e) else tVal e) := by
 intro v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12
 have hq1 := (qg hf1Mc hf1v).1
 have hq2 := (qg hf2Mc hf2v).1
 obtain ⟨hout, hin⟩ := hb v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12; constructor
 .
  intro hmT
  dsimp only; rw [hq1, hq2]
  split_ifs
  . exact fun h => hout hmT (Bool.not_inj h)
  . exact hout hmT
 .
  intro hmT
  have hqm : K ((G.q6 Mᶜ).connectedComponentMk (G.ends m).1) ↔
    K ((G.q6 Mᶜ).connectedComponentMk v) := by
   rcases (q1 G v m).mp hmv with h | h
   . rw [h]
   . rw [hK_closed m hmT, h]
  obtain ⟨h1, h2⟩ := hin hmT; dsimp only; rw [hq1, hq2]
  by_cases hKv : K ((G.q6 Mᶜ).connectedComponentMk v)
  .
   exact ⟨by simp only [if_pos hKv, if_pos (hqm.mpr hKv), h1],
       by simp only [if_pos hKv, if_pos (hqm.mpr hKv), h2]⟩
  .
   exact ⟨by simp only [if_neg hKv, if_neg (fun hm => hKv (hqm.mp hm)), h1],
       by simp only [if_neg hKv, if_neg (fun hm => hKv (hqm.mp hm)), h2]⟩
lemma q04 {G : MG V E} {M T : Finset E} {b tVal : E -> Bool}
  (_hM_pm : G.IsPerfectMatching M) (_hTM : T ⊆ M)
  (hT_nl : ∀ e ∈ T, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)
  (hT_inj : Set.InjOn (fun e => s((G.q6 Mᶜ).connectedComponentMk (G.ends e).1,
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)) (T : Set E))
  (hT_ac : (G.qj M T).IsAcyclic)
  (hb : G.k5 M T b tVal)
  {e_M : E} (heM : e_M ∈ T) {z : V} (hz_inc : e_M ∈ G.q0 z) :
  let q := (G.q6 Mᶜ).connectedComponentMk
  let v_k := q z
  let c_other := if (G.ends e_M).1 = z then q (G.ends e_M).2 else q (G.ends e_M).1
  let K_away : (G.q6 Mᶜ).ConnectedComponent -> Prop :=
   fun c => (G.qj M (T.erase e_M)).Reachable c_other c
  ¬ K_away v_k /\
  (∀ c, (∀ e ∈ T, e ∉ G.qx M c) -> ¬ K_away c) /\
  ∃ (b' tVal' : E -> Bool),
   (∀ e, ¬ K_away (q (G.ends e).1) -> b' e = b e) /\
   tVal' e_M = !(tVal e_M) /\
   (∀ v : V, v ≠ z -> ∀ m ∈ M, m ∈ G.q0 v ->
    ∀ f₁ f₂ : E, f₁ ∈ Mᶜ -> f₂ ∈ Mᶜ -> f₁ ∈ G.q0 v -> f₂ ∈ G.q0 v -> f₁ ≠ f₂ ->
     (m ∉ T -> b' f₁ ≠ b' f₂) /\ (m ∈ T -> b' f₁ = tVal' m /\ b' f₂ = tVal' m)) := by
 classical
 let q := (G.q6 Mᶜ).connectedComponentMk
 let v_k := q z
 let c_other := if (G.ends e_M).1 = z then q (G.ends e_M).2 else q (G.ends e_M).1
 let K_away : (G.q6 Mᶜ).ConnectedComponent -> Prop :=
  fun c => (G.qj M (T.erase e_M)).Reachable c_other c
 have heM_ends : (q (G.ends e_M).1 = v_k /\ q (G.ends e_M).2 = c_other) \/
   (q (G.ends e_M).1 = c_other /\ q (G.ends e_M).2 = v_k) := by
  rcases (q1 G z e_M).mp hz_inc with h1 | h2
  . left; refine ⟨congrArg q h1, ?_⟩; dsimp only [c_other]; rw [if_pos h1]
  .
   right; refine ⟨?_, congrArg q h2⟩
   dsimp only [c_other]; rw [if_neg (fun h1 => G.loopless e_M (h1.trans h2.symm))]
 have hvk_ne : v_k ≠ c_other := by
  have hnl := hT_nl e_M heM
  rcases heM_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . exact fun h => hnl (h1.trans (h.trans h2.symm))
  . exact fun h => hnl (h1.trans (h.symm.trans h2.symm))
 have hsym_eM : s(q (G.ends e_M).1, q (G.ends e_M).2) = s(v_k, c_other) := by
  rw [Sym2.eq_iff]; rcases heM_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . exact Or.inl ⟨h1, h2⟩
  . exact Or.inr ⟨h1, h2⟩
 have hle_del : G.qj M (T.erase e_M) ≤ (G.qj M T).deleteEdges {s(v_k, c_other)} := by
  intro a b ⟨hne, e, heEr, h12⟩; obtain ⟨heneM, heT⟩ := mem_erase.mp heEr; rw [deleteEdges_adj]; refine ⟨⟨hne, e, heT, h12⟩, fun hsing => ?_⟩; rw [Set.mem_singleton_iff] at hsing
  have hsym_e : s(q (G.ends e).1, q (G.ends e).2) = s(q (G.ends e_M).1, q (G.ends e_M).2) := by
   rw [hsym_eM, <- hsing, Sym2.eq_iff]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . exact Or.inl ⟨h1, h2⟩
   . exact Or.inr ⟨h1, h2⟩
  exact heneM (hT_inj heT heM hsym_e)
 have hnot_vk : ¬ K_away v_k := by
  intro hreach
  have hadj : (G.qj M T).Adj v_k c_other :=
   ⟨hvk_ne, e_M, heM, Sym2.eq_iff.mp hsym_eM⟩
  have hnr : ¬ ((G.qj M T).deleteEdges {s(v_k, c_other)}).Reachable v_k c_other :=
   NWT.nwt_nr hT_ac
    (Walk.cons hadj Walk.nil) (by simp [Walk.cons_isPath_iff, hvk_ne]) (by simp)
  exact hnr ((hreach.symm).mono hle_del)
 have hnot_iso : ∀ c, (∀ e ∈ T, e ∉ G.qx M c) -> ¬ K_away c := by
  intro c hiso ⟨p⟩
  cases p with
  | nil =>
   apply hiso e_M heM
   simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; rcases heM_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . exact Or.inr ⟨fun h => hvk_ne (h1.symm.trans h), h2⟩
   . exact Or.inl ⟨h1, fun h => hvk_ne (h2.symm.trans h)⟩
  | @cons x y _ hxy tail =>
   have hlast : ∃ a, (G.qj M (T.erase e_M)).Adj a c := by
    cases hrev : (Walk.cons hxy tail).reverse with
    | nil =>
     have hlen := congrArg Walk.length hrev
     simp at hlen
    | @cons _ a _ hca _ => exact ⟨a, hca.symm⟩
   obtain ⟨a, hne, e, heEr, h12⟩ := hlast; obtain ⟨_, heT⟩ := mem_erase.mp heEr
   apply hiso e heT
   simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . exact Or.inr ⟨fun h => hne (h1.symm.trans h), h2⟩
   . exact Or.inl ⟨h1, fun h => hne (h2.symm.trans h)⟩
 let b' : E -> Bool := fun e => if K_away (q (G.ends e).1) then !(b e) else b e
 let tVal' : E -> Bool := fun e =>
  if e = e_M then !(tVal e_M)
  else if K_away (q (G.ends e).1) then !(tVal e) else tVal e
 refine ⟨hnot_vk, hnot_iso, b', tVal',
  fun e hne => by dsimp only [b']; exact if_neg hne,
  by dsimp only [tVal']; exact if_pos rfl, ?_⟩
 intro v hvz m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12
 have hq1 : q (G.ends f₁).1 = q v := (qg hf1Mc hf1v).1
 have hq2 : q (G.ends f₂).1 = q v := (qg hf2Mc hf2v).1
 obtain ⟨hout, hin⟩ := hb v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12; constructor
 .
  intro hmT
  dsimp only [b']
  by_cases hKv : K_away (q v)
  .
   simp only [hq1, hq2, if_pos hKv]
   exact fun h => hout hmT (Bool.not_inj h)
  .
   simp only [hq1, hq2, if_neg hKv]
   exact hout hmT
 .
  intro hmT
  obtain ⟨h1, h2⟩ := hin hmT; dsimp only [b', tVal']
  by_cases hme : m = e_M
  .
   subst m
   have hqv_other : q v = c_other := by
    rcases (q1 G v e_M).mp hmv with h | h
    .
     have hne1 : (G.ends e_M).1 ≠ z := fun hz => hvz (h.symm.trans hz)
     dsimp only [c_other]; rw [if_neg hne1, h]
    .
     have hne2 : (G.ends e_M).2 ≠ z := fun hz => hvz (h.symm.trans hz)
     have h1z : (G.ends e_M).1 = z := by
      rcases (q1 G z e_M).mp hz_inc with hz1 | hz2
      . exact hz1
      . exact False.elim (hne2 hz2)
     dsimp only [c_other]; rw [if_pos h1z, h]
   have hKv : K_away (q v) := hqv_other ▸ Reachable.refl _
   exact ⟨by simp only [hq1, if_pos hKv, ↓reduceIte, h1],
       by simp only [hq2, if_pos hKv, ↓reduceIte, h2]⟩
  .
   have hKm : K_away (q (G.ends m).1) ↔ K_away (q (G.ends m).2) := by
    have hadj : (G.qj M (T.erase e_M)).Adj (q (G.ends m).1) (q (G.ends m).2) :=
     ⟨hT_nl m hmT, m, mem_erase.mpr ⟨hme, hmT⟩, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
   have hqv_iff : K_away (q (G.ends m).1) ↔ K_away (q v) := by
    rcases (q1 G v m).mp hmv with h | h
    . rw [h]
    . rw [hKm, h]
   by_cases hKv : K_away (q v)
   .
    exact ⟨by simp only [hq1, if_neg hme, if_pos hKv, if_pos (hqv_iff.mpr hKv), h1],
        by simp only [hq2, if_neg hme, if_pos hKv, if_pos (hqv_iff.mpr hKv), h2]⟩
   .
    exact ⟨by simp only [hq1, if_neg hme, if_neg hKv, if_neg (fun hm => hKv (hqv_iff.mp hm)), h1],
        by simp only [hq2, if_neg hme, if_neg hKv, if_neg (fun hm => hKv (hqv_iff.mp hm)), h2]⟩
inductive j9 (G : MG V E) (M : Finset E) : V -> V -> List E -> Prop
 | nil (v : V) : j9 G M v v []
 | cons {u v w : V} {e : E} {es : List E} :
   e ∈ Mᶜ ->
   (((G.ends e).1 = u /\ (G.ends e).2 = v) \/ ((G.ends e).1 = v /\ (G.ends e).2 = u)) ->
   j9 G M v w es -> j9 G M u w (e :: es)
omit [Fintype V] [DecidableEq V] in
lemma q0g {G : MG V E} {M : Finset E} {u w : V}
  (p : (G.q6 Mᶜ).Walk u w) : ∃ es : List E, j9 G M u w es := by
 induction p with
 | nil => exact ⟨[], j9.nil _⟩
 | @cons x y z hxy _ ih =>
  obtain ⟨e, heMc, h12⟩ := hxy; obtain ⟨es, hwalk⟩ := ih; exact ⟨e :: es, j9.cons heMc h12 hwalk⟩
omit [Fintype V] [DecidableEq E] in
lemma q0z {G : MG V E} {u v : V} {e : E}
  (h12 : ((G.ends e).1 = u /\ (G.ends e).2 = v) \/ ((G.ends e).1 = v /\ (G.ends e).2 = u)) :
  e ∈ G.q0 u /\ e ∈ G.q0 v := by
 rw [q1, q1]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
 . exact ⟨Or.inl h1, Or.inr h2⟩
 . exact ⟨Or.inr h2, Or.inl h1⟩
omit [Fintype V] [DecidableEq E] in
lemma zi {G : MG V E} {u v x : V} {e : E}
  (h12 : ((G.ends e).1 = u /\ (G.ends e).2 = v) \/ ((G.ends e).1 = v /\ (G.ends e).2 = u))
  (hx : e ∈ G.q0 x) : x = u \/ x = v := by
 rw [q1] at hx; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx with h | h
 . exact Or.inl (h.symm.trans h1)
 . exact Or.inr (h.symm.trans h2)
 . exact Or.inr (h.symm.trans h1)
 . exact Or.inl (h.symm.trans h2)
omit [Fintype V] in
lemma jg {G : MG V E} {M : Finset E}
  {c : (G.q6 Mᶜ).ConnectedComponent}
  {S T : Finset V} (hST : Disjoint S T)
  (hS_ne : S.Nonempty) (hT_ne : T.Nonempty)
  (hS_c : ∀ v ∈ S, (G.q6 Mᶜ).connectedComponentMk v = c)
  (hT_c : ∀ v ∈ T, (G.q6 Mᶜ).connectedComponentMk v = c) :
  ∃ (a b : V) (P : Finset E),
   a ∈ S /\ b ∈ T /\ P ⊆ Mᶜ /\
   (∀ e ∈ P, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 = c) /\
   (P ∩ G.q0 a).card = 1 /\
   (P ∩ G.q0 b).card = 1 /\
   (∀ v : V, v ≠ a -> v ≠ b ->
    (P ∩ G.q0 v).card = 0 \/ ((P ∩ G.q0 v).card = 2 /\ v ∉ S /\ v ∉ T)) /\
   (∀ (R : E -> Prop),
    (∀ v : V, (P ∩ G.q0 v).card = 2 ->
     ∀ f₁ ∈ P ∩ G.q0 v, ∀ f₂ ∈ P ∩ G.q0 v, R f₁ ↔ R f₂) ->
    (∀ f ∈ P ∩ G.q0 b, R f) -> ∀ e ∈ P, R e) := by
 classical
 have hex : ∃ n : ℕ, ∃ a ∈ S, ∃ b ∈ T, ∃ es : List E, es.length = n /\ j9 G M a b es := by
  obtain ⟨a0, ha0⟩ := hS_ne; obtain ⟨b0, hb0⟩ := hT_ne
  have hreach : (G.q6 Mᶜ).Reachable a0 b0 :=
   ConnectedComponent.exact ((hS_c a0 ha0).trans (hT_c b0 hb0).symm)
  obtain ⟨p⟩ := hreach; obtain ⟨es, hwalk⟩ := q0g p; exact ⟨es.length, a0, ha0, b0, hb0, es, rfl, hwalk⟩
 let n := Nat.find hex
 obtain ⟨a, haS, b, hbT, es, hlen, hwalk⟩ := Nat.find_spec hex
 have hmin : ∀ a' ∈ S, ∀ b' ∈ T, ∀ es' : List E, j9 G M a' b' es' -> n ≤ es'.length :=
  fun a' ha' b' hb' es' hw => Nat.find_min' hex ⟨a', ha', b', hb', es', rfl, hw⟩
 have hwalk_props : ∀ {u w : V} {l : List E}, j9 G M u w l ->
   (∀ {x y : V} {l' : List E}, j9 G M x y l' ->
    (x ∈ S \/ x = u) -> (y ∈ T \/ y = w) -> l.length ≤ l'.length) ->
   u ≠ w ->
   let P := l.toFinset
   P ⊆ Mᶜ /\
   (∀ e ∈ P, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 = (G.q6 Mᶜ).connectedComponentMk w) /\
   (P ∩ G.q0 u).card = 1 /\
   (P ∩ G.q0 w).card = 1 /\
   (∀ v : V, v ≠ u -> v ≠ w ->
    (P ∩ G.q0 v).card = 0 \/ ((P ∩ G.q0 v).card = 2 /\ v ∉ S /\ v ∉ T)) /\
   (∀ (R : E -> Prop),
    (∀ v : V, (P ∩ G.q0 v).card = 2 ->
     ∀ f₁ ∈ P ∩ G.q0 v, ∀ f₂ ∈ P ∩ G.q0 v, R f₁ ↔ R f₂) ->
    (∀ f ∈ P ∩ G.q0 w, R f) -> ∀ e ∈ P, R e) := by
  intro u w l hw
  induction hw with
  | nil v => intro _ hne; exact False.elim (hne rfl)
  | @cons x y z e rest heMc h12 hrest ih =>
   intro hopt hxz
   have hxy : x ≠ y := by
    intro h; subst h; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . exact G.loopless e (h1.trans h2.symm)
    . exact G.loopless e (h1.trans h2.symm)
   have he_inc := q0z h12
   by_cases hyz : y = z
   .
    subst hyz
    have hrest_nil : rest = [] := by
     cases rest with
     | nil => rfl
     | cons e' rest' =>
      have hle := hopt (j9.cons heMc h12 (j9.nil y)) (Or.inr rfl) (Or.inr rfl)
      simp at hle
    subst hrest_nil
    have hPeq : ([e] : List E).toFinset = {e} := by simp
    dsimp only; rw [hPeq]
    have hqc : (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 =
      (G.q6 Mᶜ).connectedComponentMk y :=
     (qg heMc he_inc.2).1
    have hinc_x : ({e} : Finset E) ∩ G.q0 x = {e} := by
     ext f; simp [he_inc.1]
    have hinc_y : ({e} : Finset E) ∩ G.q0 y = {e} := by
     ext f; simp [he_inc.2]
    refine ⟨singleton_subset_iff.mpr heMc,
     fun f hf => (mem_singleton.mp hf) ▸ hqc,
     by rw [hinc_x, card_singleton],
     by rw [hinc_y, card_singleton],
     fun v hvx hvy => Or.inl (by
      have h0 : ({e} : Finset E) ∩ G.q0 v = ∅ := by
       ext f; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl hfv; rcases zi h12 hfv with rfl | rfl
       . exact hvx rfl
       . exact hvy rfl
      rw [h0, Finset.card_empty]),
     fun R _ hRb f hf => by
      rw [mem_singleton] at hf; subst f; exact hRb e (mem_inter.mpr ⟨mem_singleton_self e, he_inc.2⟩)⟩
   ·
    have hy_notS : y ∉ S := fun hyS => by
     have hle := hopt hrest (Or.inl hyS) (Or.inr rfl)
     simp at hle
    have hy_notT : y ∉ T := fun hyT => by
     have hle := hopt (j9.cons heMc h12 (j9.nil y)) (Or.inr rfl) (Or.inl hyT)
     cases rest with
     | nil => cases hrest; exact hyz rfl
     | cons _ _ => simp at hle
    have hopt_rest : ∀ {x' y' : V} {l' : List E}, j9 G M x' y' l' ->
      (x' ∈ S \/ x' = y) -> (y' ∈ T \/ y' = z) -> rest.length ≤ l'.length := by
     intro x' y' l' hw' hx' hy'; rcases hx' with hS' | rfl
     .
      have hle := hopt hw' (Or.inl hS') hy'
      simp at hle; omega
     .
      have hle := hopt (j9.cons heMc h12 hw') (Or.inr rfl) hy'
      simp at hle; omega
    obtain ⟨hsub', hcomp', hdeg_y', hdeg_z', hdeg_oth', hprop'⟩ := ih hopt_rest hyz
    have hx_no_rest : ∀ f ∈ rest.toFinset, f ∉ G.q0 x := by
     have hgen : ∀ {u₁ u₂ : V} {l₁ : List E}, j9 G M u₁ u₂ l₁ ->
       (∀ {l' : List E}, j9 G M x u₂ l' -> l₁.length < l'.length) ->
       ∀ f ∈ l₁, f ∉ G.q0 x := by
      intro u₁ u₂ l₁ hw₁ hlt
      induction hw₁ with
      | nil _ => simp
      | @cons p q r g gs hgMc h12g hgs ihg =>
       intro f hf hfx; simp only [List.mem_cons] at hf; rcases hf with rfl | hfs
       .
        rcases zi h12g hfx with rfl | rfl
        . have := hlt (j9.cons hgMc h12g hgs); omega
        . have := hlt hgs; simp at this
       . exact ihg (fun hw' => by have := hlt hw'; simp at this; omega) f hfs hfx
     intro f hf; exact hgen hrest (fun hw' => by
      have hle := hopt hw' (Or.inr rfl) (Or.inr rfl)
      simp at hle; omega) f (List.mem_toFinset.mp hf)
    have he_not_rest : e ∉ rest.toFinset := fun hm => hx_no_rest e hm he_inc.1
    have hP_eq : (e :: rest).toFinset = insert e rest.toFinset := List.toFinset_cons
    dsimp only; rw [hP_eq]
    have hqc : (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 =
      (G.q6 Mᶜ).connectedComponentMk z := by
     have h1 : (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 =
       (G.q6 Mᶜ).connectedComponentMk y := (qg heMc he_inc.2).1
     have h2 : (G.q6 Mᶜ).connectedComponentMk y = (G.q6 Mᶜ).connectedComponentMk z := by
      obtain ⟨f0, hf0⟩ := Finset.card_pos.mp (by omega : 0 < (rest.toFinset ∩ G.q0 y).card); obtain ⟨hf0r, hf0y⟩ := mem_inter.mp hf0; exact ((qg (hsub' hf0r) hf0y).1.symm).trans (hcomp' f0 hf0r)
     exact h1.trans h2
    have hinc_x : insert e rest.toFinset ∩ G.q0 x = {e} := by
     ext f; simp only [mem_inter, mem_insert, mem_singleton]; exact ⟨fun ⟨hf, hfx⟩ => hf.resolve_right (fun hr => hx_no_rest f hr hfx),
         fun hf => ⟨Or.inl hf, hf ▸ he_inc.1⟩⟩
    have hinc_y : insert e rest.toFinset ∩ G.q0 y = insert e (rest.toFinset ∩ G.q0 y) := by
     ext f; simp only [mem_inter, mem_insert]; exact ⟨fun ⟨hf, hfy⟩ => hf.elim Or.inl (fun hr => Or.inr ⟨hr, hfy⟩),
         fun hf => hf.elim (fun h => ⟨Or.inl h, h ▸ he_inc.2⟩) (fun ⟨hr, hfy⟩ => ⟨Or.inr hr, hfy⟩)⟩
    have hdeg_y : (insert e rest.toFinset ∩ G.q0 y).card = 2 := by
     rw [hinc_y, card_insert_of_notMem (fun hm => he_not_rest (mem_inter.mp hm).1), hdeg_y']
    have hinc_ne_xy : ∀ v : V, v ≠ x -> v ≠ y ->
      insert e rest.toFinset ∩ G.q0 v = rest.toFinset ∩ G.q0 v := by
     intro v hvx hvy; ext f; simp only [mem_inter, mem_insert]; exact ⟨fun ⟨hf, hfv⟩ => ⟨hf.resolve_left (fun h => by
       rcases zi h12 (h ▸ hfv) with rfl | rfl
       . exact hvx rfl
       . exact hvy rfl), hfv⟩,
      fun ⟨hr, hfv⟩ => ⟨Or.inr hr, hfv⟩⟩
    refine ⟨Finset.insert_subset heMc hsub',
     fun f hf => (mem_insert.mp hf).elim (fun h => h ▸ hqc) (hcomp' f),
     by rw [hinc_x, card_singleton],
     by rw [hinc_ne_xy z hxz.symm (Ne.symm hyz), hdeg_z'],
     fun v hvx hvz => by
      by_cases hvy : v = y
      . subst hvy; exact Or.inr ⟨hdeg_y, hy_notS, hy_notT⟩
      . rw [hinc_ne_xy v hvx hvy]; exact hdeg_oth' v hvy hvz,
     fun R hR2 hRz f hf => by
      have hR_rest : ∀ g ∈ rest.toFinset, R g := hprop' R
       (fun v hv2 g₁ hg1 g₂ hg2 => by
        have hvx : v ≠ x := fun h => by
         subst h
         have h0 : rest.toFinset ∩ G.q0 v = ∅ := by
          ext u; simp only [mem_inter, notMem_empty, iff_false, not_and]; exact hx_no_rest u
         rw [h0, Finset.card_empty] at hv2; omega
        have hvy : v ≠ y := fun h => by subst h; omega
        have heqv := hinc_ne_xy v hvx hvy
        exact hR2 v (by rw [heqv]; exact hv2) g₁ (by rw [heqv]; exact hg1) g₂ (by rw [heqv]; exact hg2))
       (fun g hg => hRz g (by rw [hinc_ne_xy z hxz.symm (Ne.symm hyz)]; exact hg))
      rcases mem_insert.mp hf with hfe | hr
      .
       subst f
       obtain ⟨g0, hg0⟩ := Finset.card_pos.mp (by omega : 0 < (rest.toFinset ∩ G.q0 y).card)
       have hg0P : g0 ∈ insert e rest.toFinset ∩ G.q0 y := by
        rw [hinc_y]; exact mem_insert_of_mem hg0
       have heP : e ∈ insert e rest.toFinset ∩ G.q0 y := by
        rw [hinc_y]; exact mem_insert_self e _
       exact (hR2 y hdeg_y e heP g0 hg0P).mpr (hR_rest g0 (mem_inter.mp hg0).1)
      . exact hR_rest f hr⟩
 have hab : a ≠ b := fun h => Finset.disjoint_left.mp hST haS (h ▸ hbT)
 have hopt_ab : ∀ {x y : V} {l' : List E}, j9 G M x y l' ->
   (x ∈ S \/ x = a) -> (y ∈ T \/ y = b) -> es.length ≤ l'.length := by
  intro x y l' hw' hx hy; rw [hlen]; exact hmin x (hx.elim id (fun h => h ▸ haS)) y (hy.elim id (fun h => h ▸ hbT)) l' hw'
 obtain ⟨hsub, hcomp, hda, hdb, hdoth, hprop⟩ := hwalk_props hwalk hopt_ab hab; exact ⟨a, b, es.toFinset, haS, hbT, hsub,
  fun e he => (hcomp e he).trans (hT_c b hbT), hda, hdb, hdoth, hprop⟩
lemma q0l {G : MG V E}
  (h2ec : G.q7) {M : Finset E} :
  ∀ c₁ c₂ : (G.q6 Mᶜ).ConnectedComponent, (G.qj M M).Reachable c₁ c₂ := by
 classical
 intro c₁ c₂
 by_contra hnr
 let q := (G.q6 Mᶜ).connectedComponentMk
 let U : Finset V := Finset.univ.filter (fun v => (G.qj M M).Reachable c₁ (q v))
 have hU_ne : U.Nonempty := ⟨c₁.out, mem_filter.mpr ⟨mem_univ _, by rw [show q c₁.out = c₁ from c₁.out_eq]⟩⟩
 have hUc_ne : Uᶜ.Nonempty := ⟨c₂.out, mem_compl.mpr fun hm =>
  hnr (by have h := (mem_filter.mp hm).2; rwa [show q c₂.out = c₂ from c₂.out_eq] at h)⟩
 have hcut_ge2 := h2ec U hU_ne hUc_ne
 obtain ⟨e, hecut⟩ := Finset.card_pos.mp (by omega : 0 < (G.q2 U).card); rw [q3] at hecut
 have hreach_edge : ∀ u v : V, ((G.ends e).1 = u /\ (G.ends e).2 = v) \/ ((G.ends e).1 = v /\ (G.ends e).2 = u) ->
   (G.qj M M).Reachable (q u) (q v) := by
  intro u v h12
  by_cases hquv : q u = q v
  . rw [hquv]
  .
   by_cases heM : e ∈ M
   .
    exact Adj.reachable ⟨hquv, e, heM, by
     rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . exact Or.inl ⟨congrArg q h1, congrArg q h2⟩
     . exact Or.inr ⟨congrArg q h1, congrArg q h2⟩⟩
   .
    have hadj : (G.q6 Mᶜ).Adj u v := ⟨e, mem_compl.mpr heM, h12⟩
    exact False.elim (hquv (ConnectedComponent.sound hadj.reachable))
 rcases hecut with ⟨h1U, h2nU⟩ | ⟨h1nU, h2U⟩
 .
  have hr1 := (mem_filter.mp h1U).2
  exact h2nU (mem_filter.mpr ⟨mem_univ _, hr1.trans (hreach_edge _ _ (Or.inl ⟨rfl, rfl⟩))⟩)
 .
  have hr2 := (mem_filter.mp h2U).2
  exact h1nU (mem_filter.mpr ⟨mem_univ _, hr2.trans (hreach_edge _ _ (Or.inr ⟨rfl, rfl⟩))⟩)
lemma q03 {G : MG V E}
  (h2ec : G.q7) {M T₁ T₂ : Finset E} {e₀ : E}
  (hmark_ex : ∃ c : (G.q6 Mᶜ).ConnectedComponent,
   ∃ e ∈ T₁ ∪ T₂, e ∈ G.qx M c) :
  let q := (G.q6 Mᶜ).connectedComponentMk
  let IsMarked : (G.q6 Mᶜ).ConnectedComponent -> Prop :=
   fun c => ∃ e ∈ T₁ ∪ T₂, e ∈ G.qx M c
  ∃ (v₀ v_k : (G.q6 Mᶜ).ConnectedComponent) (Q : (G.qj M M).Walk v₀ v_k),
   (v₀ = q (G.ends e₀).1 \/ v₀ = q (G.ends e₀).2) /\
   IsMarked v_k /\
   Q.IsPath /\
   (∀ c ∈ Q.support.dropLast, ¬ IsMarked c) /\
   (∀ c ∈ Q.support.tail, c ≠ q (G.ends e₀).1 /\ c ≠ q (G.ends e₀).2) := by
 classical
 let q := (G.q6 Mᶜ).connectedComponentMk
 let IsMarked : (G.q6 Mᶜ).ConnectedComponent -> Prop :=
  fun c => ∃ e ∈ T₁ ∪ T₂, e ∈ G.qx M c
 have hex : ∃ n : ℕ, ∃ (v₀ v_k : (G.q6 Mᶜ).ConnectedComponent)
   (Q : (G.qj M M).Walk v₀ v_k),
   Q.length = n /\ Q.IsPath /\ (v₀ = q (G.ends e₀).1 \/ v₀ = q (G.ends e₀).2) /\ IsMarked v_k := by
  obtain ⟨cm, hcm⟩ := hmark_ex; obtain ⟨Q0⟩ := q0l (M := M) h2ec (q (G.ends e₀).1) cm; exact ⟨Q0.bypass.length, q (G.ends e₀).1, cm, Q0.bypass, rfl, Q0.bypass_isPath, Or.inl rfl, hcm⟩
 let n := Nat.find hex
 obtain ⟨v₀, v_k, Q, hlen, hpath, hv0, hvk⟩ := Nat.find_spec hex
 have hmin : ∀ (u w : (G.q6 Mᶜ).ConnectedComponent) (R : (G.qj M M).Walk u w),
   R.IsPath -> (u = q (G.ends e₀).1 \/ u = q (G.ends e₀).2) -> IsMarked w -> n ≤ R.length :=
  fun u w R hRp hu hw => Nat.find_min' hex ⟨u, w, R, rfl, hRp, hu, hw⟩
 have hdrop : ∀ c ∈ Q.support.dropLast, ¬ IsMarked c := by
  intro c hc hcm
  have hcsupp : c ∈ Q.support := List.dropLast_subset _ hc
  have htake_path : (Q.takeUntil c hcsupp).IsPath := by
   refine Walk.IsPath.mk' ?_
   have hnd := hpath.support_nodup
   have happ := congrArg Walk.support (Walk.take_spec Q hcsupp)
   rw [Walk.support_append] at happ; rw [<- happ] at hnd; exact List.Nodup.of_append_left hnd
  have hlt : (Q.takeUntil c hcsupp).length < Q.length := by
   have happ := Walk.take_spec Q hcsupp
   have hlen_app := congrArg Walk.length happ
   rw [Walk.length_append] at hlen_app
   have hpos : 0 < (Q.dropUntil c hcsupp).length := by
    by_contra h0
    have hzero : (Q.dropUntil c hcsupp).length = 0 := by omega
    have heq_cvk : c = v_k := by
     cases hd : Q.dropUntil c hcsupp with
     | nil => rfl
     | cons _ _ => rw [hd] at hzero; simp at hzero
    subst heq_cvk
    have hnd := hpath.support_nodup
    have hlast : Q.support.getLast (Walk.support_ne_nil Q) = c := Walk.getLast_support Q
    have hdl := (List.dropLast_append_getLast (Walk.support_ne_nil Q)).symm
    rw [hlast] at hdl; rw [hdl, List.nodup_append] at hnd; exact hnd.2.2 c hc c (List.mem_singleton_self _) rfl
   omega
  have hge_n := hmin v₀ c (Q.takeUntil c hcsupp) htake_path hv0 hcm
  omega
 have htail : ∀ c ∈ Q.support.tail, c ≠ q (G.ends e₀).1 /\ c ≠ q (G.ends e₀).2 := by
  intro c hc
  have hcsupp : c ∈ Q.support := List.mem_of_mem_tail hc
  have hdrop_path : (Q.dropUntil c hcsupp).IsPath := by
   refine Walk.IsPath.mk' ?_
   have hnd := hpath.support_nodup
   have happ := congrArg Walk.support (Walk.take_spec Q hcsupp)
   rw [Walk.support_append] at happ
   have hlast : (Q.takeUntil c hcsupp).support.getLast (Walk.support_ne_nil _) = c :=
    Walk.getLast_support _
   have hhead : (Q.dropUntil c hcsupp).support = c :: (Q.dropUntil c hcsupp).support.tail := by
    cases Q.dropUntil c hcsupp <;> simp
   have hdl := List.dropLast_append_getLast (Walk.support_ne_nil (Q.takeUntil c hcsupp))
   rw [hlast] at hdl
   have hsup_eq : Q.support = (Q.takeUntil c hcsupp).support.dropLast ++ (Q.dropUntil c hcsupp).support :=
    calc Q.support = (Q.takeUntil c hcsupp).support ++ (Q.dropUntil c hcsupp).support.tail := happ.symm
     _ = ((Q.takeUntil c hcsupp).support.dropLast ++ [c]) ++ (Q.dropUntil c hcsupp).support.tail := by rw [hdl]
     _ = (Q.takeUntil c hcsupp).support.dropLast ++ (Q.dropUntil c hcsupp).support := by
      rw [List.append_assoc, List.singleton_append, <- hhead]
   rw [hsup_eq] at hnd; exact List.Nodup.of_append_right hnd
  have hne_v0 : c ≠ v₀ := by
   cases Q with
   | nil => simp at hc
   | cons _ t =>
    have hnd := hpath.support_nodup
    simp only [Walk.support_cons, List.nodup_cons, List.tail_cons] at hnd hc; exact fun h => hnd.1 (h ▸ hc)
  have hlt : (Q.dropUntil c hcsupp).length < Q.length := by
   have happ := Walk.take_spec Q hcsupp
   have hlen_app := congrArg Walk.length happ
   rw [Walk.length_append] at hlen_app
   have hpos : 0 < (Q.takeUntil c hcsupp).length := by
    by_contra h0
    have hzero : (Q.takeUntil c hcsupp).length = 0 := by omega
    cases ht : Q.takeUntil c hcsupp with
    | nil => exact hne_v0 rfl
    | cons _ _ => rw [ht] at hzero; simp at hzero
   omega
  exact ⟨fun h1 => by have := hmin c v_k (Q.dropUntil c hcsupp) hdrop_path (Or.inl h1) hvk; omega,
      fun h2 => by have := hmin c v_k (Q.dropUntil c hcsupp) hdrop_path (Or.inr h2) hvk; omega⟩
 exact ⟨v₀, v_k, Q, hv0, hvk, hpath, hdrop, htail⟩
structure q08 (G : MG V E) (M T₁ T₂ : Finset E) (e₀ : E) where
 s : V
 z : V
 e_M : E
 PC : Finset E
 PM : Finset E
 b₁ : E -> Bool
 tVal₁ : E -> Bool
 b₂ : E -> Bool
 tVal₂ : E -> Bool
 hs_end : s = (G.ends e₀).1 \/ s = (G.ends e₀).2
 heM_T1 : e_M ∈ T₁
 heM_inc : e_M ∈ G.q0 z
 hPC_Mc : PC ⊆ Mᶜ
 hPM_M : PM ⊆ M
 hb₁ : G.k5 M T₁ b₁ tVal₁
 hb₂ : G.k5 M T₂ b₂ tVal₂
 htVal1_eM : tVal₁ e_M = false
 hPC_b_eq : ∀ e ∈ PC, b₁ e = b₂ e
 hPM_notT : ∀ f ∈ PM, f ∉ T₁ /\ f ∉ T₂ /\ f ≠ e₀
 hPM_same_b : ∀ f ∈ PM, ∃ b0 : Bool,
  (∀ g ∈ PC ∩ G.q0 (G.ends f).1, b₁ g = b0) /\
  (∀ g ∈ PC ∩ G.q0 (G.ends f).2, b₁ g = b0)
 hdeg_s : (PC ∩ G.q0 s).card = 1 /\ (∀ f ∈ PM, f ∉ G.q0 s)
 hdeg_z : (PC ∩ G.q0 z).card = 1 /\
  (∀ g ∈ PC ∩ G.q0 z, b₁ g = false /\ b₂ g = false) /\
  (∀ f ∈ PM, f ∉ G.q0 z)
 hdeg_t : let t := if (G.ends e₀).1 = s then (G.ends e₀).2 else (G.ends e₀).1
  (PC ∩ G.q0 t).card = 0 /\ (∀ f ∈ PM, f ∉ G.q0 t)
 hdeg_other : ∀ v : V, v ≠ s -> v ≠ z ->
  ((∃ f ∈ PM, f ∈ G.q0 v) -> (PC ∩ G.q0 v).card = 1) /\
  ((∀ f ∈ PM, f ∉ G.q0 v) ->
   (PC ∩ G.q0 v).card = 0 \/
   ((PC ∩ G.q0 v).card = 2 /\ ∀ m ∈ M, m ∈ G.q0 v -> m ∉ T₁ /\ m ∉ T₂))
 hPC_safe : ∀ e ∈ PC,
  (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 = (G.q6 Mᶜ).connectedComponentMk z \/
  (∀ te ∈ T₁, te ∉ G.qx M ((G.q6 Mᶜ).connectedComponentMk (G.ends e).1))
 hPM_safe : ∀ f ∈ PM, ∀ v : V, f ∈ G.q0 v ->
  (G.q6 Mᶜ).connectedComponentMk v = (G.q6 Mᶜ).connectedComponentMk z \/
  (∀ te ∈ T₁, te ∉ G.qx M ((G.q6 Mᶜ).connectedComponentMk v))
 hs_safe : (G.q6 Mᶜ).connectedComponentMk s = (G.q6 Mᶜ).connectedComponentMk z \/
  (∀ te ∈ T₁, te ∉ G.qx M ((G.q6 Mᶜ).connectedComponentMk s))
omit [Fintype V] in
lemma j4 {G : MG V E} {M T : Finset E}
  (hT_nl : ∀ e ∈ T, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)
  {c : (G.q6 Mᶜ).ConnectedComponent}
  (hiso : ∀ e ∈ T, e ∉ G.qx M c)
  {v : V} (hv : (G.q6 Mᶜ).connectedComponentMk v = c) :
  ∀ e ∈ T, e ∉ G.q0 v := by
 intro e heT hev
 apply hiso e heT
 simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]
 have hnl := hT_nl e heT
 rcases (q1 G v e).mp hev with h1 | h2
 . exact Or.inl ⟨(congrArg _ h1).trans hv, fun h => hnl ((congrArg _ h1).trans (hv.trans h.symm))⟩
 . exact Or.inr ⟨fun h => hnl (h.trans (hv.symm.trans (congrArg _ h2).symm)), (congrArg _ h2).trans hv⟩
omit [Fintype V] in
lemma zf {G : MG V E} {M : Finset E} {c : (G.q6 Mᶜ).ConnectedComponent}
  {e : E} (heMc : e ∈ Mᶜ) (h1c : (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 = c)
  {v : V} (hev : e ∈ G.q0 v) :
  (G.q6 Mᶜ).connectedComponentMk v = c :=
 (qg heMc hev).1.symm.trans h1c
lemma q0d {G : MG V E} (hcubic : G.qv)
  {M T₁ T₂ : Finset E} (hM_pm : G.IsPerfectMatching M)
  (hT1M : T₁ ⊆ M) (hT2M : T₂ ⊆ M) (_hdisjT : Disjoint T₁ T₂)
  (hT1_nl : ∀ e ∈ T₁, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)
  (hT2_nl : ∀ e ∈ T₂, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)
  {v_a v_k : (G.q6 Mᶜ).ConnectedComponent}
  (Q : (G.qj M M).Walk v_a v_k)
  (hQ_path : Q.IsPath)
  (hvk_marked : ∃ e ∈ T₁ ∪ T₂, e ∈ G.qx M v_k)
  (hQ_drop : ∀ c ∈ Q.support.dropLast, ¬ ∃ e ∈ T₁ ∪ T₂, e ∈ G.qx M c)
  (S_a : Finset V) (hSa_ne : S_a.Nonempty)
  (hSa_c : ∀ v ∈ S_a, (G.q6 Mᶜ).connectedComponentMk v = v_a)
  (hSa_notT : ∀ v ∈ S_a, ∀ e ∈ T₁ ∪ T₂, e ∉ G.q0 v)
  (hSa_disj_tail : ∀ v ∈ S_a, ∀ m ∈ M, m ∈ G.q0 v ->
   (G.q6 Mᶜ).connectedComponentMk (G.ends m).1 ∉ Q.support.tail /\
   (G.q6 Mᶜ).connectedComponentMk (G.ends m).2 ∉ Q.support.tail) :
  let q := (G.q6 Mᶜ).connectedComponentMk
  ∃ (s z : V) (e_M : E) (PC PM : Finset E),
   s ∈ S_a /\ q z = v_k /\ e_M ∈ T₁ ∪ T₂ /\ e_M ∈ G.q0 z /\
   PC ⊆ Mᶜ /\ PM ⊆ M /\
   (∀ e ∈ PC, q (G.ends e).1 ∈ Q.support) /\
   (∀ f ∈ PM, f ∉ T₁ ∪ T₂ /\ q (G.ends f).1 ∈ Q.support /\ q (G.ends f).2 ∈ Q.support /\
    q (G.ends f).1 ≠ q (G.ends f).2) /\
   (PC ∩ G.q0 s).card = 1 /\ (∀ f ∈ PM, f ∉ G.q0 s) /\
   (PC ∩ G.q0 z).card = 1 /\ (∀ f ∈ PM, f ∉ G.q0 z) /\
   (∀ v ∈ S_a, v ≠ s -> (PC ∩ G.q0 v).card = 0 /\ (∀ f ∈ PM, f ∉ G.q0 v)) /\
   (∀ v : V, v ≠ s -> v ≠ z ->
    ((∃ f ∈ PM, f ∈ G.q0 v) -> (PC ∩ G.q0 v).card = 1) /\
    ((∀ f ∈ PM, f ∉ G.q0 v) ->
     (PC ∩ G.q0 v).card = 0 \/
     ((PC ∩ G.q0 v).card = 2 /\ ∀ m ∈ M, m ∈ G.q0 v -> m ∉ T₁ ∪ T₂))) /\
   (∀ (TA TB : Finset E), TA ∪ TB = T₁ ∪ T₂ -> Disjoint TA TB -> e_M ∈ TA ->
    ∀ (b₁ tVal₁ b₂ tVal₂ : E -> Bool),
     G.k5 M TA b₁ tVal₁ -> G.k5 M TB b₂ tVal₂ ->
     ∃ (b₁' tVal₁' b₂' tVal₂' : E -> Bool),
      G.k5 M TA b₁' tVal₁' /\ G.k5 M TB b₂' tVal₂' /\
      tVal₁' e_M = false /\
      (∀ e ∈ PC, b₁' e = b₂' e) /\
      (∀ g ∈ PC ∩ G.q0 z, b₁' g = false /\ b₂' g = false) /\
      (∀ f ∈ PM, ∃ b0 : Bool,
       (∀ g ∈ PC ∩ G.q0 (G.ends f).1, b₁' g = b0) /\
       (∀ g ∈ PC ∩ G.q0 (G.ends f).2, b₁' g = b0)) /\
      (∀ e ∈ Mᶜ, q (G.ends e).1 ∉ Q.support ->
       (∀ te ∈ TA ∪ TB, te ∉ G.qx M (q (G.ends e).1)) ->
       b₁' e = b₁ e /\ b₂' e = b₂ e)) := by
 classical
 let q := (G.q6 Mᶜ).connectedComponentMk
 induction Q generalizing S_a with
 | @nil u =>
  let Bad : Finset V := Finset.univ.filter (fun v => q v = u /\ ∃ e ∈ T₁ ∪ T₂, e ∈ G.q0 v)
  have hBad_ne : Bad.Nonempty := by
   obtain ⟨e, heT, hecut⟩ := hvk_marked; simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff] at hecut; rcases hecut with ⟨h1, _⟩ | ⟨_, h2⟩
   . exact ⟨(G.ends e).1, mem_filter.mpr ⟨mem_univ _, h1, e, heT, (q1 _ _ _).mpr (Or.inl rfl)⟩⟩
   . exact ⟨(G.ends e).2, mem_filter.mpr ⟨mem_univ _, h2, e, heT, (q1 _ _ _).mpr (Or.inr rfl)⟩⟩
  have hdisj_SB : Disjoint S_a Bad := by
   rw [Finset.disjoint_left]; intro v hvS hvB; obtain ⟨_, e, heT, hev⟩ := (mem_filter.mp hvB).2; exact hSa_notT v hvS e heT hev
  obtain ⟨s, z, P, hsS, hzB, hPMc, hPc, hdegs, hdegz, hdegoth, hprop⟩ :=
   jg hdisj_SB hSa_ne hBad_ne hSa_c (fun v hv => (mem_filter.mp hv).2.1)
  obtain ⟨hz_c, e_M, heM_T, heM_z⟩ := (mem_filter.mp hzB).2; refine ⟨s, z, e_M, P, ∅, hsS, hz_c, heM_T, heM_z, hPMc, empty_subset M,
   fun e he => by simp [hPc e he],
   by simp, hdegs, by simp, hdegz, by simp,
   fun v hvS hvs => ⟨by
    have hvz : v ≠ z := fun h => Finset.disjoint_left.mp hdisj_SB hvS (h ▸ hzB)
    rcases hdegoth v hvs hvz with h0 | ⟨_, hnotS, _⟩
    . exact h0
    . exact False.elim (hnotS hvS), by simp⟩,
   fun v hvs hvz => ⟨by simp, fun _ => by
    rcases hdegoth v hvs hvz with h0 | ⟨h2, _, hnotB⟩
    . exact Or.inl h0
    .
     refine Or.inr ⟨h2, fun m _ hmv hmT => hnotB ?_⟩
     obtain ⟨f0, hf0⟩ := Finset.card_pos.mp (by omega : 0 < (P ∩ G.q0 v).card); obtain ⟨hf0P, hf0v⟩ := mem_inter.mp hf0; exact mem_filter.mpr ⟨mem_univ _, zf (hPMc hf0P) (hPc f0 hf0P) hf0v, m, hmT, hmv⟩⟩,
   ?_⟩
  intro TA TB hTAB _ heM_TA b₁ tVal₁ b₂ tVal₂ hb₁ hb₂
  let K1 : (G.q6 Mᶜ).ConnectedComponent -> Prop := fun c => (G.qj M TA).Reachable u c
  have hK1_cl : ∀ e ∈ TA, K1 (q (G.ends e).1) ↔ K1 (q (G.ends e).2) := by
   intro e he
   have hnl : q (G.ends e).1 ≠ q (G.ends e).2 := by
    have h12 : e ∈ T₁ ∪ T₂ := hTAB ▸ Finset.mem_union_left _ he
    exact (mem_union.mp h12).elim (hT1_nl e) (hT2_nl e)
   have hadj : (G.qj M TA).Adj (q (G.ends e).1) (q (G.ends e).2) := ⟨hnl, e, he, Or.inl ⟨rfl, rfl⟩⟩
   exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  let b₁' : E -> Bool := if tVal₁ e_M then
   (fun e => if K1 (q (G.ends e).1) then !(b₁ e) else b₁ e) else b₁
  let tVal₁' : E -> Bool := if tVal₁ e_M then
   (fun e => if K1 (q (G.ends e).1) then !(tVal₁ e) else tVal₁ e) else tVal₁
  have hb₁' : G.k5 M TA b₁' tVal₁' := by
   dsimp only [b₁', tVal₁']; split_ifs
   . exact kj hb₁ K1 hK1_cl
   . exact hb₁
  have htVal1_eM : tVal₁' e_M = false := by
   have hKeM : K1 (q (G.ends e_M).1) := by
    rcases (q1 G z e_M).mp heM_z with h1 | h2
    . rw [h1, hz_c]
    . exact (hK1_cl e_M heM_TA).mpr (by rw [h2, hz_c])
   dsimp only [tVal₁']
   cases ht : tVal₁ e_M
   . simp [ht]
   . simp [ht, hKeM]
  obtain ⟨g_z, hgz_eq⟩ := card_eq_one.mp hdegz
  have hgz_mem : g_z ∈ P ∩ G.q0 z := hgz_eq.symm ▸ mem_singleton_self g_z
  let K2 : (G.q6 Mᶜ).ConnectedComponent -> Prop := fun c => (G.qj M TB).Reachable u c
  have hK2_cl : ∀ e ∈ TB, K2 (q (G.ends e).1) ↔ K2 (q (G.ends e).2) := by
   intro e he
   have hnl : q (G.ends e).1 ≠ q (G.ends e).2 := by
    have h12 : e ∈ T₁ ∪ T₂ := hTAB ▸ Finset.mem_union_right _ he
    exact (mem_union.mp h12).elim (hT1_nl e) (hT2_nl e)
   have hadj : (G.qj M TB).Adj (q (G.ends e).1) (q (G.ends e).2) := ⟨hnl, e, he, Or.inl ⟨rfl, rfl⟩⟩
   exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  let b₂' : E -> Bool := if b₂ g_z then
   (fun e => if K2 (q (G.ends e).1) then !(b₂ e) else b₂ e) else b₂
  let tVal₂' : E -> Bool := if b₂ g_z then
   (fun e => if K2 (q (G.ends e).1) then !(tVal₂ e) else tVal₂ e) else tVal₂
  have hb₂' : G.k5 M TB b₂' tVal₂' := by
   dsimp only [b₂', tVal₂']; split_ifs
   . exact kj hb₂ K2 hK2_cl
   . exact hb₂
  have hgz_b1 : b₁' g_z = false := by
   have heM_M : e_M ∈ M := by
    rcases mem_union.mp heM_T with h | h; exact hT1M h; exact hT2M h
   have hMc_card : (Mᶜ ∩ G.q0 z).card = 2 := by
    have hdisj : Disjoint (M ∩ G.q0 z) (Mᶜ ∩ G.q0 z) :=
     disjoint_compl_right.mono inter_subset_left inter_subset_left
    have hunion : (M ∩ G.q0 z) ∪ (Mᶜ ∩ G.q0 z) = G.q0 z := by
     rw [<- union_inter_distrib_right, union_compl, univ_inter]
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hM_pm z, hcubic z] at hc; omega
   obtain ⟨f₁, f₂, hf12, hMc_eq⟩ := card_eq_two.mp hMc_card
   have hgz_in : g_z ∈ Mᶜ ∩ G.q0 z := mem_inter.mpr ⟨hPMc (mem_inter.mp hgz_mem).1, (mem_inter.mp hgz_mem).2⟩
   rw [hMc_eq, mem_insert, mem_singleton] at hgz_in
   have hf1_m := mem_inter.mp (hMc_eq.symm ▸ mem_insert_self f₁ {f₂})
   have hf2_m := mem_inter.mp (hMc_eq.symm ▸ mem_insert_of_mem (mem_singleton_self f₂))
   have hin := (hb₁' z e_M heM_M heM_z f₁ f₂ hf1_m.1 hf2_m.1 hf1_m.2 hf2_m.2 hf12).2 heM_TA
   rcases hgz_in with rfl | rfl
   . exact hin.1.trans htVal1_eM
   . exact hin.2.trans htVal1_eM
  have hgz_b2 : b₂' g_z = false := by
   have hKgz : K2 (q (G.ends g_z).1) := by
    dsimp only [q]; rw [hPc g_z (mem_inter.mp hgz_mem).1]
   dsimp only [b₂']
   cases hb : b₂ g_z
   . simp [hb]
   . simp [hb, hKgz]
  have hP_eq : ∀ e ∈ P, b₁' e = b₂' e := by
   refine hprop (fun e => b₁' e = b₂' e) ?_ ?_
   .
    intro v hv2 f₁ hf1 f₂ hf2
    by_cases hf12 : f₁ = f₂
    . rw [hf12]
    .
     have hvs : v ≠ s := fun h => by rw [h, hdegs] at hv2; omega
     have hvz : v ≠ z := fun h => by rw [h, hdegz] at hv2; omega
     obtain ⟨m, hm_eq⟩ := card_eq_one.mp (hM_pm v)
     have hm_mem := mem_inter.mp (hm_eq.symm ▸ mem_singleton_self m)
     have hmNotT : m ∉ T₁ ∪ T₂ := by
      rcases hdegoth v hvs hvz with h0 | ⟨_, _, hnotB⟩
      . omega
      .
       intro hmT; apply hnotB
       exact mem_filter.mpr ⟨mem_univ _,
        zf (hPMc (mem_inter.mp hf1).1) (hPc f₁ (mem_inter.mp hf1).1) (mem_inter.mp hf1).2,
        m, hmT, hm_mem.2⟩
     have hmNotA : m ∉ TA := fun h => hmNotT (hTAB ▸ Finset.mem_union_left _ h)
     have hmNotB : m ∉ TB := fun h => hmNotT (hTAB ▸ Finset.mem_union_right _ h)
     have h1 := (hb₁' v m hm_mem.1 hm_mem.2 f₁ f₂ (hPMc (mem_inter.mp hf1).1) (hPMc (mem_inter.mp hf2).1)
      (mem_inter.mp hf1).2 (mem_inter.mp hf2).2 hf12).1 hmNotA
     have h2 := (hb₂' v m hm_mem.1 hm_mem.2 f₁ f₂ (hPMc (mem_inter.mp hf1).1) (hPMc (mem_inter.mp hf2).1)
      (mem_inter.mp hf1).2 (mem_inter.mp hf2).2 hf12).1 hmNotB
     revert h1 h2
     generalize b₁' f₁ = x1; generalize b₁' f₂ = x2; generalize b₂' f₁ = y1; generalize b₂' f₂ = y2
     cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> decide
   .
    intro g hg
    rw [hgz_eq, mem_singleton] at hg; subst hg; exact hgz_b1.trans hgz_b2.symm
  have hno_touch_iso : ∀ e ∈ Mᶜ, q (G.ends e).1 ∉ (@Walk.nil _ (G.qj M M) u).support ->
    (∀ te ∈ TA ∪ TB, te ∉ G.qx M (q (G.ends e).1)) -> b₁' e = b₁ e /\ b₂' e = b₂ e := by
   intro e _ hne hiso
   have hne_u : q (G.ends e).1 ≠ u := by simpa using hne
   have hnotK1 : ¬ K1 (q (G.ends e).1) := fun ⟨p⟩ => by
    cases p with
    | nil => exact hne_u rfl
    | @cons x y _ hxy tail =>
     have hlast : ∃ a, (G.qj M TA).Adj a (q (G.ends e).1) := by
      cases hrev : (Walk.cons hxy tail).reverse with
      | nil => have hlen := congrArg Walk.length hrev; simp at hlen
      | @cons _ a _ hca _ => exact ⟨a, hca.symm⟩
     obtain ⟨a, hnea, te, hteA, h12⟩ := hlast
     apply hiso te (Finset.mem_union_left _ hteA)
     simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . exact Or.inr ⟨fun h => hnea (h1.symm.trans h), h2⟩
     . exact Or.inl ⟨h1, fun h => hnea (h2.symm.trans h)⟩
   have hnotK2 : ¬ K2 (q (G.ends e).1) := fun ⟨p⟩ => by
    cases p with
    | nil => exact hne_u rfl
    | @cons x y _ hxy tail =>
     have hlast : ∃ a, (G.qj M TB).Adj a (q (G.ends e).1) := by
      cases hrev : (Walk.cons hxy tail).reverse with
      | nil => have hlen := congrArg Walk.length hrev; simp at hlen
      | @cons _ a _ hca _ => exact ⟨a, hca.symm⟩
     obtain ⟨a, hnea, te, hteB, h12⟩ := hlast
     apply hiso te (Finset.mem_union_right _ hteB)
     simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . exact Or.inr ⟨fun h => hnea (h1.symm.trans h), h2⟩
     . exact Or.inl ⟨h1, fun h => hnea (h2.symm.trans h)⟩
   exact ⟨by dsimp only [b₁']; split_ifs <;> simp [hnotK1], by dsimp only [b₂']; split_ifs <;> simp [hnotK2]⟩
  exact ⟨b₁', tVal₁', b₂', tVal₂', hb₁', hb₂', htVal1_eM, hP_eq,
   fun g hg => by rw [hgz_eq, mem_singleton] at hg; subst hg; exact ⟨hgz_b1, hgz_b2⟩,
   by simp, hno_touch_iso⟩
 | @cons va vb vk hadj tail ih =>
  have hnd := hQ_path.support_nodup
  simp only [Walk.support_cons, List.nodup_cons] at hnd
  have hva_not_tail : va ∉ tail.support := hnd.1
  have htail_path : tail.IsPath := Walk.IsPath.mk' hnd.2
  have hva_iso : ∀ e ∈ T₁ ∪ T₂, e ∉ G.qx M va := by
   have hmem_dl : va ∈ (Walk.cons hadj tail).support.dropLast := by
    rw [Walk.support_cons]
    cases hts : tail.support with
    | nil => exact False.elim (Walk.support_ne_nil tail hts)
    | cons _ _ => simp
   exact fun e he hc => hQ_drop va hmem_dl ⟨e, he, hc⟩
  have htail_drop : ∀ c ∈ tail.support.dropLast, ¬ ∃ e ∈ T₁ ∪ T₂, e ∈ G.qx M c := by
   intro c hc
   apply hQ_drop c
   rw [Walk.support_cons]
   cases hts : tail.support with
   | nil => rw [hts] at hc; simp at hc
   | cons _ _ =>
    rw [hts] at hc; simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.mem_cons]; exact Or.inr hc
  have ⟨hvab, f, hfM, hf12⟩ := hadj
  let u_a : V := if q (G.ends f).1 = va then (G.ends f).1 else (G.ends f).2
  let w_b : V := if q (G.ends f).1 = va then (G.ends f).2 else (G.ends f).1
  have hua_q : q u_a = va := by
   dsimp only [u_a]; split_ifs with h1
   . exact h1
   .
    rcases hf12 with ⟨h, _⟩ | ⟨_, h⟩
    . exact False.elim (h1 h)
    . exact h
  have hwb_q : q w_b = vb := by
   dsimp only [w_b]; split_ifs with h1
   .
    rcases hf12 with ⟨_, h2⟩ | ⟨h2, _⟩
    . exact h2
    . exact False.elim (hvab (h1.symm.trans h2))
   .
    rcases hf12 with ⟨h, _⟩ | ⟨h2, _⟩
    . exact False.elim (h1 h)
    . exact h2
  have hf_inc_ua : f ∈ G.q0 u_a := by
   dsimp only [u_a]; split_ifs <;> exact (q1 _ _ _).mpr (by tauto)
  have hf_inc_wb : f ∈ G.q0 w_b := by
   dsimp only [w_b]; split_ifs <;> exact (q1 _ _ _).mpr (by tauto)
  have hf_ends_eq : ∀ v : V, f ∈ G.q0 v ↔ v = u_a \/ v = w_b := by
   intro v; rw [q1]; dsimp only [u_a, w_b]; split_ifs <;> tauto
  have hf_notT : f ∉ T₁ ∪ T₂ := by
   intro hfT; apply hva_iso f hfT; simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; rcases hf12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . exact Or.inl ⟨h1, fun h => hvab (h.symm.trans h2)⟩
   . exact Or.inr ⟨fun h => hvab (h.symm.trans h1), h2⟩
  have hwb_notT : ∀ e ∈ T₁ ∪ T₂, e ∉ G.q0 w_b := by
   intro e heT hewb
   have heM : e ∈ M := (mem_union.mp heT).elim (fun h => hT1M h) (fun h => hT2M h)
   obtain ⟨m, hm_eq⟩ := card_eq_one.mp (hM_pm w_b)
   have h1 : f = m := mem_singleton.mp (hm_eq ▸ mem_inter.mpr ⟨hfM, hf_inc_wb⟩)
   have h2 : e = m := mem_singleton.mp (hm_eq ▸ mem_inter.mpr ⟨heM, hewb⟩)
   exact hf_notT ((h1.trans h2.symm) ▸ heT)
  have hua_not_Sa : u_a ∉ S_a := by
   intro huaS
   have hdt := hSa_disj_tail u_a huaS f hfM hf_inc_ua
   have hvb_tail : vb ∈ (Walk.cons hadj tail).support.tail := by
    simp [Walk.support_cons, Walk.start_mem_support]
   rcases hf12 with ⟨_, h2⟩ | ⟨h1, _⟩
   . exact hdt.2 (h2.symm ▸ hvb_tail)
   . exact hdt.1 (h1.symm ▸ hvb_tail)
  have hdisj_Sa_ua : Disjoint S_a {u_a} := disjoint_singleton_right.mpr hua_not_Sa
  obtain ⟨s, u_a', Pa, hsS, hua'_mem, hPaMc, hPac, hdegs_a, hdegua_a, hdegoth_a, hprop_a⟩ :=
   jg hdisj_Sa_ua hSa_ne (Finset.singleton_nonempty u_a) hSa_c
    (fun v hv => (mem_singleton.mp hv) ▸ hua_q)
  have hua'_eq : u_a' = u_a := mem_singleton.mp hua'_mem
  subst hua'_eq
  have hSb_disj_tail : ∀ v ∈ ({w_b} : Finset V), ∀ m ∈ M, m ∈ G.q0 v ->
    q (G.ends m).1 ∉ tail.support.tail /\ q (G.ends m).2 ∉ tail.support.tail := by
   intro v hv m hmM hmv; rw [mem_singleton] at hv; subst hv; obtain ⟨m0, hm0_eq⟩ := card_eq_one.mp (hM_pm w_b)
   have hmf : m = f :=
    (mem_singleton.mp (hm0_eq ▸ mem_inter.mpr ⟨hmM, hmv⟩)).trans
    (mem_singleton.mp (hm0_eq ▸ mem_inter.mpr ⟨hfM, hf_inc_wb⟩)).symm
   subst m
   have hvb_not_tail : vb ∉ tail.support.tail := by
    cases tail with
    | nil => simp
    | cons _ t' =>
     have hnd2 := htail_path.support_nodup
     simp only [Walk.support_cons, List.nodup_cons] at hnd2; exact hnd2.1
   have hva_not_tail2 : va ∉ tail.support.tail := fun h => hva_not_tail (List.mem_of_mem_tail h)
   rcases hf12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
   .
    exact ⟨fun h => hva_not_tail2 (by dsimp only [q] at h; rw [h1] at h; exact h),
        fun h => hvb_not_tail (by dsimp only [q] at h; rw [h2] at h; exact h)⟩
   .
    exact ⟨fun h => hvb_not_tail (by dsimp only [q] at h; rw [h1] at h; exact h),
        fun h => hva_not_tail2 (by dsimp only [q] at h; rw [h2] at h; exact h)⟩
  obtain ⟨s', z, e_M, PC', PM', hs'Sb, hz_q, heM_T, heM_z, hPC'Mc, hPM'M, hPC'supp, hPM'props,
   hdegs', hPM'ns', hdegz', hPM'nz', _, hdegoth', halign'⟩ :=
   ih htail_path hvk_marked htail_drop {w_b} (Finset.singleton_nonempty w_b)
    (fun v hv => (mem_singleton.mp hv) ▸ hwb_q)
    (fun v hv => (mem_singleton.mp hv) ▸ hwb_notT)
    hSb_disj_tail
  have hs'_eq : s' = w_b := mem_singleton.mp hs'Sb
  subst hs'_eq
  have hPa_not_inc : ∀ v : V, q v ≠ va -> Pa ∩ G.q0 v = ∅ := by
   intro v hqv; ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]; intro hePa hev; exact hqv (zf (hPaMc hePa) (hPac e hePa) hev)
  have hPC'_not_inc : ∀ v : V, q v = va -> PC' ∩ G.q0 v = ∅ := by
   intro v hqv; ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]; intro hePC' hev
   have h1 : q (G.ends e).1 = va := (qg (hPC'Mc hePC') hev).1.trans hqv
   exact hva_not_tail (h1 ▸ hPC'supp e hePC')
  have hPM'_not_inc_va : ∀ v : V, q v = va -> ∀ f' ∈ PM', f' ∉ G.q0 v := by
   intro v hqv f' hf'PM hf'v; obtain ⟨_, h1s, h2s, _⟩ := hPM'props f' hf'PM; rcases (q1 G v f').mp hf'v with h1 | h2
   . exact hva_not_tail ((congrArg q h1).trans hqv ▸ h1s)
   . exact hva_not_tail ((congrArg q h2).trans hqv ▸ h2s)
  have hdisj_Pa_PC' : Disjoint Pa PC' := by
   rw [Finset.disjoint_left]; intro e hePa hePC'; exact hva_not_tail ((hPac e hePa) ▸ hPC'supp e hePC')
  have hPC_inc_va : ∀ v : V, q v = va -> (Pa ∪ PC') ∩ G.q0 v = Pa ∩ G.q0 v := by
   intro v hqv; rw [union_inter_distrib_right, hPC'_not_inc v hqv, union_empty]
  have hPC_inc_ne_va : ∀ v : V, q v ≠ va -> (Pa ∪ PC') ∩ G.q0 v = PC' ∩ G.q0 v := by
   intro v hqv; rw [union_inter_distrib_right, hPa_not_inc v hqv, empty_union]
  have hsq : q s = va := hSa_c s hsS
  have hzq_ne : q z ≠ va := fun h => by
   have h1 : vk = va := hz_q.symm.trans h
   exact hva_not_tail (h1 ▸ Walk.end_mem_support tail)
  have hwb_ne : q w_b ≠ va := hwb_q ▸ hvab.symm
  have hne_s_ua : s ≠ u_a := fun h => hua_not_Sa (h ▸ hsS)
  have hne_s_wb : s ≠ w_b := fun h => hwb_ne (h ▸ hsq)
  have hne_z_ua : z ≠ u_a := fun h => hzq_ne (h ▸ hua_q)
  have hne_z_wb : z ≠ w_b := fun h => hwb_notT e_M heM_T (h ▸ heM_z)
  refine ⟨s, z, e_M, Pa ∪ PC', insert f PM', hsS, hz_q, heM_T, heM_z,
   union_subset hPaMc hPC'Mc, Finset.insert_subset hfM hPM'M,
   fun e he => (mem_union.mp he).elim
    (fun h => by change _ ∈ va :: tail.support; rw [hPac e h]; exact List.mem_cons_self)
    (fun h => by change _ ∈ va :: tail.support; exact List.mem_cons_of_mem _ (hPC'supp e h)),
   fun g hg => by
    rcases mem_insert.mp hg with rfl | hg'
    .
     refine ⟨hf_notT, ?_, ?_, ?_⟩
     .
      change _ ∈ va :: tail.support
      rcases hf12 with ⟨h1, _⟩ | ⟨h1, _⟩
      . rw [h1]; exact List.mem_cons_self
      . rw [h1]; exact List.mem_cons_of_mem _ (Walk.start_mem_support tail)
     .
      change _ ∈ va :: tail.support
      rcases hf12 with ⟨_, h2⟩ | ⟨_, h2⟩
      . rw [h2]; exact List.mem_cons_of_mem _ (Walk.start_mem_support tail)
      . rw [h2]; exact List.mem_cons_self
     .
      rcases hf12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      . rw [h1, h2]; exact hvab
      . rw [h1, h2]; exact hvab.symm
    .
     obtain ⟨h1, h2, h3, h4⟩ := hPM'props g hg'
     exact ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, h4⟩,
   by rw [hPC_inc_va s hsq]; exact hdegs_a,
   fun g hg => (mem_insert.mp hg).elim
    (fun h => h ▸ fun hfs => (hf_ends_eq s).mp hfs |>.elim hne_s_ua hne_s_wb)
    (fun hg' => hPM'_not_inc_va s hsq g hg'),
   by rw [hPC_inc_ne_va z hzq_ne]; exact hdegz',
   fun g hg => (mem_insert.mp hg).elim
    (fun h => h ▸ fun hfz => (hf_ends_eq z).mp hfz |>.elim hne_z_ua hne_z_wb)
    (fun hg' => hPM'nz' g hg'),
   fun v hvS hvs => by
    have hvq : q v = va := hSa_c v hvS
    have hvua : v ≠ u_a := fun h => hua_not_Sa (h ▸ hvS)
    have hvwb : v ≠ w_b := fun h => hwb_ne (h ▸ hvq)
    refine ⟨by
     rw [hPC_inc_va v hvq]; rcases hdegoth_a v hvs hvua with h0 | ⟨_, hnotS, _⟩
     . exact h0
     . exact False.elim (hnotS hvS),
     fun g hg => (mem_insert.mp hg).elim
      (fun h => h ▸ fun hfv => (hf_ends_eq v).mp hfv |>.elim hvua hvwb)
      (fun hg' => hPM'_not_inc_va v hvq g hg')⟩,
   fun v hvs hvz => by
    by_cases hvq : q v = va
    .
     rw [hPC_inc_va v hvq]
     constructor
     .
      rintro ⟨g, hgPM, hgv⟩
      rcases mem_insert.mp hgPM with rfl | hg'
      .
       rcases (hf_ends_eq v).mp hgv with rfl | rfl
       . exact hdegua_a
       . exact False.elim (hwb_ne hvq)
      . exact False.elim (hPM'_not_inc_va v hvq g hg' hgv)
     .
      intro hnoPM
      have hvua : v ≠ u_a := fun h => hnoPM f (mem_insert_self f PM') (h ▸ hf_inc_ua)
      rcases hdegoth_a v hvs hvua with h0 | ⟨h2, _, _⟩
      . exact Or.inl h0
      .
       exact Or.inr ⟨h2, fun m _ hmv hmT =>
        j4
         (fun e he => (mem_union.mp he).elim (hT1_nl e) (hT2_nl e))
         hva_iso hvq m hmT hmv⟩
    .
     rw [hPC_inc_ne_va v hvq]
     by_cases hvwb : v = w_b
     .
      subst hvwb
      exact ⟨fun _ => hdegs', fun hno => False.elim (hno f (mem_insert_self f PM') hf_inc_wb)⟩
     .
      have hnfv : f ∉ G.q0 v := fun hfv =>
       (hf_ends_eq v).mp hfv |>.elim (fun h => hvq (h ▸ hua_q)) hvwb
      have hex_iff : (∃ g ∈ insert f PM', g ∈ G.q0 v) ↔ (∃ g ∈ PM', g ∈ G.q0 v) := by
       constructor
       .
        rintro ⟨g, hg, hgv⟩; rcases mem_insert.mp hg with rfl | hg'
        . exact False.elim (hnfv hgv)
        . exact ⟨g, hg', hgv⟩
       . rintro ⟨g, hg, hgv⟩; exact ⟨g, mem_insert_of_mem hg, hgv⟩
      exact ⟨fun h => (hdegoth' v hvwb hvz).1 (hex_iff.mp h),
          fun h => (hdegoth' v hvwb hvz).2 (fun g hg hgv => h g (mem_insert_of_mem hg) hgv)⟩,
   ?_⟩
  intro TA TB hTAB hdisjAB heM_TA b₁ tVal₁ b₂ tVal₂ hb₁ hb₂; obtain ⟨b₁', tVal₁', b₂', tVal₂', hb₁', hb₂', htVal1_eM, hPC'_eq, hgz', hPM'_same, hno_touch'⟩ :=
   halign' TA TB hTAB hdisjAB heM_TA b₁ tVal₁ b₂ tVal₂ hb₁ hb₂
  obtain ⟨g_exit, hgex_eq⟩ := card_eq_one.mp hdegua_a
  have hgex_mem := mem_inter.mp (hgex_eq.symm ▸ mem_singleton_self g_exit)
  obtain ⟨g_entry, hgen_eq⟩ := card_eq_one.mp hdegs'
  have hgen_mem := mem_inter.mp (hgen_eq.symm ▸ mem_singleton_self g_entry)
  have hva_closed_TA : ∀ e ∈ TA, (q (G.ends e).1 = va) ↔ (q (G.ends e).2 = va) := by
   intro e heA
   have heT : e ∈ T₁ ∪ T₂ := hTAB ▸ Finset.mem_union_left _ heA
   have hnl : q (G.ends e).1 ≠ q (G.ends e).2 := (mem_union.mp heT).elim (hT1_nl e) (hT2_nl e)
   have h1 : q (G.ends e).1 ≠ va := fun h => hva_iso e heT (by
    simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; exact Or.inl ⟨h, fun h2 => hnl (h.trans h2.symm)⟩)
   have h2 : q (G.ends e).2 ≠ va := fun h => hva_iso e heT (by
    simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; exact Or.inr ⟨fun h1 => hnl (h1.trans h.symm), h⟩)
   exact iff_of_false h1 h2
  have hva_closed_TB : ∀ e ∈ TB, (q (G.ends e).1 = va) ↔ (q (G.ends e).2 = va) := by
   intro e heB
   have heT : e ∈ T₁ ∪ T₂ := hTAB ▸ Finset.mem_union_right _ heB
   have hnl : q (G.ends e).1 ≠ q (G.ends e).2 := (mem_union.mp heT).elim (hT1_nl e) (hT2_nl e)
   have h1 : q (G.ends e).1 ≠ va := fun h => hva_iso e heT (by
    simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; exact Or.inl ⟨h, fun h2 => hnl (h.trans h2.symm)⟩)
   have h2 : q (G.ends e).2 ≠ va := fun h => hva_iso e heT (by
    simp only [qx, Set.mem_ofPred_eq, ConnectedComponent.mem_supp_iff]; exact Or.inr ⟨fun h1 => hnl (h1.trans h.symm), h⟩)
   exact iff_of_false h1 h2
  let flip2 : Bool := b₁' g_exit != b₂' g_exit
  let b₂_mid : E -> Bool := if flip2 then (fun e => if q (G.ends e).1 = va then !(b₂' e) else b₂' e) else b₂'
  let tVal₂_mid : E -> Bool := if flip2 then (fun e => if q (G.ends e).1 = va then !(tVal₂' e) else tVal₂' e) else tVal₂'
  have hb₂_mid : G.k5 M TB b₂_mid tVal₂_mid := by
   dsimp only [b₂_mid, tVal₂_mid]; split_ifs
   . exact kj hb₂' (fun c => c = va) hva_closed_TB
   . exact hb₂'
  let flip12 : Bool := b₁' g_exit != b₁' g_entry
  let b₁'' : E -> Bool := if flip12 then (fun e => if q (G.ends e).1 = va then !(b₁' e) else b₁' e) else b₁'
  let tVal₁'' : E -> Bool := if flip12 then (fun e => if q (G.ends e).1 = va then !(tVal₁' e) else tVal₁' e) else tVal₁'
  let b₂'' : E -> Bool := if flip12 then (fun e => if q (G.ends e).1 = va then !(b₂_mid e) else b₂_mid e) else b₂_mid
  let tVal₂'' : E -> Bool := if flip12 then (fun e => if q (G.ends e).1 = va then !(tVal₂_mid e) else tVal₂_mid e) else tVal₂_mid
  have hb₁'' : G.k5 M TA b₁'' tVal₁'' := by
   dsimp only [b₁'', tVal₁'']; split_ifs
   . exact kj hb₁' (fun c => c = va) hva_closed_TA
   . exact hb₁'
  have hb₂'' : G.k5 M TB b₂'' tVal₂'' := by
   dsimp only [b₂'', tVal₂'']; split_ifs
   . exact kj hb₂_mid (fun c => c = va) hva_closed_TB
   . exact hb₂_mid
  have hunch_ne_va : ∀ e : E, q (G.ends e).1 ≠ va -> b₁'' e = b₁' e /\ b₂'' e = b₂' e := by
   intro e hne; constructor
   . dsimp only [b₁'']; split_ifs <;> simp [hne]
   . dsimp only [b₂'', b₂_mid]; split_ifs <;> simp [hne]
  have htVal1''_eM : tVal₁'' e_M = false := by
   have hne1 : q (G.ends e_M).1 ≠ va := fun h => by
    have h2 := (hva_closed_TA e_M heM_TA).mp h
    have hnl : q (G.ends e_M).1 ≠ q (G.ends e_M).2 := (mem_union.mp heM_T).elim (hT1_nl e_M) (hT2_nl e_M)
    exact hnl (h.trans h2.symm)
   dsimp only [tVal₁'']; split_ifs <;> simp [hne1, htVal1_eM]
  have hgex_va : q (G.ends g_exit).1 = va := hPac g_exit hgex_mem.1
  have hgen_ne_va : q (G.ends g_entry).1 ≠ va := fun h => hva_not_tail (h ▸ hPC'supp g_entry hgen_mem.1)
  have hgex_match : b₁'' g_exit = b₁' g_entry /\ b₂'' g_exit = b₁' g_entry := by
   by_cases h1 : b₁' g_exit = true <;> by_cases h2 : b₂' g_exit = true <;> by_cases h3 : b₁' g_entry = true <;>
    simp [b₁'', b₂'', b₂_mid, flip12, flip2, hgex_va, h1, h2, h3]
  have hPa_eq : ∀ e ∈ Pa, b₁'' e = b₂'' e := by
   refine hprop_a (fun e => b₁'' e = b₂'' e) ?_ ?_
   .
    intro v hv2 f₁ hf1 f₂ hf2
    by_cases hf12 : f₁ = f₂
    . rw [hf12]
    .
     obtain ⟨m, hm_eq⟩ := card_eq_one.mp (hM_pm v)
     have hm_mem := mem_inter.mp (hm_eq.symm ▸ mem_singleton_self m)
     have hvq : q v = va := zf (hPaMc (mem_inter.mp hf1).1) (hPac f₁ (mem_inter.mp hf1).1) (mem_inter.mp hf1).2
     have hmNotT : m ∉ T₁ ∪ T₂ := fun hmT => j4
      (fun e he => (mem_union.mp he).elim (hT1_nl e) (hT2_nl e)) hva_iso hvq m hmT hm_mem.2
     have h1 := (hb₁'' v m hm_mem.1 hm_mem.2 f₁ f₂ (hPaMc (mem_inter.mp hf1).1) (hPaMc (mem_inter.mp hf2).1)
      (mem_inter.mp hf1).2 (mem_inter.mp hf2).2 hf12).1 (fun h => hmNotT (hTAB ▸ Finset.mem_union_left _ h))
     have h2 := (hb₂'' v m hm_mem.1 hm_mem.2 f₁ f₂ (hPaMc (mem_inter.mp hf1).1) (hPaMc (mem_inter.mp hf2).1)
      (mem_inter.mp hf1).2 (mem_inter.mp hf2).2 hf12).1 (fun h => hmNotT (hTAB ▸ Finset.mem_union_right _ h))
     revert h1 h2
     generalize b₁'' f₁ = x1; generalize b₁'' f₂ = x2; generalize b₂'' f₁ = y1; generalize b₂'' f₂ = y2
     cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> decide
   .
    intro g hg
    rw [hgex_eq, mem_singleton] at hg; subst hg; exact hgex_match.1.trans hgex_match.2.symm
  refine ⟨b₁'', tVal₁'', b₂'', tVal₂'', hb₁'', hb₂'', htVal1''_eM,
   fun e he => (mem_union.mp he).elim (hPa_eq e) (fun he' => by
    have hne : q (G.ends e).1 ≠ va := fun h => hva_not_tail (h ▸ hPC'supp e he')
    rw [(hunch_ne_va e hne).1, (hunch_ne_va e hne).2]; exact hPC'_eq e he'),
   fun g hg => by
    rw [hPC_inc_ne_va z hzq_ne] at hg
    have hne : q (G.ends g).1 ≠ va := fun h => hva_not_tail (h ▸ hPC'supp g (mem_inter.mp hg).1)
    rw [(hunch_ne_va g hne).1, (hunch_ne_va g hne).2]; exact hgz' g hg,
   fun g hg => by
    rcases mem_insert.mp hg with hgf | hg'
    .
     subst g
     refine ⟨b₁' g_entry, ?_, ?_⟩
     .
      intro e he
      by_cases h1va : q (G.ends f).1 = va
      .
       have heq_ua : (G.ends f).1 = u_a := by dsimp only [u_a]; rw [if_pos h1va]
       rw [heq_ua, hPC_inc_va u_a hua_q, hgex_eq, mem_singleton] at he; subst e; exact hgex_match.1
      .
       have heq_wb : (G.ends f).1 = w_b := by dsimp only [w_b]; rw [if_neg h1va]
       rw [heq_wb, hPC_inc_ne_va w_b hwb_ne, hgen_eq, mem_singleton] at he; subst e; exact (hunch_ne_va g_entry hgen_ne_va).1
     .
      intro e he
      by_cases h1va : q (G.ends f).1 = va
      .
       have heq_wb : (G.ends f).2 = w_b := by dsimp only [w_b]; rw [if_pos h1va]
       rw [heq_wb, hPC_inc_ne_va w_b hwb_ne, hgen_eq, mem_singleton] at he; subst e; exact (hunch_ne_va g_entry hgen_ne_va).1
      .
       have heq_ua : (G.ends f).2 = u_a := by dsimp only [u_a]; rw [if_neg h1va]
       rw [heq_ua, hPC_inc_va u_a hua_q, hgex_eq, mem_singleton] at he; subst e; exact hgex_match.1
    .
     obtain ⟨_, h1s, h2s, _⟩ := hPM'props g hg'
     obtain ⟨b0, hb01, hb02⟩ := hPM'_same g hg'
     have h1ne : q (G.ends g).1 ≠ va := fun h => hva_not_tail (h ▸ h1s)
     have h2ne : q (G.ends g).2 ≠ va := fun h => hva_not_tail (h ▸ h2s)
     refine ⟨b0, fun e he => ?_, fun e he => ?_⟩
     .
      rw [hPC_inc_ne_va _ h1ne] at he
      have hne : q (G.ends e).1 ≠ va := fun h => hva_not_tail (h ▸ hPC'supp e (mem_inter.mp he).1)
      rw [(hunch_ne_va e hne).1]; exact hb01 e he
     .
      rw [hPC_inc_ne_va _ h2ne] at he
      have hne : q (G.ends e).1 ≠ va := fun h => hva_not_tail (h ▸ hPC'supp e (mem_inter.mp he).1)
      rw [(hunch_ne_va e hne).1]; exact hb02 e he,
   fun e heMc hnotQ hiso => by
    change q (G.ends e).1 ∉ va :: tail.support at hnotQ; rw [List.mem_cons, not_or] at hnotQ
    have h1 := hunch_ne_va e hnotQ.1
    have h2 := hno_touch' e heMc hnotQ.2 hiso
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩⟩
lemma q0m : ({0, 6, 8} : Finset (Fin 13)) ∈ b13 := by decide
lemma q06 : ({0, 8, 6} : Finset (Fin 13)) ∈ b13 := by decide
lemma q0o : ({3, 6, 2} : Finset (Fin 13)) ∈ b13 := by decide
lemma j1 (b0 : Bool) :
  ({if b0 then (3 : Fin 13) else 11, if b0 then 8 else 6, if b0 then 1 else 4} : Finset (Fin 13)) ∈ b13 := by
 cases b0 <;> decide
lemma q02 (b0 : Bool) :
  ({if b0 then (3 : Fin 13) else 11, (0 : Fin 13), if b0 then 12 else 5} : Finset (Fin 13)) ∈ b13 := by
 cases b0 <;> decide
lemma jm (x : Bool) : kb (!x) (!x) = if x then 1 else 4 := by
 cases x <;> rfl
lemma kt : q0n ⊆ b13 := by decide
lemma q00 {α : Type} [DecidableEq α] (a b c : α) :
  ({a, b, c} : Finset α) = {a, c, b} := by
 ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl)),
     fun h => h.elim Or.inl (fun h2 => h2.elim (Or.inr ∘ Or.inr) (Or.inr ∘ Or.inl))⟩
lemma q19 {α : Type} [DecidableEq α] (a b c : α) :
  ({a, b, c} : Finset α) = {b, a, c} := by
 ext x; simp only [mem_insert, mem_singleton]; exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
     fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr))⟩
lemma q05 {G : MG V E} (hcubic : G.qv)
  {M T₁ T₂ : Finset E} {e₀ : E}
  (hM_pm : G.IsPerfectMatching M)
  (hT1M : T₁ ⊆ M) (_hT2M : T₂ ⊆ M) (hdisjT : Disjoint T₁ T₂)
  (hT1_nl : ∀ e ∈ T₁, (G.q6 Mᶜ).connectedComponentMk (G.ends e).1 ≠
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)
  (hT1_inj : Set.InjOn (fun e => s((G.q6 Mᶜ).connectedComponentMk (G.ends e).1,
   (G.q6 Mᶜ).connectedComponentMk (G.ends e).2)) (T₁ : Set E))
  (hT1_ac : (G.qj M T₁).IsAcyclic)
  (he0_M : e₀ ∈ M) (he0_notT1 : e₀ ∉ T₁) (he0_notT2 : e₀ ∉ T₂)
  (A : q08 G M T₁ T₂ e₀) :
  ∃ (color : E -> Fin 13) (c₁ c₂ c_h : Fin 13), G.qm e₀ c_h color c₁ c₂ := by
 classical
 let q := (G.q6 Mᶜ).connectedComponentMk
 let c_other := if (G.ends A.e_M).1 = A.z then q (G.ends A.e_M).2 else q (G.ends A.e_M).1
 let K_away : (G.q6 Mᶜ).ConnectedComponent -> Prop :=
  fun c => (G.qj M (T₁.erase A.e_M)).Reachable c_other c
 obtain ⟨hnot_vk, hnot_iso, b₁', tVal₁', hb₁'_unch, htVal₁'_eM, hflip_cb⟩ :=
  q04 hM_pm hT1M hT1_nl hT1_inj hT1_ac A.hb₁ A.heM_T1 A.heM_inc
 have hnot_Kaway_safe : ∀ c, c = q A.z \/ (∀ te ∈ T₁, te ∉ G.qx M c) -> ¬ K_away c :=
  fun c hc => hc.elim (fun h => h ▸ hnot_vk) (hnot_iso c)
 have hb₁'_eq_inc_safe : ∀ v : V, ¬ K_away (q v) -> ∀ f ∈ Mᶜ, f ∈ G.q0 v -> b₁' f = A.b₁ f := by
  intro v hnv f hfMc hfv; exact hb₁'_unch f (by
   have h1 : q (G.ends f).1 = q v := (qg hfMc hfv).1
   exact fun h => hnv (h1 ▸ h))
 obtain ⟨g_s, hgs_eq⟩ := card_eq_one.mp A.hdeg_s.1
 have hgs_mem := mem_inter.mp (hgs_eq.symm ▸ mem_singleton_self g_s)
 let bs : Bool := A.b₁ g_s
 let pmBit : E -> Bool := fun e => decide (∃ g ∈ A.PC ∩ G.q0 (G.ends e).1, A.b₁ g = true)
 have hpmBit_spec : ∀ f ∈ A.PM,
   (∀ g ∈ A.PC ∩ G.q0 (G.ends f).1, A.b₁ g = pmBit f) /\
   (∀ g ∈ A.PC ∩ G.q0 (G.ends f).2, A.b₁ g = pmBit f) := by
  intro f hf; obtain ⟨b0, hb01, hb02⟩ := A.hPM_same_b f hf
  have hcard1 : (A.PC ∩ G.q0 (G.ends f).1).card = 1 := by
   have hne_s : (G.ends f).1 ≠ A.s := fun h => A.hdeg_s.2 f hf (h ▸ (q1 _ _ _).mpr (Or.inl rfl))
   have hne_z : (G.ends f).1 ≠ A.z := fun h => A.hdeg_z.2.2 f hf (h ▸ (q1 _ _ _).mpr (Or.inl rfl))
   exact (A.hdeg_other _ hne_s hne_z).1 ⟨f, hf, (q1 _ _ _).mpr (Or.inl rfl)⟩
  obtain ⟨g1, hg1_eq⟩ := card_eq_one.mp hcard1
  have hg1_mem : g1 ∈ A.PC ∩ G.q0 (G.ends f).1 := hg1_eq.symm ▸ mem_singleton_self g1
  have hpm_eq : pmBit f = b0 := by
   dsimp only [pmBit]
   cases hb0 : b0
   .
    rw [decide_eq_false_iff_not]; rintro ⟨g, hg, hgt⟩
    have := hb01 g hg; rw [hb0] at this; exact Bool.false_ne_true (this.symm.trans hgt)
   . rw [decide_eq_true_iff]; exact ⟨g1, hg1_mem, (hb01 g1 hg1_mem).trans hb0⟩
  rw [hpm_eq]; exact ⟨hb01, hb02⟩
 let color : E -> Fin 13 := fun e =>
  if e ∈ M then
   if e ∈ A.PM then (if pmBit e then 3 else 11)
   else if e ∈ T₁ then (if tVal₁' e then 3 else 5)
   else if e ∈ T₂ then 9
   else 0
  else
   if e ∈ A.PC then (if A.b₁ e then 8 else 6)
   else kb (b₁' e) (A.b₂ e)
 let c_s : Fin 13 := if bs then 3 else 11
 let c_t : Fin 13 := 0
 let c_h : Fin 13 := if bs then 12 else 5
 let c₁ : Fin 13 := if (G.ends e₀).1 = A.s then c_s else c_t
 let c₂ : Fin 13 := if (G.ends e₀).1 = A.s then c_t else c_s
 have hdecomp : ∀ v : V, ∃ (m f₁ f₂ : E),
   m ∈ M /\ m ∈ G.q0 v /\ f₁ ∈ Mᶜ /\ f₂ ∈ Mᶜ /\ f₁ ∈ G.q0 v /\ f₂ ∈ G.q0 v /\
   f₁ ≠ f₂ /\ G.q0 v = {m, f₁, f₂} := by
  intro v; obtain ⟨m, hm_eq⟩ := card_eq_one.mp (hM_pm v)
  have hm_mem := mem_inter.mp (hm_eq.symm ▸ mem_singleton_self m)
  have hMc_card : (Mᶜ ∩ G.q0 v).card = 2 := by
   have hdisj : Disjoint (M ∩ G.q0 v) (Mᶜ ∩ G.q0 v) :=
    disjoint_compl_right.mono inter_subset_left inter_subset_left
   have hunion : (M ∩ G.q0 v) ∪ (Mᶜ ∩ G.q0 v) = G.q0 v := by
    rw [<- union_inter_distrib_right, union_compl, univ_inter]
   have hc := congrArg Finset.card hunion
   rw [card_union_of_disjoint hdisj, hM_pm v, hcubic v] at hc; omega
  obtain ⟨f₁, f₂, hf12, hMc_eq⟩ := card_eq_two.mp hMc_card
  have hf1_m := mem_inter.mp (hMc_eq.symm ▸ mem_insert_self f₁ {f₂})
  have hf2_m := mem_inter.mp (hMc_eq.symm ▸ mem_insert_of_mem (mem_singleton_self f₂))
  refine ⟨m, f₁, f₂, hm_mem.1, hm_mem.2, hf1_m.1, hf2_m.1, hf1_m.2, hf2_m.2, hf12, ?_⟩
  have hunion : (M ∩ G.q0 v) ∪ (Mᶜ ∩ G.q0 v) = G.q0 v := by
   rw [<- union_inter_distrib_right, union_compl, univ_inter]
  rw [<- hunion, hm_eq, hMc_eq]; ext e; simp [or_left_comm]
 have hcheck_s : insert c_s (((G.q0 A.s).erase e₀).image color) ∈ b13 := by
  obtain ⟨m, f₁, f₂, hmM, hmv, hf1Mc, hf2Mc, hf1v, hf2v, hf12, hinc⟩ := hdecomp A.s
  have he0_s : e₀ ∈ G.q0 A.s := (q1 _ _ _).mpr (A.hs_end.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
  have hm_e0 : m = e₀ := by
   obtain ⟨m0, hm0⟩ := card_eq_one.mp (hM_pm A.s); exact (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨hmM, hmv⟩)).trans
    (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨he0_M, he0_s⟩)).symm
  subst m
  have hf1_ne : f₁ ≠ e₀ := fun h => (mem_compl.mp hf1Mc) (h ▸ he0_M)
  have hf2_ne : f₂ ≠ e₀ := fun h => (mem_compl.mp hf2Mc) (h ▸ he0_M)
  have herase : (G.q0 A.s).erase e₀ = {f₁, f₂} := by
   rw [hinc]; ext e; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   .
    rintro ⟨hne, rfl | rfl | rfl⟩
    . exact absurd rfl hne
    . exact Or.inl rfl
    . exact Or.inr rfl
   .
    rintro (rfl | rfl)
    . exact ⟨hf1_ne, Or.inr (Or.inl rfl)⟩
    . exact ⟨hf2_ne, Or.inr (Or.inr rfl)⟩
  rw [herase, image_insert, image_singleton]
  have hnotKs : ¬ K_away (q A.s) := hnot_Kaway_safe _ A.hs_safe
  have hgs_in : g_s = f₁ \/ g_s = f₂ := by
   have hm1 : g_s ∈ G.q0 A.s := hgs_mem.2
   rw [hinc, mem_insert, mem_insert, mem_singleton] at hm1; rcases hm1 with rfl | h | h
   . exact False.elim ((mem_compl.mp (A.hPC_Mc hgs_mem.1)) he0_M)
   . exact Or.inl h
   . exact Or.inr h
  have h1 := (A.hb₁ A.s e₀ he0_M he0_s f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).1 he0_notT1
  have h2 := (A.hb₂ A.s e₀ he0_M he0_s f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).1 he0_notT2
  rcases hgs_in with rfl | rfl
  .
   have hf2_notPC : f₂ ∉ A.PC := fun hm => hf12.symm (mem_singleton.mp (hgs_eq ▸ mem_inter.mpr ⟨hm, hf2v⟩))
   have hcol1 : color g_s = if bs then 8 else 6 := by
    dsimp only [color, bs]; rw [if_neg (mem_compl.mp hf1Mc), if_pos hgs_mem.1]
   have hcol2 : color f₂ = if bs then 1 else 4 := by
    dsimp only [color, bs]; rw [if_neg (mem_compl.mp hf2Mc), if_neg hf2_notPC, hb₁'_eq_inc_safe A.s hnotKs f₂ hf2Mc hf2v]
    have hb1_eq := qk h1
    have hb2_eq := qk h2
    have hbeq := A.hPC_b_eq g_s hgs_mem.1
    rw [hb1_eq, hb2_eq, <- hbeq]; exact jm (A.b₁ g_s)
   rw [hcol1, hcol2]; exact j1 bs
  .
   have hf1_notPC : f₁ ∉ A.PC := fun hm => hf12 (mem_singleton.mp (hgs_eq ▸ mem_inter.mpr ⟨hm, hf1v⟩))
   have hcol2 : color g_s = if bs then 8 else 6 := by
    dsimp only [color, bs]; rw [if_neg (mem_compl.mp hf2Mc), if_pos hgs_mem.1]
   have hcol1 : color f₁ = if bs then 1 else 4 := by
    dsimp only [color, bs]; rw [if_neg (mem_compl.mp hf1Mc), if_neg hf1_notPC, hb₁'_eq_inc_safe A.s hnotKs f₁ hf1Mc hf1v]
    have hb1_eq : A.b₁ f₁ = !(A.b₁ g_s) := qk h1.symm
    have hb2_eq : A.b₂ f₁ = !(A.b₂ g_s) := qk h2.symm
    have hbeq := A.hPC_b_eq g_s hgs_mem.1
    rw [hb1_eq, hb2_eq, <- hbeq]; exact jm (A.b₁ g_s)
   rw [q00, hcol1, hcol2]; exact j1 bs
 let t : V := if (G.ends e₀).1 = A.s then (G.ends e₀).2 else (G.ends e₀).1
 have hcheck_t : insert c_t (((G.q0 t).erase e₀).image color) ∈ b13 := by
  have he0_t : e₀ ∈ G.q0 t := by
   dsimp only [t]; split_ifs <;> exact (q1 _ _ _).mpr (by tauto)
  have htz : t ≠ A.z := fun h => by
   obtain ⟨m0, hm0⟩ := card_eq_one.mp (hM_pm t)
   have h1 : e₀ = m0 := mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨he0_M, he0_t⟩)
   have h2 : A.e_M = m0 := mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨hT1M A.heM_T1, h ▸ A.heM_inc⟩)
   exact he0_notT1 ((h1.trans h2.symm) ▸ A.heM_T1)
  obtain ⟨m, f₁, f₂, hmM, hmv, hf1Mc, hf2Mc, hf1v, hf2v, hf12, hinc⟩ := hdecomp t
  have hm_e0 : m = e₀ := by
   obtain ⟨m0, hm0⟩ := card_eq_one.mp (hM_pm t); exact (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨hmM, hmv⟩)).trans
    (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨he0_M, he0_t⟩)).symm
  subst m
  have hf1_ne : f₁ ≠ e₀ := fun h => (mem_compl.mp hf1Mc) (h ▸ he0_M)
  have hf2_ne : f₂ ≠ e₀ := fun h => (mem_compl.mp hf2Mc) (h ▸ he0_M)
  have herase : (G.q0 t).erase e₀ = {f₁, f₂} := by
   rw [hinc]; ext e; simp only [mem_erase, mem_insert, mem_singleton]; constructor
   .
    rintro ⟨hne, rfl | rfl | rfl⟩
    . exact absurd rfl hne
    . exact Or.inl rfl
    . exact Or.inr rfl
   .
    rintro (rfl | rfl)
    . exact ⟨hf1_ne, Or.inr (Or.inl rfl)⟩
    . exact ⟨hf2_ne, Or.inr (Or.inr rfl)⟩
  rw [herase, image_insert, image_singleton]
  have hPC0 : A.PC ∩ G.q0 t = ∅ := card_eq_zero.mp A.hdeg_t.1
  have hf1_nPC : f₁ ∉ A.PC := fun hm => notMem_empty f₁ (hPC0 ▸ mem_inter.mpr ⟨hm, hf1v⟩)
  have hf2_nPC : f₂ ∉ A.PC := fun hm => notMem_empty f₂ (hPC0 ▸ mem_inter.mpr ⟨hm, hf2v⟩)
  have hcol1 : color f₁ = kb (b₁' f₁) (A.b₂ f₁) := by
   dsimp only [color]; rw [if_neg (mem_compl.mp hf1Mc), if_neg hf1_nPC]
  have hcol2 : color f₂ = kb (b₁' f₂) (A.b₂ f₂) := by
   dsimp only [color]; rw [if_neg (mem_compl.mp hf2Mc), if_neg hf2_nPC]
  have h1 := (hflip_cb t htz e₀ he0_M he0_t f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).1 he0_notT1
  have h2 := (A.hb₂ t e₀ he0_M he0_t f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).1 he0_notT2
  rw [hcol1, hcol2, qk h1, qk h2]; exact kt (q01 (b₁' f₁) (A.b₂ f₁))
 have hcheck_other : ∀ v : V, v ≠ (G.ends e₀).1 -> v ≠ (G.ends e₀).2 -> (G.q0 v).image color ∈ b13 := by
  intro v hv1 hv2
  have hvs : v ≠ A.s := fun h => A.hs_end.elim (fun h1 => hv1 (h.trans h1)) (fun h2 => hv2 (h.trans h2))
  obtain ⟨m, f₁, f₂, hmM, hmv, hf1Mc, hf2Mc, hf1v, hf2v, hf12, hinc⟩ := hdecomp v; rw [hinc, image_insert, image_insert, image_singleton]
  by_cases hvz : v = A.z
  ·
   subst hvz
   have hm_eM : m = A.e_M := by
    obtain ⟨m0, hm0⟩ := card_eq_one.mp (hM_pm A.z); exact (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨hmM, hmv⟩)).trans
     (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨hT1M A.heM_T1, A.heM_inc⟩)).symm
   subst hm_eM
   have hcm : color A.e_M = 3 := by
    dsimp only [color]; rw [if_pos hmM, if_neg (fun hm => A.hdeg_z.2.2 A.e_M hm A.heM_inc), if_pos A.heM_T1, htVal₁'_eM, A.htVal1_eM]; rfl
   obtain ⟨gz, hgz_eq⟩ := card_eq_one.mp A.hdeg_z.1
   have hgz_mem := mem_inter.mp (hgz_eq.symm ▸ mem_singleton_self gz)
   have hgz_b := A.hdeg_z.2.1 gz (hgz_eq.symm ▸ mem_singleton_self gz)
   have hgz_in : gz = f₁ \/ gz = f₂ := by
    have hm1 : gz ∈ G.q0 A.z := hgz_mem.2
    rw [hinc, mem_insert, mem_insert, mem_singleton] at hm1; rcases hm1 with rfl | h | h
    . exact False.elim ((mem_compl.mp (A.hPC_Mc hgz_mem.1)) hmM)
    . exact Or.inl h
    . exact Or.inr h
   have h1 := (A.hb₁ A.z A.e_M hmM A.heM_inc f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).2 A.heM_T1
   have h2 := (A.hb₂ A.z A.e_M hmM A.heM_inc f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).1 (Finset.disjoint_left.mp hdisjT A.heM_T1)
   rcases hgz_in with rfl | rfl
   .
    have hf2_nPC : f₂ ∉ A.PC := fun hm => hf12.symm (mem_singleton.mp (hgz_eq ▸ mem_inter.mpr ⟨hm, hf2v⟩))
    have hcol1 : color gz = 6 := by
     dsimp only [color]; rw [if_neg (mem_compl.mp hf1Mc), if_pos hgz_mem.1, hgz_b.1]; rfl
    have hcol2 : color f₂ = 2 := by
     dsimp only [color]; rw [if_neg (mem_compl.mp hf2Mc), if_neg hf2_nPC,
      hb₁'_eq_inc_safe A.z hnot_vk f₂ hf2Mc hf2v, h1.2, A.htVal1_eM, qk h2, hgz_b.2]; rfl
    rw [hcm, hcol1, hcol2]; exact q0o
   .
    have hf1_nPC : f₁ ∉ A.PC := fun hm => hf12 (mem_singleton.mp (hgz_eq ▸ mem_inter.mpr ⟨hm, hf1v⟩))
    have hcol2 : color gz = 6 := by
     dsimp only [color]; rw [if_neg (mem_compl.mp hf2Mc), if_pos hgz_mem.1, hgz_b.1]; rfl
    have hcol1 : color f₁ = 2 := by
     dsimp only [color]; rw [if_neg (mem_compl.mp hf1Mc), if_neg hf1_nPC,
      hb₁'_eq_inc_safe A.z hnot_vk f₁ hf1Mc hf1v, h1.1, A.htVal1_eM, qk h2.symm, hgz_b.2]; rfl
    rw [q00, hcm, hcol1, hcol2]; exact q0o
  ·
   by_cases hmPM : m ∈ A.PM
   .
    have hcard1 : (A.PC ∩ G.q0 v).card = 1 := (A.hdeg_other v hvs hvz).1 ⟨m, hmPM, hmv⟩
    obtain ⟨gv, hgv_eq⟩ := card_eq_one.mp hcard1
    have hgv_mem := mem_inter.mp (hgv_eq.symm ▸ mem_singleton_self gv)
    have hgv_bit : A.b₁ gv = pmBit m := by
     obtain ⟨hb1, hb2⟩ := hpmBit_spec m hmPM; rcases (q1 G v m).mp hmv with h1 | h2
     . exact hb1 gv (h1 ▸ (hgv_eq.symm ▸ mem_singleton_self gv))
     . exact hb2 gv (h2 ▸ (hgv_eq.symm ▸ mem_singleton_self gv))
    have hnotKv : ¬ K_away (q v) := hnot_Kaway_safe _ (A.hPM_safe m hmPM v hmv)
    have hcm : color m = if pmBit m then 3 else 11 := by
     dsimp only [color]; rw [if_pos hmM, if_pos hmPM]
    have hgv_in : gv = f₁ \/ gv = f₂ := by
     have hm1 : gv ∈ G.q0 v := hgv_mem.2
     rw [hinc, mem_insert, mem_insert, mem_singleton] at hm1; rcases hm1 with rfl | h | h
     . exact False.elim ((mem_compl.mp (A.hPC_Mc hgv_mem.1)) hmM)
     . exact Or.inl h
     . exact Or.inr h
    have hnotT := A.hPM_notT m hmPM
    have h1 := (A.hb₁ v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).1 hnotT.1
    have h2 := (A.hb₂ v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).1 hnotT.2.1
    rcases hgv_in with rfl | rfl
    .
     have hf2_nPC : f₂ ∉ A.PC := fun hm => hf12.symm (mem_singleton.mp (hgv_eq ▸ mem_inter.mpr ⟨hm, hf2v⟩))
     have hcol1 : color gv = if pmBit m then 8 else 6 := by
      dsimp only [color]; rw [if_neg (mem_compl.mp hf1Mc), if_pos hgv_mem.1, hgv_bit]
     have hcol2 : color f₂ = if pmBit m then 1 else 4 := by
      dsimp only [color]; rw [if_neg (mem_compl.mp hf2Mc), if_neg hf2_nPC,
       hb₁'_eq_inc_safe v hnotKv f₂ hf2Mc hf2v, qk h1, qk h2,
       <- A.hPC_b_eq gv hgv_mem.1, hgv_bit]
      cases pmBit m <;> rfl
     rw [hcm, hcol1, hcol2]; exact j1 (pmBit m)
    .
     have hf1_nPC : f₁ ∉ A.PC := fun hm => hf12 (mem_singleton.mp (hgv_eq ▸ mem_inter.mpr ⟨hm, hf1v⟩))
     have hcol2 : color gv = if pmBit m then 8 else 6 := by
      dsimp only [color]; rw [if_neg (mem_compl.mp hf2Mc), if_pos hgv_mem.1, hgv_bit]
     have hcol1 : color f₁ = if pmBit m then 1 else 4 := by
      dsimp only [color]; rw [if_neg (mem_compl.mp hf1Mc), if_neg hf1_nPC,
       hb₁'_eq_inc_safe v hnotKv f₁ hf1Mc hf1v, qk h1.symm, qk h2.symm,
       <- A.hPC_b_eq gv hgv_mem.1, hgv_bit]
      cases pmBit m <;> rfl
     rw [q00, hcm, hcol1, hcol2]; exact j1 (pmBit m)
   .
    have hnoPM : ∀ f ∈ A.PM, f ∉ G.q0 v := by
     intro f hfPM hfv; obtain ⟨m0, hm0⟩ := card_eq_one.mp (hM_pm v)
     have hfm : f = m :=
      (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨A.hPM_M hfPM, hfv⟩)).trans
      (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨hmM, hmv⟩)).symm
     exact hmPM (hfm ▸ hfPM)
    rcases (A.hdeg_other v hvs hvz).2 hnoPM with h0 | ⟨h2card, hnotT⟩
    ·
     have hPC0 : A.PC ∩ G.q0 v = ∅ := card_eq_zero.mp h0
     have hf1_nPC : f₁ ∉ A.PC := fun hm => notMem_empty f₁ (hPC0 ▸ mem_inter.mpr ⟨hm, hf1v⟩)
     have hf2_nPC : f₂ ∉ A.PC := fun hm => notMem_empty f₂ (hPC0 ▸ mem_inter.mpr ⟨hm, hf2v⟩)
     have hcol1 : color f₁ = kb (b₁' f₁) (A.b₂ f₁) := by
      dsimp only [color]; rw [if_neg (mem_compl.mp hf1Mc), if_neg hf1_nPC]
     have hcol2 : color f₂ = kb (b₁' f₂) (A.b₂ f₂) := by
      dsimp only [color]; rw [if_neg (mem_compl.mp hf2Mc), if_neg hf2_nPC]
     obtain ⟨h1_out, h1_in⟩ := hflip_cb v hvz m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12; obtain ⟨h2_out, h2_in⟩ := A.hb₂ v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12; rw [hcol1, hcol2]
     by_cases hmT1 : m ∈ T₁
     .
      have hmNT2 : m ∉ T₂ := Finset.disjoint_left.mp hdisjT hmT1
      obtain ⟨hb11, hb12⟩ := h1_in hmT1
      have hcm : color m = if tVal₁' m then 3 else 5 := by
       dsimp only [color]; rw [if_pos hmM, if_neg hmPM, if_pos hmT1]
      rw [hcm, hb11, hb12, qk (h2_out hmNT2)]; exact kt (q0r (tVal₁' m) (A.b₂ f₁))
     .
      by_cases hmT2 : m ∈ T₂
      .
       obtain ⟨hb21, hb22⟩ := h2_in hmT2
       have hcm : color m = 9 := by
        dsimp only [color]; rw [if_pos hmM, if_neg hmPM, if_neg hmT1, if_pos hmT2]
       rw [hcm, qk (h1_out hmT1), hb21, hb22]; exact kt (q0q (b₁' f₁) (A.tVal₂ m))
      .
       have hcm : color m = 0 := by
        dsimp only [color]; rw [if_pos hmM, if_neg hmPM, if_neg hmT1, if_neg hmT2]
       rw [hcm, qk (h1_out hmT1), qk (h2_out hmT2)]; exact kt (q01 (b₁' f₁) (A.b₂ f₁))
    ·
     have hsub_Mc : A.PC ∩ G.q0 v ⊆ {f₁, f₂} := by
      intro e he; obtain ⟨hePC, hev⟩ := mem_inter.mp he; rw [hinc, mem_insert, mem_insert, mem_singleton] at hev; rcases hev with rfl | rfl | rfl
      . exact False.elim ((mem_compl.mp (A.hPC_Mc hePC)) hmM)
      . exact mem_insert_self _ _
      . exact mem_insert_of_mem (mem_singleton_self _)
     have heq_f12 : A.PC ∩ G.q0 v = {f₁, f₂} :=
      eq_of_subset_of_card_le hsub_Mc (by rw [card_pair hf12, h2card])
     have hf1_PC : f₁ ∈ A.PC := (mem_inter.mp (heq_f12.symm ▸ mem_insert_self f₁ {f₂})).1
     have hf2_PC : f₂ ∈ A.PC := (mem_inter.mp (heq_f12.symm ▸ mem_insert_of_mem (mem_singleton_self f₂))).1
     have hmNT := hnotT m hmM hmv
     have hcm : color m = 0 := by
      dsimp only [color]; rw [if_pos hmM, if_neg hmPM, if_neg hmNT.1, if_neg hmNT.2]
     have hcol1 : color f₁ = if A.b₁ f₁ then 8 else 6 := by
      dsimp only [color]; rw [if_neg (mem_compl.mp hf1Mc), if_pos hf1_PC]
     have hcol2 : color f₂ = if A.b₁ f₂ then 8 else 6 := by
      dsimp only [color]; rw [if_neg (mem_compl.mp hf2Mc), if_pos hf2_PC]
     have h1 := (A.hb₁ v m hmM hmv f₁ f₂ hf1Mc hf2Mc hf1v hf2v hf12).1 hmNT.1
     rw [hcm, hcol1, hcol2, qk h1]
     cases A.b₁ f₁
     . exact q0m
     . exact q06
 refine ⟨color, c₁, c₂, c_h, hcheck_other, ?_, ?_, ?_⟩
 .
  dsimp only [c₁]; split_ifs with h1s
  . rw [h1s]; exact hcheck_s
  .
   have ht_eq : t = (G.ends e₀).1 := by dsimp only [t]; rw [if_neg h1s]
   rw [<- ht_eq]; exact hcheck_t
 .
  dsimp only [c₂]; split_ifs with h1s
  .
   have ht_eq : t = (G.ends e₀).2 := by dsimp only [t]; rw [if_pos h1s]
   rw [<- ht_eq]; exact hcheck_t
  .
   have h2s : (G.ends e₀).2 = A.s := A.hs_end.elim (fun h => False.elim (h1s h.symm)) Eq.symm
   rw [h2s]; exact hcheck_s
 .
  dsimp only [c₁, c₂]; split_ifs
  . exact q02 bs
  . rw [q19]; exact q02 bs
theorem q0v {G : MG V E}
  (hcubic : G.qv) (h2ec : G.q7) {e₀ : E}
  (D : kw G e₀)
  (hodd : ∃ c : (G.q6 D.Mᶜ).ConnectedComponent, Odd c.supp.ncard)
  (c_target : Fin 13) :
  ∃ (color : E -> Fin 13) (c₁ c₂ : Fin 13), G.qm e₀ c_target color c₁ c₂ := by
 classical
 let q := (G.q6 D.Mᶜ).connectedComponentMk
 have hmark_ex : ∃ c : (G.q6 D.Mᶜ).ConnectedComponent, ∃ e ∈ D.T₁ ∪ D.T₂, e ∈ G.qx D.M c := by
  obtain ⟨c, hc_odd⟩ := hodd
  have hT1_odd := (D.hT1_odd c).mpr hc_odd
  have hne : ((D.T₁ : Set E) ∩ G.qx D.M c).Nonempty := by
   by_contra h
   rw [Set.not_nonempty_iff_eq_empty] at h; rw [h, Set.ncard_empty] at hT1_odd; exact Nat.not_odd_zero hT1_odd
  obtain ⟨e, heT1, hecut⟩ := hne; exact ⟨c, e, Finset.mem_union_left _ heT1, hecut⟩
 obtain ⟨v₀, v_k, Q, hv0, hvk_marked, hQ_path, hQ_drop, hQ_tail⟩ :=
  q03 h2ec (M := D.M) (T₁ := D.T₁) (T₂ := D.T₂) (e₀ := e₀) hmark_ex
 let S₀ : Finset V := ({(G.ends e₀).1, (G.ends e₀).2} : Finset V).filter (fun v => q v = v₀)
 have hS0_ne : S₀.Nonempty := by
  rcases hv0 with h1 | h2
  . exact ⟨(G.ends e₀).1, mem_filter.mpr ⟨mem_insert_self _ _, h1.symm⟩⟩
  . exact ⟨(G.ends e₀).2, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), h2.symm⟩⟩
 have hS0_notT : ∀ v ∈ S₀, ∀ e ∈ D.T₁ ∪ D.T₂, e ∉ G.q0 v := by
  intro v hvS e heT hev
  have hv12 := (mem_filter.mp hvS).1
  have he0_v : e₀ ∈ G.q0 v := by
   rw [mem_insert, mem_singleton] at hv12; rw [q1]; rcases hv12 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
  have heM : e ∈ D.M := (mem_union.mp heT).elim (fun h => D.hS1_M (D.hT1_sub h)) (fun h => D.hS2_M (D.hT2_sub h))
  obtain ⟨m0, hm0⟩ := card_eq_one.mp (D.hM_pm v)
  have hee0 : e = e₀ :=
   (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨heM, hev⟩)).trans
   (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨D.he0_M, he0_v⟩)).symm
  rcases mem_union.mp (hee0 ▸ heT) with h1 | h2
  . exact D.he0_S1 (D.hT1_sub h1)
  . exact D.he0_S2 (D.hT2_sub h2)
 have hS0_disj_tail : ∀ v ∈ S₀, ∀ m ∈ D.M, m ∈ G.q0 v ->
   q (G.ends m).1 ∉ Q.support.tail /\ q (G.ends m).2 ∉ Q.support.tail := by
  intro v hvS m hmM hmv
  have hv12 := (mem_filter.mp hvS).1
  have he0_v : e₀ ∈ G.q0 v := by
   rw [mem_insert, mem_singleton] at hv12; rw [q1]; rcases hv12 with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
  obtain ⟨m0, hm0⟩ := card_eq_one.mp (D.hM_pm v)
  have hme0 : m = e₀ :=
   (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨hmM, hmv⟩)).trans
   (mem_singleton.mp (hm0 ▸ mem_inter.mpr ⟨D.he0_M, he0_v⟩)).symm
  subst hme0; exact ⟨fun h => (hQ_tail _ h).1 rfl, fun h => (hQ_tail _ h).2 rfl⟩
 have hdisjT : Disjoint D.T₁ D.T₂ := D.hdisj12.mono_left D.hT1_sub
 obtain ⟨s, z, e_M, PC, PM, hsS0, hz_q, heM_T, heM_z, hPCMc, hPMM, hPCsupp, hPMprops,
  hdegs, hPMns, hdegz, hPMnz, hS0_oth, hdegoth, halign⟩ :=
  q0d hcubic D.hM_pm (D.hT1_sub.trans D.hS1_M) (D.hT2_sub.trans D.hS2_M) hdisjT
   (fun e he => D.hS1_nl e (D.hT1_sub he)) (fun e he => D.hS2_nl e (D.hT2_sub he))
   Q hQ_path hvk_marked hQ_drop S₀ hS0_ne (fun v hv => (mem_filter.mp hv).2) hS0_notT hS0_disj_tail
 have hs_end : s = (G.ends e₀).1 \/ s = (G.ends e₀).2 := by
  have := (mem_filter.mp hsS0).1; rwa [mem_insert, mem_singleton] at this
 have ht_deg : let t := if (G.ends e₀).1 = s then (G.ends e₀).2 else (G.ends e₀).1
   (PC ∩ G.q0 t).card = 0 /\ (∀ f ∈ PM, f ∉ G.q0 t) := by
  dsimp only
  let t := if (G.ends e₀).1 = s then (G.ends e₀).2 else (G.ends e₀).1
  have hts : t ≠ s := by
   dsimp only [t]; split_ifs with h1
   . exact fun h => G.loopless e₀ (h1.trans h.symm)
   . exact h1
  have ht_12 : t = (G.ends e₀).1 \/ t = (G.ends e₀).2 := by dsimp only [t]; split_ifs <;> tauto
  by_cases hqt : q t = v₀
  .
   have htS0 : t ∈ S₀ := mem_filter.mpr ⟨by rw [mem_insert, mem_singleton]; exact ht_12, hqt⟩
   exact hS0_oth t htS0 hts
  .
   have hqt_notQ : q t ∉ Q.support := by
    cases hQ : Q with
    | nil => simp [hqt]
    | cons _ tail' =>
     rw [Walk.support_cons, List.mem_cons, not_or]; refine ⟨hqt, fun hm => ?_⟩
     have hmt : q t ∈ Q.support.tail := by rw [hQ, Walk.support_cons, List.tail_cons]; exact hm
     rcases ht_12 with h1 | h2
     . exact (hQ_tail _ hmt).1 (congrArg q h1)
     . exact (hQ_tail _ hmt).2 (congrArg q h2)
   refine ⟨?_, ?_⟩
   .
    have h0 : PC ∩ G.q0 t = ∅ := by
     ext e; simp only [mem_inter, notMem_empty, iff_false, not_and]; intro hePC het
     have h1 := (qg (hPCMc hePC) het).1
     have h2 := hPCsupp e hePC
     change (G.q6 D.Mᶜ).connectedComponentMk (G.ends e).1 ∈ Q.support at h2; rw [h1] at h2; exact hqt_notQ h2
    rw [h0, Finset.card_empty]
   .
    intro f hfPM hft
    obtain ⟨_, h1s, h2s, _⟩ := hPMprops f hfPM; rcases (q1 G t f).mp hft with h1 | h2
    . exact hqt_notQ (congrArg q h1 ▸ h1s)
    . exact hqt_notQ (congrArg q h2 ▸ h2s)
 have hQ_safe_of_mem : ∀ c ∈ Q.support, c = q z \/ (∀ e ∈ D.T₁ ∪ D.T₂, e ∉ G.qx D.M c) := by
  intro c hc
  by_cases hcz : c = q z
  . exact Or.inl hcz
  .
   right
   have hdl : c ∈ Q.support.dropLast := by
    have hlast : Q.support.getLast (Walk.support_ne_nil Q) = v_k := Walk.getLast_support Q
    have heq := (List.dropLast_append_getLast (Walk.support_ne_nil Q)).symm
    rw [hlast] at heq; rw [heq, List.mem_append, List.mem_singleton] at hc; exact hc.resolve_right (fun h => hcz (h.trans hz_q.symm))
   exact fun e he hc' => hQ_drop c hdl ⟨e, he, hc'⟩
 have hfinish : ∀ (D' : kw G e₀), D'.M = D.M ->
   D'.T₁ ∪ D'.T₂ = D.T₁ ∪ D.T₂ -> e_M ∈ D'.T₁ ->
   ∃ (color : E -> Fin 13) (c₁ c₂ c_h : Fin 13), G.qm e₀ c_h color c₁ c₂ := by
  intro D' hMeq hTeq heM_T1'
  have hdisj' : Disjoint D'.T₁ D'.T₂ := D'.hdisj12.mono_left D'.hT1_sub
  have hle1 : G.qj D'.M D'.T₁ ≤ G.qj D'.M D'.S₁ := fun _ _ ⟨hne, e, he, h⟩ => ⟨hne, e, D'.hT1_sub he, h⟩
  have hle2 : G.qj D'.M D'.T₂ ≤ G.qj D'.M D'.S₂ := fun _ _ ⟨hne, e, he, h⟩ => ⟨hne, e, D'.hT2_sub he, h⟩
  obtain ⟨b₁, tVal₁, hb₁⟩ := ks hcubic D'.hM_pm
   (D'.hT1_sub.trans D'.hS1_M) (fun e he => D'.hS1_nl e (D'.hT1_sub he))
   (D'.hS1_inj.mono D'.hT1_sub) (D'.hS1_ac.anti hle1) D'.hT1_odd
  obtain ⟨b₂, tVal₂, hb₂⟩ := ks hcubic D'.hM_pm
   (D'.hT2_sub.trans D'.hS2_M) (fun e he => D'.hS2_nl e (D'.hT2_sub he))
   (D'.hS2_inj.mono D'.hT2_sub) (D'.hS2_ac.anti hle2) D'.hT2_odd
  have hb₁' : G.k5 D.M D'.T₁ b₁ tVal₁ := hMeq ▸ hb₁
  have hb₂' : G.k5 D.M D'.T₂ b₂ tVal₂ := hMeq ▸ hb₂
  obtain ⟨b₁'', tVal₁'', b₂'', tVal₂'', hcb1, hcb2, ht1eM, hPCeq, hgz_b, hPMsame, _⟩ :=
   halign D'.T₁ D'.T₂ hTeq hdisj' heM_T1' b₁ tVal₁ b₂ tVal₂ hb₁' hb₂'
  have hPM_ne_e0 : ∀ f ∈ PM, f ≠ e₀ := fun f hf hfe => by
   subst f; exact hPMns e₀ hf ((q1 _ _ _).mpr (hs_end.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)))
  let Adata : q08 G D.M D'.T₁ D'.T₂ e₀ := {
   s := s, z := z, e_M := e_M, PC := PC, PM := PM
   b₁ := b₁'', tVal₁ := tVal₁'', b₂ := b₂'', tVal₂ := tVal₂''
   hs_end := hs_end, heM_T1 := heM_T1', heM_inc := heM_z
   hPC_Mc := hPCMc, hPM_M := hPMM, hb₁ := hcb1, hb₂ := hcb2, htVal1_eM := ht1eM
   hPC_b_eq := hPCeq
   hPM_notT := fun f hf =>
    let hnt := (hPMprops f hf).1
    ⟨fun h => hnt (hTeq ▸ Finset.mem_union_left _ h),
     fun h => hnt (hTeq ▸ Finset.mem_union_right _ h), hPM_ne_e0 f hf⟩
   hPM_same_b := hPMsame
   hdeg_s := ⟨hdegs, hPMns⟩
   hdeg_z := ⟨hdegz, hgz_b, hPMnz⟩
   hdeg_t := ht_deg
   hdeg_other := fun v hvs hvz =>
    ⟨(hdegoth v hvs hvz).1, fun hno => ((hdegoth v hvs hvz).2 hno).elim Or.inl
     (fun ⟨h2, hm⟩ => Or.inr ⟨h2, fun m hmM hmv =>
      ⟨fun h => hm m hmM hmv (hTeq ▸ Finset.mem_union_left _ h),
       fun h => hm m hmM hmv (hTeq ▸ Finset.mem_union_right _ h)⟩⟩)⟩
   hPC_safe := fun e he => (hQ_safe_of_mem _ (hPCsupp e he)).elim Or.inl
    (fun hiso => Or.inr (fun te hte => hiso te (hTeq ▸ Finset.mem_union_left _ hte)))
   hPM_safe := fun f hf v hfv =>
    let ⟨_, h1s, h2s, _⟩ := hPMprops f hf
    have hvQ : q v ∈ Q.support := by
     rcases (q1 G v f).mp hfv with h1 | h2
     . exact congrArg q h1 ▸ h1s
     . exact congrArg q h2 ▸ h2s
    (hQ_safe_of_mem _ hvQ).elim Or.inl
     (fun hiso => Or.inr (fun te hte => hiso te (hTeq ▸ Finset.mem_union_left _ hte)))
   hs_safe :=
    have hsQ : q s ∈ Q.support := by
     rw [(mem_filter.mp hsS0).2]; exact Walk.start_mem_support Q
    (hQ_safe_of_mem _ hsQ).elim Or.inl
     (fun hiso => Or.inr (fun te hte => hiso te (hTeq ▸ Finset.mem_union_left _ hte)))
  }
  exact q05 hcubic D.hM_pm
   (hMeq ▸ D'.hT1_sub.trans D'.hS1_M) (hMeq ▸ D'.hT2_sub.trans D'.hS2_M) hdisj'
   (hMeq ▸ fun e he => D'.hS1_nl e (D'.hT1_sub he))
   (hMeq ▸ D'.hS1_inj.mono D'.hT1_sub)
   (hMeq ▸ D'.hS1_ac.anti hle1)
   D.he0_M (fun h => D'.he0_S1 (D'.hT1_sub h)) (fun h => D'.he0_S2 (D'.hT2_sub h)) Adata
 obtain ⟨color, c₁, c₂, c_h, hcol⟩ := (mem_union.mp heM_T).elim
  (fun h1 => hfinish D rfl rfl h1)
  (fun h2 => hfinish D.swap rfl (union_comm D.T₂ D.T₁) h2)
 have htr := hcol.translate (c_target - c_h)
 rw [add_sub_cancel] at htr; exact ⟨_, _, _, htr⟩
def kk (x y : Fin 13) : Fin 13 :=
 let d := y - x
 x + match d.1 with
  | 1 => 4  | 4 => 1  | 12 => 3 | 3 => 12 | 9 => 10 | 10 => 9
  | 2 => 7  | 7 => 2  | 11 => 5 | 5 => 11 | 6 => 8  | 8 => 6
  | _ => 0
lemma q0y (x y : Fin 13) (hxy : x ≠ y) :
  ({x, y, kk x y} : Finset (Fin 13)) ∈ b13 := by
 revert x y hxy; decide
lemma q0w (c : Fin 13) :
  ({c, c + 1, c + 4} : Finset (Fin 13)) ∈ b13 := by
 rw [b13, mem_union]; exact Or.inl (mem_image.mpr ⟨c, mem_univ _, rfl⟩)
def IsSimple (G : MG V E) : Prop :=
 ∀ e₁ e₂ : E, s((G.ends e₁).1, (G.ends e₁).2) = s((G.ends e₂).1, (G.ends e₂).2) -> e₁ = e₂
def IsConnected (G : MG V E) : Prop :=
 ∀ U : Finset V, U.Nonempty -> Uᶜ.Nonempty -> 1 ≤ (G.q2 U).card
theorem blocks13_isSteinerTripleSystem :
  OMA.S_opg_universal_steiner_triple_systems.IsSteinerTripleSystem b13 := by
 have hcard : ∀ b ∈ b13, b.card = 3 := by
  intro b hb; rw [b13, mem_union] at hb; rcases hb with h | h <;> (obtain ⟨t, _, rfl⟩ := mem_image.mp h; revert t; decide)
 have huniq1 : ∀ x y t : Fin 13, x ≠ y ->
   x ∈ ({t, t + 1, t + 4} : Finset (Fin 13)) ->
   y ∈ ({t, t + 1, t + 4} : Finset (Fin 13)) ->
   ({t, t + 1, t + 4} : Finset (Fin 13)) = {x, y, kk x y} := by decide
 have huniq2 : ∀ x y t : Fin 13, x ≠ y ->
   x ∈ ({t, t + 2, t + 7} : Finset (Fin 13)) ->
   y ∈ ({t, t + 2, t + 7} : Finset (Fin 13)) ->
   ({t, t + 2, t + 7} : Finset (Fin 13)) = {x, y, kk x y} := by decide
 refine ⟨hcard, fun x y hxy => ⟨{x, y, kk x y}, ⟨q0y x y hxy, by simp, by simp⟩, ?_⟩⟩; rintro b ⟨hb, hx, hy⟩; rw [b13, mem_union] at hb; rcases hb with h | h
 . obtain ⟨t, _, rfl⟩ := mem_image.mp h; exact huniq1 x y t hxy hx hy
 . obtain ⟨t, _, rfl⟩ := mem_image.mp h; exact huniq2 x y t hxy hx hy
def kl (G : MG V E) (e₀ : E) : Prop :=
 ∀ f₁ f₂ : E, f₁ ≠ e₀ -> f₂ ≠ e₀ ->
  s((G.ends f₁).1, (G.ends f₁).2) = s((G.ends f₂).1, (G.ends f₂).2) -> f₁ = f₂
lemma jn :
  ({0, 1, 4} : Finset (Fin 13)) ∈ b13 /\
  ({0, 2, 7} : Finset (Fin 13)) ∈ b13 /\
  ({1, 2, 5} : Finset (Fin 13)) ∈ b13 /\
  ({4, 7, 3} : Finset (Fin 13)) ∈ b13 /\
  ({4, 8, 5} : Finset (Fin 13)) ∈ b13 /\
  ({0, 8, 6} : Finset (Fin 13)) ∈ b13 /\
  ({6, 7, 10} : Finset (Fin 13)) ∈ b13 /\
  ({5, 3, kk 5 3} : Finset (Fin 13)) ∈ b13 /\
  ({0, 10, kk 0 10} : Finset (Fin 13)) ∈ b13 := by decide
lemma kg :
  ({0, 6, 8} : Finset (Fin 13)) ∈ b13 /\
  ({0, 1, 4} : Finset (Fin 13)) ∈ b13 /\
  ({0, 2, 7} : Finset (Fin 13)) ∈ b13 /\
  ({0, 12, 3} : Finset (Fin 13)) ∈ b13 /\
  ({0, 11, 5} : Finset (Fin 13)) ∈ b13 /\
  ({10, 6, 7} : Finset (Fin 13)) ∈ b13 /\
  ({10, 4, 12} : Finset (Fin 13)) ∈ b13 /\
  ({12, 6, 1} : Finset (Fin 13)) ∈ b13 /\
  ({11, 2, 12} : Finset (Fin 13)) ∈ b13 /\
  ({12, 2, 11} : Finset (Fin 13)) ∈ b13 /\
  ({12, 11, kk 12 11} : Finset (Fin 13)) ∈ b13 /\
  ({1, 12, kk 1 12} : Finset (Fin 13)) ∈ b13 /\
  ({1, 11, kk 1 11} : Finset (Fin 13)) ∈ b13 /\
  ({kk 1 12, kk 1 11, kk (kk 1 12) (kk 1 11)} : Finset (Fin 13)) ∈ b13 /\
  ({1, 3, kk 1 3} : Finset (Fin 13)) ∈ b13 /\
  ({1, 5, kk 1 5} : Finset (Fin 13)) ∈ b13 /\
  ({kk 1 3, kk 1 5, kk (kk 1 3) (kk 1 5)} : Finset (Fin 13)) ∈ b13 := by decide
def qo (n a x : ℕ) : ℕ := if a ≤ x then x - a else x + n - a
def qu {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
 ⟨if i.1 = 0 then n - 1 else i.1 - 1, by split_ifs <;> omega⟩
def z1 {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
 ⟨if i.1 + 1 = n then 0 else i.1 + 1, by split_ifs <;> omega⟩
lemma q1b {n a x : ℕ} (ha : a < n) (hx : x < n) : qo n a x < n := by
 unfold qo; split_ifs <;> omega
lemma q13 {n a : ℕ} : qo n a a = 0 := by simp [qo]
lemma q0e {n a x : ℕ} (ha : a < n) : qo n a x = 0 ↔ x = a := by
 unfold qo; split_ifs <;> omega
lemma jo {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) (i : Fin n) (hia : i.1 ≠ a) :
  qo n a (qu hn i).1 + 1 = qo n a i.1 := by
 unfold qo qu; simp only; split_ifs <;> omega
lemma q0x {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) (i : Fin n) (hia : i.1 = a) :
  qo n a (qu hn i).1 = n - 1 := by
 unfold qo qu; simp only; split_ifs <;> omega
lemma kc {n a x : ℕ} (ha : a < n) (heven : n % 2 = 0) :
  qo n a x % 2 = (x + a) % 2 := by
 unfold qo; split_ifs <;> omega
def ql (n a : ℕ) (c0 c1 : Fin 13) (i : ℕ) : Fin 13 :=
 if qo n a i % 2 = 0 then c0 else c1
lemma qp {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) (i : Fin n) (hia : i.1 ≠ a)
  {c0 c1 : Fin 13} (hblk : ({0, c0, c1} : Finset (Fin 13)) ∈ b13) :
  ({ql n a c0 c1 (qu hn i).1, ql n a c0 c1 i.1, 0} : Finset (Fin 13)) ∈ b13 := by
 have hcp := jo hn ha i hia
 unfold ql
 have hpar : qo n a (qu hn i).1 % 2 = 0 ↔ qo n a i.1 % 2 ≠ 0 := by omega
 by_cases h : qo n a i.1 % 2 = 0
 .
  have h' : qo n a (qu hn i).1 % 2 ≠ 0 := by omega
  rw [if_neg h', if_pos h]
  convert hblk using 1; ext x; simp; tauto
 .
  have h' : qo n a (qu hn i).1 % 2 = 0 := by omega
  rw [if_pos h', if_neg h]
  convert hblk using 1; ext x; simp; tauto
lemma qr {n a : ℕ} (c0 c1 : Fin 13) : ql n a c0 c1 a = c0 := by
 simp [ql, q13]
lemma kq {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) (b : Fin n) (hba : b.1 ≠ a)
  (heven : qo n a b.1 % 2 = 0) (c0 c1 : Fin 13) :
  ql n a c0 c1 (qu hn b).1 = c1 := by
 have hcp := jo hn ha b hba
 unfold ql; rw [if_neg (by omega)]
lemma j8 {n : ℕ} (hn : 0 < n) {a : ℕ} (ha : a < n) (b : Fin n) (hba : b.1 ≠ a)
  (hodd : qo n a b.1 % 2 = 1) (c0 c1 : Fin 13) :
  ql n a c0 c1 (qu hn b).1 = c0 := by
 have hcp := jo hn ha b hba
 unfold ql; rw [if_pos (by omega)]
lemma qe {a b c a' b' c' : Fin 13}
  (h : ({a', b', c'} : Finset (Fin 13)) ∈ b13)
  (heq : ({a, b, c} : Finset (Fin 13)) = {a', b', c'}) :
  ({a, b, c} : Finset (Fin 13)) ∈ b13 := heq ▸ h
lemma kz {n : ℕ} (matchF : Fin n -> Fin n)
  (hinv : ∀ i, matchF (matchF i) = i) (hfix : ∀ i, matchF i ≠ i)
  {L R : ℕ} (hLR : L < R) (hRn : R < n)
  (hclosed : ∀ i : Fin n, L ≤ i.1 -> i.1 ≤ R -> L ≤ (matchF i).1 /\ (matchF i).1 ≤ R)
  (hno_adj : ∀ i : Fin n, L ≤ i.1 -> i.1 ≤ R -> (matchF i).1 ≠ i.1 + 1 /\ i.1 ≠ (matchF i).1 + 1) :
  ∃ (a v1 v2 d : Fin n),
   L ≤ a.1 /\ a.1 < v1.1 /\ v1.1 + 1 = v2.1 /\ v2.1 < d.1 /\ d.1 ≤ R /\
   matchF v1 = d /\ matchF v2 = a := by
 classical
 have hex_cross : ∀ (A B : ℕ), L ≤ A -> A < B -> B ≤ R ->
   (∀ i : Fin n, A ≤ i.1 -> i.1 ≤ B -> A ≤ (matchF i).1 /\ (matchF i).1 ≤ B) ->
   ∃ (x x2 y y2 : Fin n),
    A ≤ x.1 /\ x.1 < x2.1 /\ x2.1 < y.1 /\ y.1 < y2.1 /\ y2.1 ≤ B /\
    matchF x = y /\ matchF x2 = y2 := by
  intro A B hLA hAB hBR hcl
  have hex_ch : ∃ k : ℕ, ∃ (x y : Fin n),
    A ≤ x.1 /\ x.1 < y.1 /\ y.1 ≤ B /\ matchF x = y /\ y.1 - x.1 = k := by
   let i0 : Fin n := ⟨A, by omega⟩
   have hi0 : i0.1 = A := rfl
   have hm := hcl i0 (by omega) (by omega)
   have hne : (matchF i0).1 ≠ A := fun h => hfix i0 (Fin.ext (by omega))
   exact ⟨(matchF i0).1 - A, i0, matchF i0, by omega, by omega, hm.2, rfl, by omega⟩
  obtain ⟨x, y, hAx, hxy, hyB, hmx, hspan⟩ := Nat.find_spec hex_ch
  have hmin_span : ∀ (u v : Fin n), A ≤ u.1 -> u.1 < v.1 -> v.1 ≤ B -> matchF u = v ->
    y.1 - x.1 ≤ v.1 - u.1 := fun u v hAu huv hvB hmu =>
   hspan.symm ▸ Nat.find_min' hex_ch ⟨u, v, hAu, huv, hvB, hmu, rfl⟩
  have hgap2 : x.1 + 1 < y.1 := by
   have hna := (hno_adj x (by omega) (by omega)).1
   rw [hmx] at hna; omega
  let w : Fin n := ⟨x.1 + 1, by omega⟩
  have hwv : w.1 = x.1 + 1 := rfl
  let z : Fin n := matchF w
  have hz_cl := hcl w (by omega) (by omega)
  have hzw_ne : z.1 ≠ w.1 := fun h => hfix w (Fin.ext h)
  have hzx_ne : z.1 ≠ x.1 := fun h => by
   have := congrArg matchF (Fin.ext h : z = x)
   rw [hinv w, hmx] at this; exact absurd (congrArg Fin.val this) (by omega)
  have hzy_ne : z.1 ≠ y.1 := fun h => by
   have := congrArg matchF (Fin.ext h : z = y)
   rw [hinv w, <- hmx, hinv x] at this; exact absurd (congrArg Fin.val this) (by omega)
  by_cases hz_lt : z.1 < x.1
  . exact ⟨z, x, w, y, hz_cl.1, hz_lt, by omega, by omega, hyB, hinv w, hmx⟩
  .
   by_cases hz_gt : y.1 < z.1
   . exact ⟨x, w, y, z, hAx, by omega, by omega, hz_gt, hz_cl.2, hmx, rfl⟩
   .
    exfalso
    by_cases hzw : z.1 < w.1
    . omega
    . have hle := hmin_span w z (by omega) (by omega) (by omega) rfl; omega
 have hex_gap : ∃ g : ℕ, ∃ (x x2 y y2 : Fin n),
   L ≤ x.1 /\ x.1 < x2.1 /\ x2.1 < y.1 /\ y.1 < y2.1 /\ y2.1 ≤ R /\
   matchF x = y /\ matchF x2 = y2 /\ y.1 - x2.1 = g := by
  obtain ⟨x, x2, y, y2, h1, h2, h3, h4, h5, h6, h7⟩ := hex_cross L R le_rfl hLR le_rfl hclosed; exact ⟨y.1 - x2.1, x, x2, y, y2, h1, h2, h3, h4, h5, h6, h7, rfl⟩
 obtain ⟨x, x2, y, y2, hLx, hxx2, hx2y, hyy2, hy2R, hmx, hmx2, hgap⟩ := Nat.find_spec hex_gap
 have hmin_gap : ∀ (a b c d : Fin n),
   L ≤ a.1 -> a.1 < b.1 -> b.1 < c.1 -> c.1 < d.1 -> d.1 ≤ R ->
   matchF a = c -> matchF b = d -> y.1 - x2.1 ≤ c.1 - b.1 := fun a b c d h1 h2 h3 h4 h5 h6 h7 =>
  hgap.symm ▸ Nat.find_min' hex_gap ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, rfl⟩
 have hgap1 : x2.1 + 1 = y.1 := by
  by_contra hne
  have hlt : x2.1 + 1 < y.1 := by omega
  by_cases hcl_in : ∀ i : Fin n, x2.1 + 1 ≤ i.1 -> i.1 ≤ y.1 - 1 ->
    x2.1 + 1 ≤ (matchF i).1 /\ (matchF i).1 ≤ y.1 - 1
  .
   by_cases h1pt : x2.1 + 1 = y.1 - 1
   .
    let w : Fin n := ⟨x2.1 + 1, by omega⟩
    have hwv : w.1 = x2.1 + 1 := rfl
    have hw := hcl_in w (by omega) (by omega)
    exact hfix w (Fin.ext (by omega))
   .
    obtain ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7⟩ :=
     hex_cross (x2.1 + 1) (y.1 - 1) (by omega) (by omega) (by omega) hcl_in
    have := hmin_gap a b c d (by omega) h2 h3 h4 (by omega) h6 h7; omega
  .
   push Not at hcl_in
   obtain ⟨w, hw1, hw2, hout⟩ := hcl_in
   let z := matchF w
   have hz_cl := hclosed w (by omega) (by omega)
   have hzx2 : z.1 ≠ x2.1 := fun h => by
    have := congrArg matchF (Fin.ext h : z = x2)
    rw [hinv w, hmx2] at this; exact absurd (congrArg Fin.val this) (by omega)
   have hzy : z.1 ≠ y.1 := fun h => by
    have := congrArg matchF (Fin.ext h : z = y)
    rw [hinv w, <- hmx, hinv x] at this; exact absurd (congrArg Fin.val this) (by omega)
   by_cases hzl : z.1 < x2.1
   . have := hmin_gap z x2 w y2 hz_cl.1 hzl (by omega) (by omega) hy2R (hinv w) hmx2; omega
   .
    have hzr : y.1 < z.1 := by
     have : y.1 - 1 < z.1 := hout (by omega); omega
    have := hmin_gap x w y z hLx (by omega) (by omega) hzr hz_cl.2 hmx rfl; omega
 exact ⟨x, x2, y, y2, hLx, hxx2, hgap1, hyy2, hy2R, hmx2, by rw [<- hmx, hinv x]⟩
def ze {n : ℕ} (hn0 : 0 < n) (matchF : Fin n -> Fin n) : Prop :=
 ∃ (cycCol chordCol : Fin n -> Fin 13) (c₁ c₂ c_h : Fin 13) (used : Finset (Fin 13)),
  used.card ≤ 5 /\
  (∀ i, chordCol (matchF i) = chordCol i) /\
  ({c₁, c₂, c_h} : Finset (Fin 13)) ∈ b13 /\
  c₁ ∈ used /\ c₂ ∈ used /\
  ({cycCol (qu hn0 ⟨0, hn0⟩), cycCol ⟨0, hn0⟩, c₁} : Finset (Fin 13)) ∈ b13 /\
  ({cycCol (qu hn0 (matchF ⟨0, hn0⟩)), cycCol (matchF ⟨0, hn0⟩), c₂} : Finset (Fin 13)) ∈ b13 /\
  (∀ i : Fin n, i.1 ≠ 0 -> i ≠ matchF ⟨0, hn0⟩ ->
   chordCol i ∈ used /\
   ({cycCol (qu hn0 i), cycCol i, chordCol i} : Finset (Fin 13)) ∈ b13)
private lemma q1g {n : ℕ} (hn4 : 4 ≤ n) (heven : n % 2 = 0)
  (matchF : Fin n -> Fin n) (hfix : ∀ i, matchF i ≠ i)
  (hj0_even : (matchF ⟨0, by omega⟩).1 % 2 = 0) :
  ze (by omega : 0 < n) matchF := by
 have hn0 : 0 < n := by omega
 let z0 : Fin n := ⟨0, hn0⟩
 let j0 : Fin n := matchF z0
 have hj0_even' : j0.1 % 2 = 0 := hj0_even
 have hj0_ne0 : j0.1 ≠ 0 := fun h => hfix z0 (Fin.ext h)
 let cycCol : Fin n -> Fin 13 := fun i =>
  if i.1 < j0.1 then ql n 0 1 4 i.1 else ql n j0.1 7 2 i.1
 refine ⟨cycCol, fun _ => 0, 5, 3, kk 5 3, {0, 5, 3}, by decide, fun _ => rfl,
  jn.2.2.2.2.2.2.2.1, by decide, by decide, ?_, ?_, ?_⟩
 .
  have hcp0 : (qu hn0 z0).1 = n - 1 := by simp [qu, z0]
  have hprev : cycCol (qu hn0 z0) = 2 := by
   dsimp only [cycCol]; rw [hcp0, if_neg (by omega)]; unfold ql qo; simp only [show j0.1 ≤ n - 1 by omega, ↓reduceIte]; rw [if_neg (by omega)]
  have hcur : cycCol z0 = 1 := by
   dsimp only [cycCol, z0]; rw [if_pos (by omega)]; exact qr 1 4
  rw [hprev, hcur]; exact qe jn.2.2.1 (by decide)
 .
  have hcpj : (qu hn0 j0).1 = j0.1 - 1 := by unfold qu; simp [hj0_ne0]
  have hprev : cycCol (qu hn0 j0) = 4 := by
   dsimp only [cycCol]; rw [hcpj, if_pos (by omega)]; unfold ql qo; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rw [if_neg (by omega)]
  have hcur : cycCol j0 = 7 := by
   dsimp only [cycCol]; rw [if_neg (by omega)]; exact qr 7 2
  rw [hprev, hcur]; exact jn.2.2.2.1
 .
  intro i hi0 hij0
  refine ⟨by simp, ?_⟩
  have hne_j : i.1 ≠ j0.1 := fun h => hij0 (Fin.ext h)
  have hcp : (qu hn0 i).1 = i.1 - 1 := by unfold qu; simp [hi0]
  by_cases hilt : i.1 < j0.1
  .
   have h1 : cycCol (qu hn0 i) = ql n 0 1 4 (qu hn0 i).1 := by
    dsimp only [cycCol]; rw [if_pos (by omega)]
   have h2 : cycCol i = ql n 0 1 4 i.1 := by dsimp only [cycCol]; rw [if_pos hilt]
   rw [h1, h2]; exact qp hn0 hn0 i hi0 jn.1
  .
   have h1 : cycCol (qu hn0 i) = ql n j0.1 7 2 (qu hn0 i).1 := by
    dsimp only [cycCol]; rw [if_neg (by omega)]
   have h2 : cycCol i = ql n j0.1 7 2 i.1 := by dsimp only [cycCol]; rw [if_neg hilt]
   rw [h1, h2]; exact qp hn0 j0.2 i hne_j (qe jn.2.1 (by decide))
private lemma q1f {n : ℕ} (hn4 : 4 ≤ n) (heven : n % 2 = 0)
  (matchF : Fin n -> Fin n) (hinv : ∀ i, matchF (matchF i) = i) (hfix : ∀ i, matchF i ≠ i)
  (hj0_odd : (matchF ⟨0, by omega⟩).1 % 2 = 1)
  (u₀ : Fin n) (hu0_ne0 : u₀.1 ≠ 0) (hu0_nej0 : u₀ ≠ matchF ⟨0, by omega⟩)
  (hu0_par : u₀.1 % 2 = (matchF u₀).1 % 2) :
  ze (by omega : 0 < n) matchF := by
 classical
 have hn0 : 0 < n := by omega
 let z0 : Fin n := ⟨0, hn0⟩
 let j0 : Fin n := matchF z0
 have hz0v : z0.1 = 0 := rfl
 have hj0_odd' : j0.1 % 2 = 1 := hj0_odd
 have hj0_ne0 : j0.1 ≠ 0 := fun h => hfix z0 (Fin.ext (by omega))
 let v₀ := matchF u₀
 have hv0_par : u₀.1 % 2 = v₀.1 % 2 := hu0_par
 have hv0_ne0 : v₀.1 ≠ 0 := fun h => by
  have := congrArg matchF (Fin.ext (by omega) : v₀ = z0); rw [hinv u₀] at this; exact hu0_nej0 this
 have hv0_nej0 : v₀ ≠ j0 := fun h => by
  have := congrArg matchF h; rw [hinv u₀, hinv z0] at this; exact hu0_ne0 (congrArg Fin.val this)
 have huv_ne : u₀ ≠ v₀ := (hfix u₀).symm
 let exip : Fin n := if u₀.1 % 2 = 0 then z0 else j0
 let u : Fin n := if qo n exip.1 u₀.1 < qo n exip.1 v₀.1 then u₀ else v₀
 let v : Fin n := if qo n exip.1 u₀.1 < qo n exip.1 v₀.1 then v₀ else u₀
 have huv_match : matchF u = v := by
  dsimp only [u, v]; split_ifs
  . rfl
  . exact hinv u₀
 have hvu_match : matchF v = u := by rw [<- huv_match, hinv u]
 have hu_ne_exip : u.1 ≠ exip.1 := by
  dsimp only [u, exip]; split_ifs <;>
   first | exact hu0_ne0 | exact hv0_ne0 | exact fun h => hu0_nej0 (Fin.ext h) | exact fun h => hv0_nej0 (Fin.ext h)
 have hv_ne_exip : v.1 ≠ exip.1 := by
  dsimp only [v, exip]; split_ifs <;>
   first | exact hu0_ne0 | exact hv0_ne0 | exact fun h => hu0_nej0 (Fin.ext h) | exact fun h => hv0_nej0 (Fin.ext h)
 have hdu_pos : 0 < qo n exip.1 u.1 := by
  have h0 := (q0e exip.2).not.mpr hu_ne_exip; omega
 have hduv : qo n exip.1 u.1 < qo n exip.1 v.1 := by
  have hne_d : qo n exip.1 u₀.1 ≠ qo n exip.1 v₀.1 := by
   intro h; apply huv_ne; apply Fin.ext; unfold qo at h; split_ifs at h <;> omega
  dsimp only [u, v]; split_ifs with h <;> omega
 have hdv_lt : qo n exip.1 v.1 < n := q1b exip.2 v.2
 have hexip_par : exip.1 % 2 = u₀.1 % 2 := by
  dsimp only [exip]; split_ifs <;> omega
 have hu_par : u.1 % 2 = u₀.1 % 2 := by dsimp only [u]; split_ifs <;> omega
 have hv_par : v.1 % 2 = u₀.1 % 2 := by dsimp only [v]; split_ifs <;> omega
 have hdu_even : qo n exip.1 u.1 % 2 = 0 := by
  rw [kc exip.2 heven]; omega
 have hdv_even : qo n exip.1 v.1 % 2 = 0 := by
  rw [kc exip.2 heven]; omega
 have hduv_even : qo n u.1 v.1 % 2 = 0 := by
  rw [kc u.2 heven]; omega
 let cycCol : Fin n -> Fin 13 := fun i =>
  if qo n exip.1 i.1 < qo n exip.1 u.1 then ql n exip.1 7 2 i.1
  else if qo n exip.1 i.1 < qo n exip.1 v.1 then ql n u.1 1 4 i.1
  else ql n v.1 8 6 i.1
 let chordCol : Fin n -> Fin 13 := fun i => if i = u \/ i = v then 5 else 0
 let c₁ : Fin 13 := if u₀.1 % 2 = 0 then 10 else 0
 let c₂ : Fin 13 := if u₀.1 % 2 = 0 then 0 else 10
 have hchord_sym : ∀ i, chordCol (matchF i) = chordCol i := by
  intro i; dsimp only [chordCol]
  by_cases hiu : i = u
  . subst hiu; rw [huv_match]; simp
  .
   by_cases hiv : i = v
   . subst hiv; rw [hvu_match]; simp
   .
    have h1 : matchF i ≠ u := fun h => hiv (by have := congrArg matchF h; rw [hinv i, huv_match] at this; exact this)
    have h2 : matchF i ≠ v := fun h => hiu (by have := congrArg matchF h; rw [hinv i, hvu_match] at this; exact this)
    simp [hiu, hiv, h1, h2]
 have hv_ok : ∀ i : Fin n,
   ({cycCol (qu hn0 i), cycCol i, if i = exip then 10 else chordCol i} : Finset (Fin 13)) ∈ b13 := by
  intro i
  by_cases hie : i = exip
  .
   subst hie
   have hcp_d := q0x hn0 exip.2 exip rfl
   have hprev : cycCol (qu hn0 exip) = 6 := by
    dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega)]
    have hcv : qo n v.1 (qu hn0 exip).1 % 2 = 1 := by
     have h1 := jo hn0 v.2 exip hv_ne_exip.symm
     have h2 : qo n v.1 exip.1 % 2 = 0 := by rw [kc v.2 heven]; omega
     omega
    unfold ql; rw [if_neg (by omega)]
   have hcur : cycCol exip = 7 := by
    dsimp only [cycCol]; rw [q13, if_pos hdu_pos]; exact qr 7 2
   rw [if_pos rfl, hprev, hcur]; exact jn.2.2.2.2.2.2.1
  .
   have hie_v : i.1 ≠ exip.1 := fun h => hie (Fin.ext h)
   have hcp_d := jo hn0 exip.2 i hie_v
   rw [if_neg hie]
   by_cases hiu : i = u
   .
    subst hiu
    have hprev : cycCol (qu hn0 u) = 2 := by
     dsimp only [cycCol]; rw [if_pos (by omega)]; exact kq hn0 exip.2 u hu_ne_exip hdu_even 7 2
    have hcur : cycCol u = 1 := by
     dsimp only [cycCol]; rw [if_neg (by omega), if_pos hduv]; exact qr 1 4
    have hch : chordCol u = 5 := by simp [chordCol]
    rw [hprev, hcur, hch]; exact qe jn.2.2.1 (by decide)
   .
    by_cases hiv : i = v
    .
     subst hiv
     have hprev : cycCol (qu hn0 v) = 4 := by
      dsimp only [cycCol]; rw [if_neg (by omega), if_pos (by omega)]; exact kq hn0 u.2 v
       (fun h => huv_ne (by dsimp only [u, v] at h; split_ifs at h <;> exact Fin.ext (by omega))) hduv_even 1 4
     have hcur : cycCol v = 8 := by
      dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega)]; exact qr 8 6
     have hch : chordCol v = 5 := by simp [chordCol]
     rw [hprev, hcur, hch]; exact jn.2.2.2.2.1
    .
     have hch : chordCol i = 0 := by simp [chordCol, hiu, hiv]
     have hiu_v : i.1 ≠ u.1 := fun h => hiu (Fin.ext h)
     have hiv_v : i.1 ≠ v.1 := fun h => hiv (Fin.ext h)
     have hdi_ne_u : qo n exip.1 i.1 ≠ qo n exip.1 u.1 := by
      intro h; apply hiu_v; unfold qo at h; split_ifs at h <;> omega
     have hdi_ne_v : qo n exip.1 i.1 ≠ qo n exip.1 v.1 := by
      intro h; apply hiv_v; unfold qo at h; split_ifs at h <;> omega
     rw [hch]
     by_cases h1 : qo n exip.1 i.1 < qo n exip.1 u.1
     .
      have hp : cycCol (qu hn0 i) = ql n exip.1 7 2 (qu hn0 i).1 := by
       dsimp only [cycCol]; rw [if_pos (by omega)]
      have hc : cycCol i = ql n exip.1 7 2 i.1 := by dsimp only [cycCol]; rw [if_pos h1]
      rw [hp, hc]; exact qp hn0 exip.2 i hie_v (qe jn.2.1 (by decide))
     .
      by_cases h2 : qo n exip.1 i.1 < qo n exip.1 v.1
      .
       have hp : cycCol (qu hn0 i) = ql n u.1 1 4 (qu hn0 i).1 := by
        dsimp only [cycCol]; rw [if_neg (by omega), if_pos (by omega)]
       have hc : cycCol i = ql n u.1 1 4 i.1 := by
        dsimp only [cycCol]; rw [if_neg h1, if_pos h2]
       rw [hp, hc]; exact qp hn0 u.2 i hiu_v jn.1
      .
       have hp : cycCol (qu hn0 i) = ql n v.1 8 6 (qu hn0 i).1 := by
        dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega)]
       have hc : cycCol i = ql n v.1 8 6 i.1 := by
        dsimp only [cycCol]; rw [if_neg h1, if_neg h2]
       rw [hp, hc]; exact qp hn0 v.2 i hiv_v jn.2.2.2.2.2.1
 have hz0_nch : chordCol z0 = 0 := by
  have hz_ne_u : z0 ≠ u := by
   dsimp only [u]; split_ifs <;> intro h
   . exact hu0_ne0 (congrArg Fin.val h.symm)
   . exact hv0_ne0 (congrArg Fin.val h.symm)
  have hz_ne_v : z0 ≠ v := by
   dsimp only [v]; split_ifs <;> intro h
   . exact hv0_ne0 (congrArg Fin.val h.symm)
   . exact hu0_ne0 (congrArg Fin.val h.symm)
  simp [chordCol, hz_ne_u, hz_ne_v]
 have hj0_nch : chordCol j0 = 0 := by
  have hj_ne_u : j0 ≠ u := by
   dsimp only [u]; split_ifs <;> intro h
   . exact hu0_nej0 h.symm
   . exact hv0_nej0 h.symm
  have hj_ne_v : j0 ≠ v := by
   dsimp only [v]; split_ifs <;> intro h
   . exact hv0_nej0 h.symm
   . exact hu0_nej0 h.symm
  simp [chordCol, hj_ne_u, hj_ne_v]
 refine ⟨cycCol, chordCol, c₁, c₂, kk 0 10, {0, 5, 10}, by decide, hchord_sym,
  by dsimp only [c₁, c₂]; split_ifs; exact qe jn.2.2.2.2.2.2.2.2 (by decide); exact jn.2.2.2.2.2.2.2.2,
  by dsimp only [c₁]; split_ifs <;> decide,
  by dsimp only [c₂]; split_ifs <;> decide, ?_, ?_, ?_⟩
 .
  have h := hv_ok z0
  by_cases hp : u₀.1 % 2 = 0
  .
   have hex_eq : exip = z0 := if_pos hp
   have hc1_eq : c₁ = 10 := if_pos hp
   rw [hex_eq, if_pos rfl] at h; rw [hc1_eq]; exact h
  .
   have hex_eq : exip = j0 := if_neg hp
   have hc1_eq : c₁ = 0 := if_neg hp
   have hne : z0 ≠ j0 := fun h' => hj0_ne0 (congrArg Fin.val h'.symm)
   rw [hex_eq, if_neg hne, hz0_nch] at h; rw [hc1_eq]; exact h
 .
  have h := hv_ok j0
  by_cases hp : u₀.1 % 2 = 0
  .
   have hex_eq : exip = z0 := if_pos hp
   have hc2_eq : c₂ = 0 := if_pos hp
   have hne : j0 ≠ z0 := fun h' => hj0_ne0 (congrArg Fin.val h')
   rw [hex_eq, if_neg hne, hj0_nch] at h; rw [hc2_eq]; exact h
  .
   have hex_eq : exip = j0 := if_neg hp
   have hc2_eq : c₂ = 10 := if_neg hp
   rw [hex_eq, if_pos rfl] at h; rw [hc2_eq]; exact h
 .
  intro i hi0 hij0
  have hine : i ≠ exip := by
   dsimp only [exip]; split_ifs
   . exact fun h => hi0 (congrArg Fin.val h)
   . exact hij0
  have h := hv_ok i; rw [if_neg hine] at h
  refine ⟨by dsimp only [chordCol]; split_ifs <;> decide, h⟩
private lemma q1e {n : ℕ} (hn4 : 4 ≤ n) (heven : n % 2 = 0)
  (matchF : Fin n -> Fin n) (hinv : ∀ i, matchF (matchF i) = i) (hfix : ∀ i, matchF i ≠ i)
  (hj0_odd : (matchF ⟨0, by omega⟩).1 % 2 = 1)
  (hbip : ∀ i : Fin n, i.1 % 2 ≠ (matchF i).1 % 2)
  (u₀ : Fin n) (hu0_pos : 0 < u₀.1) (hu0_lt : u₀.1 < (matchF ⟨0, by omega⟩).1)
  (hv0_gt : (matchF ⟨0, by omega⟩).1 < (matchF u₀).1) :
  ze (by omega : 0 < n) matchF := by
 classical
 have hn0 : 0 < n := by omega
 let z0 : Fin n := ⟨0, hn0⟩
 let j0 : Fin n := matchF z0
 have hz0v : z0.1 = 0 := rfl
 have hj0_odd' : j0.1 % 2 = 1 := hj0_odd
 have hj0_ne0 : j0.1 ≠ 0 := fun h => hfix z0 (Fin.ext (by omega))
 let v₀ := matchF u₀
 have hu0_lt' : u₀.1 < j0.1 := hu0_lt
 have hv0_gt' : j0.1 < v₀.1 := hv0_gt
 have huv_par : u₀.1 % 2 ≠ v₀.1 % 2 := hbip u₀
 let chordCol : Fin n -> Fin 13 := fun i => if i = u₀ \/ i = v₀ then 10 else 0
 have hchord_sym : ∀ i, chordCol (matchF i) = chordCol i := by
  intro i; dsimp only [chordCol]
  by_cases hiu : i = u₀
  . subst hiu; simp [v₀]
  .
   by_cases hiv : i = v₀
   . subst hiv; simp [v₀, hinv u₀]
   .
    have h1 : matchF i ≠ u₀ := fun h => hiv (by have := congrArg matchF h; rw [hinv i] at this; exact this)
    have h2 : matchF i ≠ v₀ := fun h => hiu (by have := congrArg matchF h; rw [hinv i, hinv u₀] at this; exact this)
    simp [hiu, hiv, h1, h2]
 by_cases hu_odd : u₀.1 % 2 = 1
 .
  have hv_even : v₀.1 % 2 = 0 := by omega
  let cycCol : Fin n -> Fin 13 := fun i =>
   if i.1 < u₀.1 then ql n 0 6 8 i.1
   else if i.1 < j0.1 then ql n u₀.1 7 2 i.1
   else if i.1 < v₀.1 then ql n j0.1 12 3 i.1
   else ql n v₀.1 4 1 i.1
  refine ⟨cycCol, chordCol, 12, 11, kk 12 11, {0, 10, 12, 11}, by decide, hchord_sym,
   kg.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, ?_, ?_, ?_⟩
  .
   have hcp0 : (qu hn0 z0).1 = n - 1 := by simp [qu, z0]
   have hp : cycCol (qu hn0 z0) = 1 := by
    dsimp only [cycCol]; rw [hcp0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; unfold ql qo; simp only [show v₀.1 ≤ n - 1 by omega, ↓reduceIte]; rw [if_neg (by omega)]
   have hc : cycCol z0 = 6 := by
    dsimp only [cycCol]; rw [hz0v, if_pos hu0_pos]; exact qr 6 8
   rw [hp, hc]; exact qe kg.2.2.2.2.2.2.2.1 (by decide)
  .
   have hcpj : (qu hn0 j0).1 = j0.1 - 1 := by unfold qu; simp [hj0_ne0]
   have hp : cycCol (qu hn0 j0) = 2 := by
    dsimp only [cycCol]; rw [hcpj, if_neg (by omega), if_pos (by omega)]; unfold ql qo; simp only [show u₀.1 ≤ j0.1 - 1 by omega, ↓reduceIte]; rw [if_neg (by omega)]
   have hc : cycCol j0 = 12 := by
    dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_pos hv0_gt']; exact qr 12 3
   rw [hp, hc]; exact qe kg.2.2.2.2.2.2.2.2.1 (by decide)
  .
   intro i hi0 hij0
   refine ⟨by dsimp only [chordCol]; split_ifs <;> decide, ?_⟩
   have hne_j : i.1 ≠ j0.1 := fun h => hij0 (Fin.ext h)
   have hcp : (qu hn0 i).1 = i.1 - 1 := by unfold qu; simp [hi0]
   by_cases hiu : i = u₀
   .
    subst i
    have hp : cycCol (qu hn0 u₀) = 6 := by
     dsimp only [cycCol]; rw [hcp, if_pos (by omega)]; unfold ql qo; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rw [if_pos (by omega)]
    have hc : cycCol u₀ = 7 := by
     dsimp only [cycCol]; rw [if_neg (by omega), if_pos hu0_lt']; exact qr 7 2
    have hch : chordCol u₀ = 10 := by dsimp only [chordCol]; rw [if_pos (Or.inl rfl)]
    rw [hp, hc, hch]; exact qe kg.2.2.2.2.2.1 (by decide)
   .
    by_cases hiv : i = v₀
    .
     subst hiv
     have hp : cycCol (qu hn0 v₀) = 12 := by
      dsimp only [cycCol]; rw [hcp, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; unfold ql qo; simp only [show j0.1 ≤ v₀.1 - 1 by omega, ↓reduceIte]; rw [if_pos (by omega)]
     have hc : cycCol v₀ = 4 := by
      dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact qr 4 1
     have hch : chordCol v₀ = 10 := by dsimp only [chordCol]; rw [if_pos (Or.inr rfl)]
     rw [hp, hc, hch]; exact qe kg.2.2.2.2.2.2.1 (by decide)
    .
     have hch : chordCol i = 0 := by simp [chordCol, hiu, hiv]
     have hiu_v : i.1 ≠ u₀.1 := fun h => hiu (Fin.ext h)
     have hiv_v : i.1 ≠ v₀.1 := fun h => hiv (Fin.ext h)
     rw [hch]
     by_cases h1 : i.1 < u₀.1
     .
      have hp : cycCol (qu hn0 i) = ql n 0 6 8 (qu hn0 i).1 := by dsimp only [cycCol]; rw [if_pos (by omega)]
      have hc : cycCol i = ql n 0 6 8 i.1 := by dsimp only [cycCol]; rw [if_pos h1]
      rw [hp, hc]; exact qp hn0 hn0 i hi0 kg.1
     .
      by_cases h2 : i.1 < j0.1
      .
       have hp : cycCol (qu hn0 i) = ql n u₀.1 7 2 (qu hn0 i).1 := by
        dsimp only [cycCol]; rw [if_neg (by omega), if_pos (by omega)]
       have hc : cycCol i = ql n u₀.1 7 2 i.1 := by dsimp only [cycCol]; rw [if_neg h1, if_pos h2]
       rw [hp, hc]; exact qp hn0 u₀.2 i hiu_v (qe kg.2.2.1 (by decide))
      .
       by_cases h3 : i.1 < v₀.1
       .
        have hp : cycCol (qu hn0 i) = ql n j0.1 12 3 (qu hn0 i).1 := by
         dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hc : cycCol i = ql n j0.1 12 3 i.1 := by dsimp only [cycCol]; rw [if_neg h1, if_neg h2, if_pos h3]
        rw [hp, hc]; exact qp hn0 j0.2 i hne_j kg.2.2.2.1
       .
        have hp : cycCol (qu hn0 i) = ql n v₀.1 4 1 (qu hn0 i).1 := by
         dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hc : cycCol i = ql n v₀.1 4 1 i.1 := by dsimp only [cycCol]; rw [if_neg h1, if_neg h2, if_neg h3]
        rw [hp, hc]; exact qp hn0 v₀.2 i hiv_v (qe kg.2.1 (by decide))
 .
  have hu_even : u₀.1 % 2 = 0 := by omega
  have hv_odd : v₀.1 % 2 = 1 := by omega
  let cycCol : Fin n -> Fin 13 := fun i =>
   if i.1 < u₀.1 then ql n 0 1 4 i.1
   else if i.1 < j0.1 then ql n u₀.1 12 3 i.1
   else if i.1 < v₀.1 then ql n j0.1 2 7 i.1
   else ql n v₀.1 6 8 i.1
  refine ⟨cycCol, chordCol, 12, 11, kk 12 11, {0, 10, 12, 11}, by decide, hchord_sym,
   kg.2.2.2.2.2.2.2.2.2.2.1, by decide, by decide, ?_, ?_, ?_⟩
  .
   have hcp0 : (qu hn0 z0).1 = n - 1 := by simp [qu, z0]
   have hp : cycCol (qu hn0 z0) = 6 := by
    dsimp only [cycCol]; rw [hcp0, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; unfold ql qo; simp only [show v₀.1 ≤ n - 1 by omega, ↓reduceIte]; rw [if_pos (by omega)]
   have hc : cycCol z0 = 1 := by
    dsimp only [cycCol]; rw [hz0v, if_pos hu0_pos]; exact qr 1 4
   rw [hp, hc]; exact qe kg.2.2.2.2.2.2.2.1 (by decide)
  .
   have hcpj : (qu hn0 j0).1 = j0.1 - 1 := by unfold qu; simp [hj0_ne0]
   have hp : cycCol (qu hn0 j0) = 12 := by
    dsimp only [cycCol]; rw [hcpj, if_neg (by omega), if_pos (by omega)]; unfold ql qo; simp only [show u₀.1 ≤ j0.1 - 1 by omega, ↓reduceIte]; rw [if_pos (by omega)]
   have hc : cycCol j0 = 2 := by
    dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_pos hv0_gt']; exact qr 2 7
   rw [hp, hc]; exact qe kg.2.2.2.2.2.2.2.2.1 (by decide)
  .
   intro i hi0 hij0
   refine ⟨by dsimp only [chordCol]; split_ifs <;> decide, ?_⟩
   have hne_j : i.1 ≠ j0.1 := fun h => hij0 (Fin.ext h)
   have hcp : (qu hn0 i).1 = i.1 - 1 := by unfold qu; simp [hi0]
   by_cases hiu : i = u₀
   .
    subst i
    have hp : cycCol (qu hn0 u₀) = 4 := by
     dsimp only [cycCol]; rw [hcp, if_pos (by omega)]; unfold ql qo; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; rw [if_neg (by omega)]
    have hc : cycCol u₀ = 12 := by
     dsimp only [cycCol]; rw [if_neg (by omega), if_pos hu0_lt']; exact qr 12 3
    have hch : chordCol u₀ = 10 := by dsimp only [chordCol]; rw [if_pos (Or.inl rfl)]
    rw [hp, hc, hch]; exact qe kg.2.2.2.2.2.2.1 (by decide)
   .
    by_cases hiv : i = v₀
    .
     subst hiv
     have hp : cycCol (qu hn0 v₀) = 7 := by
      dsimp only [cycCol]; rw [hcp, if_neg (by omega), if_neg (by omega), if_pos (by omega)]; unfold ql qo; simp only [show j0.1 ≤ v₀.1 - 1 by omega, ↓reduceIte]; rw [if_neg (by omega)]
     have hc : cycCol v₀ = 6 := by
      dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact qr 6 8
     have hch : chordCol v₀ = 10 := by dsimp only [chordCol]; rw [if_pos (Or.inr rfl)]
     rw [hp, hc, hch]; exact qe kg.2.2.2.2.2.1 (by decide)
    .
     have hch : chordCol i = 0 := by simp [chordCol, hiu, hiv]
     have hiu_v : i.1 ≠ u₀.1 := fun h => hiu (Fin.ext h)
     have hiv_v : i.1 ≠ v₀.1 := fun h => hiv (Fin.ext h)
     rw [hch]
     by_cases h1 : i.1 < u₀.1
     .
      have hp : cycCol (qu hn0 i) = ql n 0 1 4 (qu hn0 i).1 := by dsimp only [cycCol]; rw [if_pos (by omega)]
      have hc : cycCol i = ql n 0 1 4 i.1 := by dsimp only [cycCol]; rw [if_pos h1]
      rw [hp, hc]; exact qp hn0 hn0 i hi0 kg.2.1
     .
      by_cases h2 : i.1 < j0.1
      .
       have hp : cycCol (qu hn0 i) = ql n u₀.1 12 3 (qu hn0 i).1 := by
        dsimp only [cycCol]; rw [if_neg (by omega), if_pos (by omega)]
       have hc : cycCol i = ql n u₀.1 12 3 i.1 := by dsimp only [cycCol]; rw [if_neg h1, if_pos h2]
       rw [hp, hc]; exact qp hn0 u₀.2 i hiu_v kg.2.2.2.1
      .
       by_cases h3 : i.1 < v₀.1
       .
        have hp : cycCol (qu hn0 i) = ql n j0.1 2 7 (qu hn0 i).1 := by
         dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hc : cycCol i = ql n j0.1 2 7 i.1 := by dsimp only [cycCol]; rw [if_neg h1, if_neg h2, if_pos h3]
        rw [hp, hc]; exact qp hn0 j0.2 i hne_j kg.2.2.1
       .
        have hp : cycCol (qu hn0 i) = ql n v₀.1 6 8 (qu hn0 i).1 := by
         dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hc : cycCol i = ql n v₀.1 6 8 i.1 := by dsimp only [cycCol]; rw [if_neg h1, if_neg h2, if_neg h3]
        rw [hp, hc]; exact qp hn0 v₀.2 i hiv_v kg.1
private lemma q18 {n : ℕ} (hn0 : 0 < n) (heven : n % 2 = 0)
  (eL eR a v1 v2 d : Fin n)
  (hda_pos : 0 < qo n eL.1 a.1)
  (hdav1 : qo n eL.1 a.1 < qo n eL.1 v1.1)
  (hdv12 : qo n eL.1 v1.1 + 1 = qo n eL.1 v2.1)
  (hdv2d : qo n eL.1 v2.1 < qo n eL.1 d.1)
  (hddeR : qo n eL.1 d.1 < qo n eL.1 eR.1)
  (hdeR_lt : qo n eL.1 eR.1 < n)
  (hdeR_odd : qo n eL.1 eR.1 % 2 = 1)
  (h_av1_even : qo n a.1 v1.1 % 2 = 0)
  (h_v2d_even : qo n v2.1 d.1 % 2 = 0)
  (h_eLa_dR : qo n eL.1 a.1 % 2 = qo n d.1 eR.1 % 2) :
  let kOdd : Bool := decide (qo n eL.1 a.1 % 2 = 1)
  let dk : Fin 13 := if kOdd then 12 else 3
  let zk : Fin 13 := if kOdd then 11 else 5
  let cL : Fin 13 := kk 1 dk
  let cR : Fin 13 := kk 1 zk
  let cycCol : Fin n -> Fin 13 := fun i =>
   if qo n eL.1 i.1 < qo n eL.1 a.1 then
    if kOdd then ql n eL.1 12 3 i.1 else ql n eL.1 3 12 i.1
   else if qo n eL.1 i.1 < qo n eL.1 v1.1 then ql n a.1 4 1 i.1
   else if i = v1 then 6
   else if qo n eL.1 i.1 < qo n eL.1 d.1 then ql n v2.1 7 2 i.1
   else if qo n eL.1 i.1 < qo n eL.1 eR.1 then ql n d.1 11 5 i.1
   else ql n eR.1 1 4 i.1
  let chordCol : Fin n -> Fin 13 := fun i =>
   if i = v1 \/ i = d then 12 else if i = a \/ i = v2 then 10 else 0
  ∀ i : Fin n,
   ({cycCol (qu hn0 i), cycCol i, if i = eL then cL else if i = eR then cR else chordCol i} : Finset (Fin 13)) ∈ b13 := by
 intro kOdd dk zk cL cR cycCol chordCol i
 have hdist_inj : ∀ x y : Fin n, qo n eL.1 x.1 = qo n eL.1 y.1 -> x = y := by
  intro x y h; apply Fin.ext; unfold qo at h; split_ifs at h <;> omega
 have hne_a_v1 : a ≠ v1 := fun h => by rw [h] at hdav1; omega
 have hne_a_d : a ≠ d := fun h => by rw [h] at hdav1; omega
 have hne_v1_v2 : v1 ≠ v2 := fun h => by rw [h] at hdv12; omega
 have hne_v1_d : v1 ≠ d := fun h => by rw [h] at hdv12; omega
 have hne_v2_d : v2 ≠ d := fun h => by rw [h] at hdv2d; omega
 by_cases hiL : i = eL
 .
  subst i
  have hcp_d := q0x hn0 eL.2 eL rfl
  have hp : cycCol (qu hn0 eL) = 1 := by
   dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg (fun h => by rw [h] at hcp_d; omega),
     if_neg (by omega), if_neg (by omega)]
   have hne : eL.1 ≠ eR.1 := fun h => by
    have hc0 : qo n eL.1 eR.1 = 0 := (q0e eL.2).mpr h.symm
    omega
   have hodd_RL : qo n eR.1 eL.1 % 2 = 1 := by
    rw [kc eR.2 heven]; have := kc eL.2 (x := eR.1) heven; omega
   exact j8 hn0 eR.2 eL hne hodd_RL 1 4
  have hc : cycCol eL = dk := by
   dsimp only [cycCol, dk]; rw [q13, if_pos hda_pos]
   cases kOdd <;> simp [qr]
  rw [if_pos rfl, hp, hc]; dsimp only [cL, dk]; cases kOdd
  . exact kg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  . exact kg.2.2.2.2.2.2.2.2.2.2.2.1
 .
  have hiL_v : i.1 ≠ eL.1 := fun h => hiL (Fin.ext h)
  have hcp_d := jo hn0 eL.2 i hiL_v
  rw [if_neg hiL]
  by_cases hiR : i = eR
  .
   subst i
   have hp : cycCol (qu hn0 eR) = zk := by
    dsimp only [cycCol, zk]; rw [if_neg (by omega), if_neg (by omega), if_neg (fun h => by rw [h] at hcp_d; omega),
      if_neg (by omega), if_pos (by omega)]
    have hne : eR.1 ≠ d.1 := fun h => by
     have := hdist_inj eR d (by rw [h]); rw [this] at hddeR; omega
    by_cases hk : qo n eL.1 a.1 % 2 = 1
    .
     have hk' : kOdd = true := decide_eq_true hk
     rw [if_pos hk']; exact j8 hn0 d.2 eR hne (by omega) 11 5
    .
     have hk' : kOdd = false := decide_eq_false hk
     rw [if_neg (by simp [hk'])]; exact kq hn0 d.2 eR hne (by omega) 11 5
   have hc : cycCol eR = 1 := by
    dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg (fun h => by rw [h] at hddeR; omega),
      if_neg (by omega), if_neg (by omega)]
    exact qr 1 4
   rw [if_pos rfl, hp, hc]; dsimp only [cR, zk]; cases kOdd
   . exact qe kg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
   . exact qe kg.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
  .
   rw [if_neg hiR]
   by_cases hia : i = a
   .
    subst i
    have hp : cycCol (qu hn0 a) = 12 := by
     dsimp only [cycCol]; rw [if_pos (by omega)]
     by_cases hk : qo n eL.1 a.1 % 2 = 1
     .
      rw [if_pos (by dsimp only [kOdd]; exact decide_eq_true hk)]
      exact j8 hn0 eL.2 a hiL_v hk 12 3
     .
      have hk' : kOdd = false := decide_eq_false hk
      rw [if_neg (by simp [hk'])]; exact kq hn0 eL.2 a hiL_v (by omega) 3 12
    have hc : cycCol a = 4 := by
     dsimp only [cycCol]; rw [if_neg (by omega), if_pos hdav1]; exact qr 4 1
    have hch : chordCol a = 10 := by
     dsimp only [chordCol]; rw [if_neg (by rintro (h | h); exact hne_a_v1 h; exact hne_a_d h), if_pos (Or.inl rfl)]
    rw [hp, hc, hch]; exact qe kg.2.2.2.2.2.2.1 (by decide)
   .
    by_cases hiv1 : i = v1
    .
     subst i
     have hp : cycCol (qu hn0 v1) = 1 := by
      dsimp only [cycCol]; rw [if_neg (by omega), if_pos (by omega)]; exact kq hn0 a.2 v1 (fun h => hne_a_v1 (Fin.ext h.symm)) h_av1_even 4 1
     have hc : cycCol v1 = 6 := by
      dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
     have hch : chordCol v1 = 12 := by dsimp only [chordCol]; rw [if_pos (Or.inl rfl)]
     rw [hp, hc, hch]; exact qe kg.2.2.2.2.2.2.2.1 (by decide)
    .
     by_cases hiv2 : i = v2
     .
      subst i
      have hcp_v1 : qu hn0 v2 = v1 := hdist_inj _ _ (by omega)
      have hp : cycCol (qu hn0 v2) = 6 := by
       rw [hcp_v1]; dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      have hc : cycCol v2 = 7 := by
       dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg hne_v1_v2.symm, if_pos hdv2d]; exact qr 7 2
      have hch : chordCol v2 = 10 := by
       dsimp only [chordCol]; rw [if_neg (by rintro (h | h); exact hne_v1_v2 h.symm; exact hne_v2_d h), if_pos (Or.inr rfl)]
      rw [hp, hc, hch]; exact qe kg.2.2.2.2.2.1 (by decide)
     .
      by_cases hid : i = d
      .
       subst i
       have hp : cycCol (qu hn0 d) = 2 := by
        dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg (fun h => by rw [h] at hcp_d; omega), if_pos (by omega)]; exact kq hn0 v2.2 d (fun h => hne_v2_d (Fin.ext h.symm)) h_v2d_even 7 2
       have hc : cycCol d = 11 := by
        dsimp only [cycCol]; rw [if_neg (by omega), if_neg (by omega), if_neg hne_v1_d.symm, if_neg (by omega), if_pos hddeR]; exact qr 11 5
       have hch : chordCol d = 12 := by dsimp only [chordCol]; rw [if_pos (Or.inr rfl)]
       rw [hp, hc, hch]; exact qe kg.2.2.2.2.2.2.2.2.2.1 (by decide)
      .
       have hch : chordCol i = 0 := by dsimp only [chordCol]; rw [if_neg (by tauto), if_neg (by tauto)]
       have hne_da : qo n eL.1 i.1 ≠ qo n eL.1 a.1 := fun h => hia (hdist_inj i a h)
       have hne_dv1 : qo n eL.1 i.1 ≠ qo n eL.1 v1.1 := fun h => hiv1 (hdist_inj i v1 h)
       have hne_dv2 : qo n eL.1 i.1 ≠ qo n eL.1 v2.1 := fun h => hiv2 (hdist_inj i v2 h)
       have hne_dd : qo n eL.1 i.1 ≠ qo n eL.1 d.1 := fun h => hid (hdist_inj i d h)
       have hne_deR : qo n eL.1 i.1 ≠ qo n eL.1 eR.1 := fun h => hiR (hdist_inj i eR h)
       have hcp_ne_v1 : qu hn0 i ≠ v1 := fun h => hiv2 (hdist_inj i v2 (by rw [h] at hcp_d; omega))
       rw [hch]
       by_cases h1 : qo n eL.1 i.1 < qo n eL.1 a.1
       .
        dsimp only [cycCol]; rw [if_pos (by omega), if_pos h1]
        cases kOdd
        . exact qp hn0 eL.2 i hiL_v (qe kg.2.2.2.1 (by decide))
        . exact qp hn0 eL.2 i hiL_v kg.2.2.2.1
       .
        by_cases h2 : qo n eL.1 i.1 < qo n eL.1 v1.1
        .
         dsimp only [cycCol]; rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]
         exact qp hn0 a.2 i (fun h => hia (Fin.ext h)) (qe kg.2.1 (by decide))
        .
         by_cases h3 : qo n eL.1 i.1 < qo n eL.1 d.1
         .
          dsimp only [cycCol]
          rw [if_neg (by omega), if_neg (by omega), if_neg hcp_ne_v1, if_pos (by omega),
            if_neg h1, if_neg h2, if_neg hiv1, if_pos h3]
          exact qp hn0 v2.2 i (fun h => hiv2 (Fin.ext h)) (qe kg.2.2.1 (by decide))
         .
          by_cases h4 : qo n eL.1 i.1 < qo n eL.1 eR.1
          .
           dsimp only [cycCol]
           rw [if_neg (by omega), if_neg (by omega), if_neg hcp_ne_v1, if_neg (by omega), if_pos (by omega),
             if_neg h1, if_neg h2, if_neg hiv1, if_neg h3, if_pos h4]
           exact qp hn0 d.2 i (fun h => hid (Fin.ext h)) kg.2.2.2.2.1
          .
           dsimp only [cycCol]
           rw [if_neg (by omega), if_neg (by omega), if_neg hcp_ne_v1, if_neg (by omega), if_neg (by omega),
             if_neg h1, if_neg h2, if_neg hiv1, if_neg h3, if_neg h4]
           exact qp hn0 eR.2 i (fun h => hiR (Fin.ext h)) kg.2.1
private lemma q1d {n : ℕ} (hn4 : 4 ≤ n) (heven : n % 2 = 0)
  (matchF : Fin n -> Fin n) (hinv : ∀ i, matchF (matchF i) = i) (hfix : ∀ i, matchF i ≠ i)
  (hno_par : ∀ i : Fin n, i.1 ≠ 0 -> i ≠ matchF ⟨0, by omega⟩ ->
   (matchF i).1 ≠ (z1 (by omega) i).1 /\ i.1 ≠ (z1 (by omega) (matchF i)).1)
  (hj0_odd : (matchF ⟨0, by omega⟩).1 % 2 = 1)
  (hbip : ∀ i : Fin n, i.1 % 2 ≠ (matchF i).1 % 2)
  (hcross : ∀ u : Fin n, 0 < u.1 -> u.1 < (matchF ⟨0, by omega⟩).1 -> (matchF u).1 ≤ (matchF ⟨0, by omega⟩).1) :
  ze (by omega : 0 < n) matchF := by
 classical
 have hn0 : 0 < n := by omega
 let z0 : Fin n := ⟨0, hn0⟩
 let j0 : Fin n := matchF z0
 have hz0v : z0.1 = 0 := rfl
 have hj0_odd' : j0.1 % 2 = 1 := hj0_odd
 have hj0_ne0 : j0.1 ≠ 0 := fun h => hfix z0 (Fin.ext (by omega))
 have hcross' : ∀ u : Fin n, 0 < u.1 -> u.1 < j0.1 -> (matchF u).1 ≤ j0.1 := hcross
 have hno_cross : ∀ i : Fin n,
   (0 < i.1 /\ i.1 < j0.1 -> 0 < (matchF i).1 /\ (matchF i).1 < j0.1) /\
   (j0.1 < i.1 -> j0.1 < (matchF i).1) := by
  intro i; constructor
  .
   rintro ⟨h1, h2⟩
   have hle := hcross' i h1 h2
   have hne0 : (matchF i).1 ≠ 0 := fun h => by
    have := congrArg matchF (Fin.ext (by omega) : matchF i = z0); rw [hinv i] at this
    have := congrArg Fin.val this; omega
   have hnej : (matchF i).1 ≠ j0.1 := fun h => by
    have := congrArg matchF (Fin.ext h : matchF i = j0); rw [hinv i, hinv z0] at this
    have := congrArg Fin.val this; omega
   omega
  .
   intro hgt
   by_contra hle
   have hne0 : (matchF i).1 ≠ 0 := fun h => by
    have := congrArg matchF (Fin.ext (by omega) : matchF i = z0); rw [hinv i] at this
    have := congrArg Fin.val this; omega
   have hnej : (matchF i).1 ≠ j0.1 := fun h => by
    have := congrArg matchF (Fin.ext h : matchF i = j0); rw [hinv i, hinv z0] at this
    have := congrArg Fin.val this; omega
   have hbad := hcross' (matchF i) (by omega) (by omega)
   rw [hinv i] at hbad; omega
 have hex_side : ∃ (eL eR a v1 v2 d : Fin n),
   ((eL = z0 /\ eR = j0) \/ (eL = j0 /\ eR = z0)) /\
   0 < qo n eL.1 a.1 /\
   qo n eL.1 a.1 < qo n eL.1 v1.1 /\
   qo n eL.1 v1.1 + 1 = qo n eL.1 v2.1 /\
   qo n eL.1 v2.1 < qo n eL.1 d.1 /\
   qo n eL.1 d.1 < qo n eL.1 eR.1 /\
   matchF v1 = d /\ matchF v2 = a := by
  by_cases hside1 : 2 ≤ j0.1
  .
   have hcl1 : ∀ i : Fin n, 1 ≤ i.1 -> i.1 ≤ j0.1 - 1 -> 1 ≤ (matchF i).1 /\ (matchF i).1 ≤ j0.1 - 1 := by
    intro i h1 h2; have := (hno_cross i).1 ⟨by omega, by omega⟩; omega
   have hna1 : ∀ i : Fin n, 1 ≤ i.1 -> i.1 ≤ j0.1 - 1 -> (matchF i).1 ≠ i.1 + 1 /\ i.1 ≠ (matchF i).1 + 1 := by
    intro i h1 h2
    have hnp := hno_par i (by omega) (fun h => by
     have hj0_eq : (matchF ⟨0, by omega⟩).1 = j0.1 := rfl
     have := congrArg Fin.val h; omega)
    have hclm := hcl1 i h1 h2
    unfold z1 at hnp; simp only at hnp; rw [if_neg (by omega), if_neg (by omega)] at hnp; exact hnp
   obtain ⟨a, v1, v2, d, h1, h2, h3, h4, h5, h6, h7⟩ :=
    kz matchF hinv hfix (by omega : 1 < j0.1 - 1) (by omega) hcl1 hna1
   refine ⟨z0, j0, a, v1, v2, d, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, h6, h7⟩ <;>
    (unfold qo; rw [hz0v]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; omega)
  .
   have hj1 : j0.1 = 1 := by omega
   have hcl2 : ∀ i : Fin n, j0.1 + 1 ≤ i.1 -> i.1 ≤ n - 1 -> j0.1 + 1 ≤ (matchF i).1 /\ (matchF i).1 ≤ n - 1 := by
    intro i h1 h2; have := (hno_cross i).2 (by omega); omega
   have hna2 : ∀ i : Fin n, j0.1 + 1 ≤ i.1 -> i.1 ≤ n - 1 -> (matchF i).1 ≠ i.1 + 1 /\ i.1 ≠ (matchF i).1 + 1 := by
    intro i h1 h2
    have hnp := hno_par i (by omega) (fun h => by
     have hj0_eq : (matchF ⟨0, by omega⟩).1 = j0.1 := rfl
     have := congrArg Fin.val h; omega)
    have hclm := hcl2 i h1 h2
    unfold z1 at hnp; simp only at hnp; constructor
    .
     intro heq; have hne_n : i.1 + 1 ≠ n := by omega
     have h1' := hnp.1; rw [if_neg hne_n] at h1'; exact h1' heq
    .
     intro heq; have hne_n : (matchF i).1 + 1 ≠ n := by omega
     have h2' := hnp.2; rw [if_neg hne_n] at h2'; exact h2' heq
   obtain ⟨a, v1, v2, d, h1, h2, h3, h4, h5, h6, h7⟩ :=
    kz matchF hinv hfix (by omega : j0.1 + 1 < n - 1) (by omega) hcl2 hna2
   refine ⟨j0, z0, a, v1, v2, d, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, h6, h7⟩ <;>
    (unfold qo; (try rw [hz0v]); split_ifs <;> omega)
 obtain ⟨eL, eR, a, v1, v2, d, heLR, hda_pos, hdav1, hdv12, hdv2d, hddeR, hmv1, hmv2⟩ := hex_side
 have hdeR_lt : qo n eL.1 eR.1 < n := q1b eL.2 eR.2
 have hdeR_odd : qo n eL.1 eR.1 % 2 = 1 := by
  rw [kc eL.2 heven]; rcases heLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
 have h_av1_even : qo n a.1 v1.1 % 2 = 0 := by
  have hb := hbip v2; rw [hmv2] at hb
  have h1 := kc eL.2 (x := v1.1) heven
  have h2 := kc eL.2 (x := v2.1) heven
  rw [kc a.2 heven]; omega
 have h_v2d_even : qo n v2.1 d.1 % 2 = 0 := by
  have hb := hbip v1; rw [hmv1] at hb
  have h1 := kc eL.2 (x := v1.1) heven
  have h2 := kc eL.2 (x := v2.1) heven
  rw [kc v2.2 heven]; omega
 have h_eLa_dR : qo n eL.1 a.1 % 2 = qo n d.1 eR.1 % 2 := by
  have h1 := kc eL.2 (x := a.1) heven
  have h2 := kc eL.2 (x := v1.1) heven
  have h3 := kc eL.2 (x := v2.1) heven
  have h4 := kc eL.2 (x := d.1) heven
  have h5 := kc d.2 (x := eR.1) heven
  have h6 := kc eL.2 (x := eR.1) heven
  have h7 := kc a.2 (x := v1.1) heven
  have h8 := kc v2.2 (x := d.1) heven
  omega
 let kOdd : Bool := decide (qo n eL.1 a.1 % 2 = 1)
 let dk : Fin 13 := if kOdd then 12 else 3
 let zk : Fin 13 := if kOdd then 11 else 5
 let cL : Fin 13 := kk 1 dk
 let cR : Fin 13 := kk 1 zk
 let cycCol : Fin n -> Fin 13 := fun i =>
  if qo n eL.1 i.1 < qo n eL.1 a.1 then
   if kOdd then ql n eL.1 12 3 i.1 else ql n eL.1 3 12 i.1
  else if qo n eL.1 i.1 < qo n eL.1 v1.1 then ql n a.1 4 1 i.1
  else if i = v1 then 6
  else if qo n eL.1 i.1 < qo n eL.1 d.1 then ql n v2.1 7 2 i.1
  else if qo n eL.1 i.1 < qo n eL.1 eR.1 then ql n d.1 11 5 i.1
  else ql n eR.1 1 4 i.1
 let chordCol : Fin n -> Fin 13 := fun i =>
  if i = v1 \/ i = d then 12 else if i = a \/ i = v2 then 10 else 0
 have hmd : matchF d = v1 := by rw [<- hmv1, hinv v1]
 have hma : matchF a = v2 := by rw [<- hmv2, hinv v2]
 have hchord_sym : ∀ i, chordCol (matchF i) = chordCol i := by
  intro i; dsimp only [chordCol]
  by_cases h1 : i = v1
  . subst h1; simp [hmv1]
  .
   by_cases h2 : i = d
   . subst h2; simp [hmd]
   .
    have hm1 : matchF i ≠ v1 := fun h => h2 (by have := congrArg matchF h; rw [hinv i, hmv1] at this; exact this)
    have hm2 : matchF i ≠ d := fun h => h1 (by have := congrArg matchF h; rw [hinv i, hmd] at this; exact this)
    have hL : ¬ (matchF i = v1 \/ matchF i = d) := by tauto
    have hR : ¬ (i = v1 \/ i = d) := by tauto
    rw [if_neg hL, if_neg hR]
    by_cases h3 : i = a
    . subst h3; rw [if_pos (Or.inr hma), if_pos (Or.inl rfl)]
    .
     by_cases h4 : i = v2
     . subst h4; rw [if_pos (Or.inl hmv2), if_pos (Or.inr rfl)]
     .
      have hm3 : matchF i ≠ a := fun h => h4 (by have := congrArg matchF h; rw [hinv i, hma] at this; exact this)
      have hm4 : matchF i ≠ v2 := fun h => h3 (by have := congrArg matchF h; rw [hinv i, hmv2] at this; exact this)
      rw [if_neg (by tauto), if_neg (by tauto)]
 have hv_ok := q18 hn0 heven eL eR a v1 v2 d hda_pos hdav1 hdv12 hdv2d hddeR hdeR_lt hdeR_odd h_av1_even h_v2d_even h_eLa_dR
 let c₁ : Fin 13 := if eL = z0 then cL else cR
 let c₂ : Fin 13 := if eL = z0 then cR else cL
 let used : Finset (Fin 13) := {0, 10, 12, cL, cR}
 have hused_card : used.card ≤ 5 := by
  dsimp only [used, cL, cR, dk, zk]; cases kOdd <;> decide
 have hvstar : ({c₁, c₂, kk cL cR} : Finset (Fin 13)) ∈ b13 := by
  dsimp only [c₁, c₂, cL, cR, dk, zk]
  by_cases he : eL = z0
  .
   simp only [he, ↓reduceIte]; cases kOdd
   . exact kg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
   . exact kg.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  .
   simp only [he, ↓reduceIte]; cases kOdd
   . exact qe kg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide)
   . exact qe kg.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
 refine ⟨cycCol, chordCol, c₁, c₂, kk cL cR, used, hused_card, hchord_sym, hvstar,
  by dsimp only [c₁, used]; split_ifs <;> simp,
  by dsimp only [c₂, used]; split_ifs <;> simp, ?_, ?_, ?_⟩
 .
  have h := hv_ok z0
  rcases heLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  . dsimp only [c₁]; rw [if_pos rfl] at h ⊢; exact h
  .
   dsimp only [c₁]; rw [if_neg (fun h' => hj0_ne0 (congrArg Fin.val h'))]
   rw [if_neg (fun h' => hj0_ne0 (congrArg Fin.val h'.symm)), if_pos rfl] at h; exact h
 .
  have h := hv_ok j0
  rcases heLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  . dsimp only [c₂]; rw [if_pos rfl]; rw [if_neg (fun h' => hj0_ne0 (congrArg Fin.val h')), if_pos rfl] at h; exact h
  . dsimp only [c₂]; rw [if_neg (fun h' => hj0_ne0 (congrArg Fin.val h'))]; rw [if_pos rfl] at h; exact h
 .
  intro i hi0 hij0
  have hiL : i ≠ eL := by
   rcases heLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   . exact fun h => hi0 (congrArg Fin.val h)
   . exact hij0
  have hiR : i ≠ eR := by
   rcases heLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
   . exact hij0
   . exact fun h => hi0 (congrArg Fin.val h)
  have h := hv_ok i; rw [if_neg hiL, if_neg hiR] at h
  refine ⟨by dsimp only [chordCol, used]; split_ifs <;> simp, h⟩
theorem jz {n : ℕ} (hn4 : 4 ≤ n) (heven : n % 2 = 0)
  (matchF : Fin n -> Fin n)
  (hinv : ∀ i, matchF (matchF i) = i) (hfix : ∀ i, matchF i ≠ i)
  (hno_par : ∀ i : Fin n, i.1 ≠ 0 -> i ≠ matchF ⟨0, by omega⟩ ->
   (matchF i).1 ≠ (z1 (by omega) i).1 /\ i.1 ≠ (z1 (by omega) (matchF i)).1) :
  ze (by omega : 0 < n) matchF := by
 have hn0 : 0 < n := by omega
 let z0 : Fin n := ⟨0, hn0⟩
 let j0 : Fin n := matchF z0
 by_cases hj0_even : j0.1 % 2 = 0
 . exact q1g hn4 heven matchF hfix hj0_even
 .
  have hj0_odd : j0.1 % 2 = 1 := by omega
  by_cases hodd_ch : ∃ u : Fin n, u.1 ≠ 0 /\ u ≠ j0 /\ u.1 % 2 = (matchF u).1 % 2
  .
   obtain ⟨u₀, hu0_ne0, hu0_nej0, hu0_par⟩ := hodd_ch
   exact q1f hn4 heven matchF hinv hfix hj0_odd u₀ hu0_ne0 hu0_nej0 hu0_par
  .
   push Not at hodd_ch
   have hbip : ∀ i : Fin n, i.1 % 2 ≠ (matchF i).1 % 2 := by
    intro i
    by_cases hi0 : i.1 = 0
    . have : i = z0 := Fin.ext hi0; subst this; exact by change 0 % 2 ≠ j0.1 % 2; omega
    .
     by_cases hij0 : i = j0
     . subst hij0; rw [hinv z0]; exact by change j0.1 % 2 ≠ 0 % 2; omega
     . exact hodd_ch i hi0 hij0
   by_cases hcross : ∃ u : Fin n, 0 < u.1 /\ u.1 < j0.1 /\ j0.1 < (matchF u).1
   .
    obtain ⟨u₀, h1, h2, h3⟩ := hcross
    exact q1e hn4 heven matchF hinv hfix hj0_odd hbip u₀ h1 h2 h3
   .
    push Not at hcross
    exact q1d hn4 heven matchF hinv hfix hno_par hj0_odd hbip hcross
omit [Fintype V] [DecidableEq E] in
def za (G : MG V E) (χ : E -> Fin 3) : Prop :=
 ∀ v : V, ∀ e₁ ∈ G.q0 v, ∀ e₂ ∈ G.q0 v, e₁ ≠ e₂ -> χ e₁ ≠ χ e₂
omit [Fintype V] in
lemma z7 {G : MG V E} (hcubic : G.qv)
  {χ : E -> Fin 3} (hχ : G.za χ) (v : V) (c : Fin 3) :
  ∃! e : E, e ∈ G.q0 v /\ χ e = c := by
 have hinj : Set.InjOn χ (G.q0 v : Set E) := fun e₁ h1 e₂ h2 heq => by
  by_contra hne; exact hχ v e₁ h1 e₂ h2 hne heq
 have himg_card : ((G.q0 v).image χ).card = 3 := by
  rw [card_image_of_injOn hinj, hcubic v]
 have himg_univ : (G.q0 v).image χ = Finset.univ :=
  Finset.eq_univ_of_card _ (by simpa using himg_card)
 have hmem : c ∈ (G.q0 v).image χ := by rw [himg_univ]; exact mem_univ c
 obtain ⟨e, hev, hec⟩ := mem_image.mp hmem; exact ⟨e, ⟨hev, hec⟩, fun e' ⟨he'v, he'c⟩ => hinj he'v hev (he'c.trans hec.symm)⟩
omit [Fintype V] in
noncomputable def colorEdge {G : MG V E} (hcubic : G.qv)
  {χ : E -> Fin 3} (hχ : G.za χ) (v : V) (c : Fin 3) : E :=
 (z7 hcubic hχ v c).choose
omit [Fintype V] in
lemma qq {G : MG V E} (hcubic : G.qv)
  {χ : E -> Fin 3} (hχ : G.za χ) (v : V) (c : Fin 3) :
  colorEdge hcubic hχ v c ∈ G.q0 v /\ χ (colorEdge hcubic hχ v c) = c :=
 (z7 hcubic hχ v c).choose_spec.1
omit [Fintype V] in
lemma qa {G : MG V E} (hcubic : G.qv)
  {χ : E -> Fin 3} (hχ : G.za χ) {v : V} {c : Fin 3} {e : E}
  (hev : e ∈ G.q0 v) (hec : χ e = c) : colorEdge hcubic hχ v c = e :=
 ((z7 hcubic hχ v c).choose_spec.2 e ⟨hev, hec⟩).symm
omit [Fintype V] [Fintype E] [DecidableEq E] in
def qs (G : MG V E) (e : E) (v : V) : V :=
 if (G.ends e).1 = v then (G.ends e).2 else (G.ends e).1
omit [Fintype V] [DecidableEq E] in
lemma qt {G : MG V E} {e : E} {v : V} (hev : e ∈ G.q0 v) :
  e ∈ G.q0 (G.qs e v) /\
  G.qs e v ≠ v /\
  G.qs e (G.qs e v) = v /\
  s((G.ends e).1, (G.ends e).2) = s(v, G.qs e v) := by
 rw [q1] at hev; rcases hev with h1 | h2
 .
  have hne : (G.ends e).2 ≠ v := fun h => G.loopless e (h1.trans h.symm)
  refine ⟨(q1 _ _ _).mpr (Or.inr (by simp [qs, h1])),
   by simp [qs, h1, hne], ?_, by simp [qs, h1]⟩
  unfold qs; rw [if_pos h1, if_neg (G.loopless e), h1]
 .
  have hne : (G.ends e).1 ≠ v := fun h => G.loopless e (h.trans h2.symm)
  refine ⟨(q1 _ _ _).mpr (Or.inl (by simp [qs, hne])),
   by simp [qs, hne], ?_, by simp [qs, hne, h2, Sym2.eq_swap]⟩
  unfold qs; rw [if_neg hne, if_pos rfl, h2]
omit [Fintype V] in
noncomputable def qh {G : MG V E} (hcubic : G.qv)
  {χ : E -> Fin 3} (hχ : G.za χ) (c : Fin 3) (v : V) : V :=
 G.qs (colorEdge hcubic hχ v c) v
omit [Fintype V] in
lemma km {G : MG V E} (hcubic : G.qv)
  {χ : E -> Fin 3} (hχ : G.za χ) (c : Fin 3) (v : V) :
  qh hcubic hχ c v ≠ v /\
  colorEdge hcubic hχ (qh hcubic hχ c v) c = colorEdge hcubic hχ v c /\
  qh hcubic hχ c (qh hcubic hχ c v) = v := by
 have hsp := qq hcubic hχ v c
 have hoe := qt hsp.1
 have hce : colorEdge hcubic hχ (qh hcubic hχ c v) c = colorEdge hcubic hχ v c :=
  qa hcubic hχ hoe.1 hsp.2
 refine ⟨hoe.2.1, hce, ?_⟩; change G.qs (colorEdge hcubic hχ (qh hcubic hχ c v) c) (qh hcubic hχ c v) = v; rw [hce]; exact hoe.2.2.1
def k2 {V : Type} (f₀ f₁ : V -> V) (u : V) : ℕ -> V
 | 0 => u
 | k + 1 => (if k % 2 = 0 then f₀ else f₁) (k2 f₀ f₁ u k)
lemma ki {V : Type} {f₀ f₁ : V -> V}
  (hf0 : ∀ v, f₀ (f₀ v) = v) (hf1 : ∀ v, f₁ (f₁ v) = v) (u : V) (k : ℕ) :
  (if k % 2 = 0 then f₀ else f₁) (k2 f₀ f₁ u (k + 1)) = k2 f₀ f₁ u k := by
 dsimp only [k2]; split_ifs
 . exact hf0 _
 . exact hf1 _
lemma jb {V : Type} {f₀ f₁ : V -> V}
  (hf0 : ∀ v, f₀ (f₀ v) = v) (hf1 : ∀ v, f₁ (f₁ v) = v)
  (hn0 : ∀ v, f₀ v ≠ v) (hn1 : ∀ v, f₁ v ≠ v) (u : V) :
  ∀ {a b : ℕ}, a < b -> a % 2 ≠ b % 2 -> k2 f₀ f₁ u a ≠ k2 f₀ f₁ u b := by
 intro a b hab hpar heq
 suffices h : ∀ d a b : ℕ, b - a = d -> a < b -> a % 2 ≠ b % 2 -> k2 f₀ f₁ u a ≠ k2 f₀ f₁ u b from
  h (b - a) a b rfl hab hpar heq
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
  intro a b hd hab hpar heq
  by_cases h1 : b = a + 1
  .
   subst h1
   dsimp only [k2] at heq
   split_ifs at heq
   . exact hn0 _ heq.symm
   . exact hn1 _ heq.symm
  .
   have hlt : a + 1 < b - 1 := by omega
   have hpar' : (a + 1) % 2 ≠ (b - 1) % 2 := by omega
   have hsame_par : a % 2 = (b - 1) % 2 := by omega
   have heq' : k2 f₀ f₁ u (a + 1) = k2 f₀ f₁ u (b - 1) := by
    have hstep := ki hf0 hf1 u (b - 1)
    have hbm : b - 1 + 1 = b := by omega
    rw [hbm] at hstep; dsimp only [k2]; rw [<- hstep, <- heq, if_congr (by omega : a % 2 = 0 ↔ (b - 1) % 2 = 0) rfl rfl]
   exact ih ((b - 1) - (a + 1)) (by omega) (a + 1) (b - 1) rfl hlt hpar' heq'
lemma jp {V : Type} {f₀ f₁ : V -> V}
  (hf0 : ∀ v, f₀ (f₀ v) = v) (hf1 : ∀ v, f₁ (f₁ v) = v) (u : V) {L : ℕ} (hL : L % 2 = 1) :
  ∀ k ≤ L, k2 f₀ f₁ (k2 f₀ f₁ u L) k = k2 f₀ f₁ u (L - k) := by
 intro k hk
 induction k with
 | zero => simp [k2]
 | succ k ih =>
  have hstep := ki hf0 hf1 u (L - (k + 1))
  have hadd : L - (k + 1) + 1 = L - k := by omega
  rw [hadd] at hstep; dsimp only [k2]; rw [ih (by omega), <- hstep, if_congr (by omega : k % 2 = 0 ↔ (L - (k + 1)) % 2 = 0) rfl rfl]
lemma j5 {V : Type} [Fintype V] {f₀ f₁ : V -> V}
  (hf0 : ∀ v, f₀ (f₀ v) = v) (hf1 : ∀ v, f₁ (f₁ v) = v) (u : V) :
  ∃ m : ℕ, 0 < m /\ k2 f₀ f₁ u (2 * m) = u := by
 let g : V -> V := fun v => f₁ (f₀ v)
 have hg_inj : Function.Injective g := fun x y h => by
  have := congrArg f₁ h; rw [hf1, hf1] at this
  have := congrArg f₀ this; rw [hf0, hf0] at this; exact this
 have hg_iter : ∀ k : ℕ, g^[k] u = k2 f₀ f₁ u (2 * k) := by
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
   rw [Function.iterate_succ_apply', ih]
   have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
   rw [h1]; dsimp only [k2, g]; rw [if_neg (by omega), if_pos (by omega)]
 have hnot_inj : ¬ Function.Injective (fun k : ℕ => g^[k] u) := fun hinj => by
  have hle := Fintype.card_le_of_injective (fun k : Fin (Fintype.card V + 1) => g^[k.1] u)
   (fun a b h => Fin.ext (hinj h))
  simp at hle
 unfold Function.Injective at hnot_inj; push Not at hnot_inj; obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
 wlog hlt : a < b generalizing a b
 . exact this b a hab_eq.symm hab_ne.symm (by omega)
 have hdiff : g^[b - a] u = u := by
  have hsplit : g^[a] (g^[b - a] u) = g^[a] u := by
   rw [<- Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]; exact hab_eq.symm
  exact hg_inj.iterate a hsplit
 exact ⟨b - a, by omega, (hg_iter (b - a)).symm.trans hdiff⟩
lemma q1h {G : MG V E} (hcubic : G.qv) {e₀ : E}
  (hSimple : G.kl e₀) {χ : E -> Fin 3} (hχ : G.za χ) (he0 : χ e₀ = 0) :
  let v₀ := (G.ends e₀).1
  ∃ (n : ℕ) (hn4 : 4 ≤ n) (heven : n % 2 = 0) (w : Fin n -> V),
   Function.Injective w /\
   w ⟨0, by omega⟩ = v₀ /\
   (∀ i : Fin n,
    qh hcubic hχ (if i.1 % 2 = 0 then 1 else 2) (w i) = w (z1 (by omega) i)) /\
   (∀ v : V, (∃ i : Fin n, w i = v) ->
    (∃ j : Fin n, w j = qh hcubic hχ 1 v) /\
    (∃ j : Fin n, w j = qh hcubic hχ 2 v)) := by
 classical
 let v₀ := (G.ends e₀).1
 let f1 := qh hcubic hχ 1
 let f2 := qh hcubic hχ 2
 have hf1 : ∀ v, f1 (f1 v) = v := fun v => (km hcubic hχ 1 v).2.2
 have hf2 : ∀ v, f2 (f2 v) = v := fun v => (km hcubic hχ 2 v).2.2
 have hn1 : ∀ v, f1 v ≠ v := fun v => (km hcubic hχ 1 v).1
 have hn2 : ∀ v, f2 v ≠ v := fun v => (km hcubic hχ 2 v).1
 have hex := j5 hf1 hf2 v₀
 set m := Nat.find hex
 obtain ⟨hm_pos, hper⟩ := Nat.find_spec hex
 have hmin : ∀ m' : ℕ, 0 < m' -> k2 f1 f2 v₀ (2 * m') = v₀ -> m ≤ m' :=
  fun m' h1 h2 => Nat.find_min' hex ⟨h1, h2⟩
 let n := 2 * m
 have hn0 : 0 < n := by omega
 let w : Fin n -> V := fun i => k2 f1 f2 v₀ i.1
 have hstep : ∀ i : Fin n,
   qh hcubic hχ (if i.1 % 2 = 0 then 1 else 2) (w i) = w (z1 hn0 i) := by
  intro i; dsimp only [w, z1]
  split_ifs with h1 h2 h2
  . exfalso; omega
  .
   have : k2 f1 f2 v₀ (i.1 + 1) = f1 (k2 f1 f2 v₀ i.1) := by dsimp only [k2]; rw [if_pos h1]
   exact this.symm
  .
   have h2m : i.1 + 1 = 2 * m := h2
   have : k2 f1 f2 v₀ (2 * m) = f2 (k2 f1 f2 v₀ i.1) := by
    rw [<- h2m]; dsimp only [k2]; rw [if_neg h1]
   change f2 (k2 f1 f2 v₀ i.1) = k2 f1 f2 v₀ 0; rw [<- this]; exact hper
  .
   have : k2 f1 f2 v₀ (i.1 + 1) = f2 (k2 f1 f2 v₀ i.1) := by dsimp only [k2]; rw [if_neg h1]
   exact this.symm
 have hpull : ∀ k x y : ℕ, k2 f1 f2 v₀ (x + k) = k2 f1 f2 v₀ (y + k) ->
   x % 2 = y % 2 -> k2 f1 f2 v₀ x = k2 f1 f2 v₀ y := by
  intro k; induction k with
  | zero => intro x y h _; simpa using h
  | succ k ih =>
   intro x y h hp
   apply ih x y _ hp
   have hbx := ki hf1 hf2 v₀ (x + k)
   have hby := ki hf1 hf2 v₀ (y + k)
   rw [show x + (k + 1) = (x + k) + 1 by omega, show y + (k + 1) = (y + k) + 1 by omega] at h; rw [<- hbx, <- hby, h, if_congr (by omega : (x + k) % 2 = 0 ↔ (y + k) % 2 = 0) rfl rfl]
 have hinj : Function.Injective w := by
  intro a b hab
  wlog hle : a.1 ≤ b.1 generalizing a b
  . exact (this hab.symm (by omega)).symm
  by_cases heq : a.1 = b.1
  . exact Fin.ext heq
  .
   exfalso
   have hlt : a.1 < b.1 := by omega
   have hab' : k2 f1 f2 v₀ a.1 = k2 f1 f2 v₀ b.1 := hab
   by_cases hpar : a.1 % 2 = b.1 % 2
   .
    by_cases hae : a.1 % 2 = 0
    .
     have h0 := hpull a.1 0 (b.1 - a.1) (by simpa [Nat.zero_add, Nat.sub_add_cancel hle] using hab') (by omega)
     have hge := hmin ((b.1 - a.1) / 2) (by omega) (by rw [show 2 * ((b.1 - a.1) / 2) = b.1 - a.1 by omega]; exact h0.symm)
     omega
    .
     have hbx := ki hf1 hf2 v₀ (a.1 - 1)
     have hby := ki hf1 hf2 v₀ (b.1 - 1)
     have ha1 : a.1 - 1 + 1 = a.1 := by omega
     have hb1 : b.1 - 1 + 1 = b.1 := by omega
     rw [ha1, if_pos (by omega)] at hbx; rw [hb1, if_pos (by omega)] at hby
     have heq_ev : k2 f1 f2 v₀ (a.1 - 1) = k2 f1 f2 v₀ (b.1 - 1) := by
      rw [<- hbx, <- hby, hab']
     have h0 := hpull (a.1 - 1) 0 (b.1 - a.1)
      (by simpa [Nat.zero_add, show b.1 - a.1 + (a.1 - 1) = b.1 - 1 by omega] using heq_ev) (by omega)
     have hge := hmin ((b.1 - a.1) / 2) (by omega) (by rw [show 2 * ((b.1 - a.1) / 2) = b.1 - a.1 by omega]; exact h0.symm)
     omega
   . exact jb hf1 hf2 hn1 hn2 v₀ hlt hpar hab'
 have hm2 : 2 ≤ m := by
  by_contra hm1
  have hmeq : m = 1 := by omega
  set e1 := colorEdge hcubic hχ v₀ 1
  set e2 := colorEdge hcubic hχ v₀ 2
  have h1sp := qq hcubic hχ v₀ 1
  have h2sp := qq hcubic hχ v₀ 2
  have h1ne0 : e1 ≠ e₀ := fun h => by have := congrArg χ h; rw [h1sp.2, he0] at this; exact absurd this (by decide)
  have h2ne0 : e2 ≠ e₀ := fun h => by have := congrArg χ h; rw [h2sp.2, he0] at this; exact absurd this (by decide)
  have h12ne : e1 ≠ e2 := fun h => by have := congrArg χ h; rw [h1sp.2, h2sp.2] at this; exact absurd this (by decide)
  have h2v : f2 v₀ = f1 v₀ := by
   have hp2 : f2 (f1 v₀) = v₀ := by
    have h' : k2 f1 f2 v₀ (2 * 1) = v₀ := hmeq ▸ hper
    simp [k2] at h'; exact h'
   have := congrArg f2 hp2; rw [hf2] at this; exact this.symm
  have hsym : s((G.ends e1).1, (G.ends e1).2) = s((G.ends e2).1, (G.ends e2).2) := by
   rw [(qt h1sp.1).2.2.2, (qt h2sp.1).2.2.2]; exact congrArg (fun x => s(v₀, x)) h2v.symm
  exact h12ne (hSimple e1 e2 h1ne0 h2ne0 hsym)
 have hclosed : ∀ v : V, (∃ i : Fin n, w i = v) ->
   (∃ j : Fin n, w j = f1 v) /\ (∃ j : Fin n, w j = f2 v) := by
  rintro v ⟨i, rfl⟩
  by_cases hie : i.1 % 2 = 0
  .
   have h1 := hstep i; rw [if_pos hie] at h1
   have hp := hstep (qu hn0 i)
   have hcp_odd : (qu hn0 i).1 % 2 = 1 := by unfold qu; simp only; split_ifs <;> omega
   rw [if_neg (by omega)] at hp
   have hcn : z1 hn0 (qu hn0 i) = i := by
    apply Fin.ext; unfold z1 qu; simp only; split_ifs <;> omega
   rw [hcn] at hp
   have h2 : f2 (w i) = w (qu hn0 i) := by rw [<- hp, hf2]
   exact ⟨⟨z1 hn0 i, h1.symm⟩, ⟨qu hn0 i, h2.symm⟩⟩
  .
   have h2 := hstep i; rw [if_neg hie] at h2
   have hp := hstep (qu hn0 i)
   have hcp_ev : (qu hn0 i).1 % 2 = 0 := by unfold qu; simp only; split_ifs <;> omega
   rw [if_pos hcp_ev] at hp
   have hcn : z1 hn0 (qu hn0 i) = i := by
    apply Fin.ext; unfold z1 qu; simp only; split_ifs <;> omega
   rw [hcn] at hp
   have h1 : f1 (w i) = w (qu hn0 i) := by rw [<- hp, hf1]
   exact ⟨⟨qu hn0 i, h1.symm⟩, ⟨z1 hn0 i, h2.symm⟩⟩
 exact ⟨n, by omega, by omega, w, hinj, rfl, hstep, hclosed⟩
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
def jd (G : MG V E) (χ : E -> Fin 3) : SimpleGraph V where
 Adj u v := u ≠ v /\ ∃ e : E, χ e ≠ 0 /\ (((G.ends e).1 = u /\ (G.ends e).2 = v) \/ ((G.ends e).1 = v /\ (G.ends e).2 = u))
 symm := ⟨fun _ _ ⟨hne, e, hc, h12⟩ => ⟨hne.symm, e, hc, h12.symm⟩⟩
 loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
omit [Fintype V] in
lemma q16 {G : MG V E} (hcubic : G.qv)
  {χ : E -> Fin 3} (hχ : G.za χ) {v₀ : V} {n : ℕ} (hn0 : 0 < n) (w : Fin n -> V)
  (hw0 : w ⟨0, hn0⟩ = v₀)
  (hstep : ∀ i : Fin n, qh hcubic hχ (if i.1 % 2 = 0 then 1 else 2) (w i) = w (z1 hn0 i))
  (hclosed : ∀ v : V, (∃ i : Fin n, w i = v) ->
   (∃ j : Fin n, w j = qh hcubic hχ 1 v) /\ (∃ j : Fin n, w j = qh hcubic hχ 2 v)) :
  ∀ v : V, (G.jd χ).Reachable v₀ v ↔ ∃ i : Fin n, w i = v := by
 intro v; constructor
 .
  rintro ⟨p⟩
  have hgen : ∀ {x y : V}, (G.jd χ).Walk x y -> (∃ i : Fin n, w i = x) -> (∃ j : Fin n, w j = y) := by
   intro x y p'
   induction p' with
   | nil => exact id
   | @cons a b c hab _ ih =>
    intro ha
    apply ih
    obtain ⟨_, e, hene0, h12⟩ := hab
    have hea : e ∈ G.q0 a := (q1 _ _ _).mpr (h12.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
    have hb_eq : b = G.qs e a := by
     unfold qs; rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . rw [if_pos h1, h2]
     . rw [if_neg (fun h => G.loopless e (h.trans h2.symm)), h1]
    have hcol_e : χ e = 1 \/ χ e = 2 := by
     revert hene0; generalize χ e = c; fin_cases c <;> decide
    rcases hcol_e with hc1 | hc2
    .
     have heq := qa hcubic hχ hea hc1
     have : qh hcubic hχ 1 a = b := by unfold qh; rw [heq, hb_eq]
     rw [<- this]; exact (hclosed a ha).1
    .
     have heq := qa hcubic hχ hea hc2
     have : qh hcubic hχ 2 a = b := by unfold qh; rw [heq, hb_eq]
     rw [<- this]; exact (hclosed a ha).2
  exact hgen p ⟨⟨0, hn0⟩, hw0⟩
 .
  rintro ⟨i, rfl⟩
  have hreach_k : ∀ k : ℕ, (hk : k < n) -> (G.jd χ).Reachable v₀ (w ⟨k, hk⟩) := by
   intro k
   induction k with
   | zero => intro _; rw [hw0]
   | succ k ih =>
    intro hk; refine (ih (by omega)).trans ?_
    have hs := hstep ⟨k, by omega⟩
    have hcn : z1 hn0 ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
     apply Fin.ext; unfold z1; simp only; rw [if_neg (by omega)]
    rw [hcn] at hs
    let c : Fin 3 := if k % 2 = 0 then 1 else 2
    let e := colorEdge hcubic hχ (w ⟨k, by omega⟩) c
    have hsp := qq hcubic hχ (w ⟨k, by omega⟩) c
    have hoe := qt hsp.1
    have hne : w ⟨k, by omega⟩ ≠ w ⟨k + 1, hk⟩ := by rw [<- hs]; exact hoe.2.1.symm
    have hcne0 : χ e ≠ 0 := by rw [hsp.2]; dsimp only [c]; split_ifs <;> decide
    have h12 : ((G.ends e).1 = w ⟨k, by omega⟩ /\ (G.ends e).2 = w ⟨k + 1, hk⟩) \/
      ((G.ends e).1 = w ⟨k + 1, hk⟩ /\ (G.ends e).2 = w ⟨k, by omega⟩) := by
     have := hoe.2.2.2; rw [show G.qs e (w ⟨k, by omega⟩) = w ⟨k + 1, hk⟩ from hs] at this
     exact Sym2.eq_iff.mp this
    exact SimpleGraph.Adj.reachable ⟨hne, e, hcne0, h12⟩
  exact hreach_k i.1 i.2
omit [Fintype V] in
private lemma q0b {G : MG V E}
  (hcubic : G.qv) {e₀ : E} (hSimple : G.kl e₀)
  {χ : E -> Fin 3} (hχ : G.za χ) (he0 : χ e₀ = 0)
  {n : ℕ} (hn4 : 4 ≤ n)
  (hχ_max : ∀ χ' : E -> Fin 3, G.za χ' -> χ' e₀ = 0 ->
   ∀ s : Finset V, (∀ v ∈ s, (G.jd χ').Reachable (G.ends e₀).1 v) -> s.card ≤ n)
  (w : Fin n -> V) (hw_inj : Function.Injective w)
  (hw0 : w ⟨0, by omega⟩ = (G.ends e₀).1)
  (hw_step : ∀ i : Fin n,
   qh hcubic hχ (if i.1 % 2 = 0 then 1 else 2) (w i) = w (z1 (by omega) i))
  (hw_closed : ∀ v : V, (∃ i : Fin n, w i = v) ->
   (∃ j : Fin n, w j = qh hcubic hχ 1 v) /\
   (∃ j : Fin n, w j = qh hcubic hχ 2 v))
  (L : Fin n -> ℕ) (matchF : Fin n -> Fin n) (hinv : ∀ i, matchF (matchF i) = i)
  (hmatch_w : ∀ i, w (matchF i) = k2 (qh hcubic hχ 0) (qh hcubic hχ 2) (w i) (L i))
  (hpath_inter_C : ∀ i v,
   v ∈ (Finset.range (L i + 1)).image (k2 (qh hcubic hχ 0) (qh hcubic hχ 2) (w i)) ->
   v ∈ Finset.univ.image w -> v = w i \/ v = w (matchF i))
  (hpath_closed_R : ∀ i v,
   v ∈ (Finset.range (L i + 1)).image (k2 (qh hcubic hχ 0) (qh hcubic hχ 2) (w i)) ->
   qh hcubic hχ 0 v ∈ (Finset.range (L i + 1)).image (k2 (qh hcubic hχ 0) (qh hcubic hχ 2) (w i)))
  (hpath_closed_B_ext : ∀ i v,
   v ∈ (Finset.range (L i + 1)).image (k2 (qh hcubic hχ 0) (qh hcubic hχ 2) (w i)) ->
   v ∉ Finset.univ.image w ->
   qh hcubic hχ 2 v ∈ (Finset.range (L i + 1)).image (k2 (qh hcubic hχ 0) (qh hcubic hχ 2) (w i))) :
  ∀ i : Fin n, i.1 ≠ 0 -> i ≠ matchF ⟨0, by omega⟩ ->
   (matchF i).1 ≠ (z1 (by omega) i).1 /\ i.1 ≠ (z1 (by omega) (matchF i)).1 := by
 classical
 have hn0 : 0 < n := by omega
 let v₀ := (G.ends e₀).1
 let v₁ := (G.ends e₀).2
 let C : Finset V := Finset.univ.image w
 have hC_iff : ∀ v : V, v ∈ C ↔ ∃ i : Fin n, w i = v := fun v => by simp [C]
 let fR := qh hcubic hχ 0
 let fB := qh hcubic hχ 2
 have hfR : ∀ v, fR (fR v) = v := fun v => (km hcubic hχ 0 v).2.2
 have hnR : ∀ v, fR v ≠ v := fun v => (km hcubic hχ 0 v).1
 let pathVerts : Fin n -> Finset V := fun i => (Finset.range (L i + 1)).image (k2 fR fB (w i))
 have hv0_inC : v₀ ∈ C := by
  dsimp only [v₀]; rw [<- hw0]; exact mem_image_of_mem w (mem_univ (⟨0, hn0⟩ : Fin n))
 have hno_par : ∀ i : Fin n, i.1 ≠ 0 -> i ≠ matchF ⟨0, hn0⟩ ->
   (matchF i).1 ≠ (z1 hn0 i).1 /\ i.1 ≠ (z1 hn0 (matchF i)).1 := by
  have haux : ∀ i : Fin n, i.1 ≠ 0 -> i ≠ matchF ⟨0, hn0⟩ -> matchF i ≠ z1 hn0 i := by
   intro i hi0 hij0 hm_eq
   let j := z1 hn0 i
   have hj_val : j.1 = if i.1 + 1 = n then 0 else i.1 + 1 := rfl
   have hwj : w j = w (matchF i) := congrArg w hm_eq.symm
   let K := pathVerts i
   set gc := colorEdge hcubic hχ (w i) (if i.1 % 2 = 0 then 1 else 2)
   have hgc_sp := qq hcubic hχ (w i) (if i.1 % 2 = 0 then 1 else 2)
   have hgc_other : G.qs gc (w i) = w j := hw_step i
   have hgc_ends : s((G.ends gc).1, (G.ends gc).2) = s(w i, w j) := by
    have hoe := qt hgc_sp.1
    exact hoe.2.2.2.trans (congrArg (fun x => s(w i, x)) hgc_other)
   have hgc_ne_e0 : gc ≠ e₀ := fun h => by
    have hc := congrArg χ h; rw [hgc_sp.2, he0] at hc; split_ifs at hc <;> exact absurd hc (by decide)
   have hv0_notK : v₀ ∉ K := fun hm => by
    rcases hpath_inter_C i v₀ hm hv0_inC with h | h
    . exact hi0 (congrArg Fin.val (hw_inj (hw0.trans h)).symm)
    .
     have heq : (⟨0, hn0⟩ : Fin n) = matchF i := hw_inj (hw0.trans h)
     have h2 := congrArg matchF heq; rw [hinv i] at h2; exact hij0 h2.symm
   set r₁ := colorEdge hcubic hχ (w i) 0
   have hr1_sp := qq hcubic hχ (w i) 0
   let a₁ := fR (w i)
   have ha1_inK : a₁ ∈ K := hpath_closed_R i (w i) (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)
   have ha1_notC : a₁ ∉ C := fun ha1C => by
    rcases hpath_inter_C i a₁ ha1_inK ha1C with h | h
    . exact hnR (w i) h
    .
     have hr1_ne_e0 : r₁ ≠ e₀ := fun heq => by
      have hinc : e₀ ∈ G.q0 (w i) := heq ▸ hr1_sp.1
      have h0in : v₀ = w i \/ v₁ = w i := (q1 _ _ _).mp hinc
      rcases h0in with h0 | h1
      . exact hi0 (congrArg Fin.val (hw_inj (h0.symm.trans hw0.symm)))
      .
       have hv1_eq : fR v₀ = v₁ := by
        have := qa hcubic hχ ((q1 _ _ _).mpr (Or.inl rfl)) he0
        unfold fR qh; rw [this]; simp [qs, v₀, v₁]
       have : v₀ ∈ K := by
        have hwi_in : w i ∈ K := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
        have hfr := hpath_closed_R i (w i) hwi_in
        change fR (w i) ∈ K at hfr; rw [<- h1, <- hv1_eq, hfR] at hfr; exact hfr
       exact hv0_notK this
     have hr1_ne_gc : r₁ ≠ gc := fun heq => by
      have hc := congrArg χ heq; rw [hr1_sp.2, hgc_sp.2] at hc; split_ifs at hc <;> exact absurd hc (by decide)
     have hsym : s((G.ends r₁).1, (G.ends r₁).2) = s((G.ends gc).1, (G.ends gc).2) := by
      have h1 := (qt hr1_sp.1).2.2.2
      have h2 : G.qs r₁ (w i) = w j := h.trans hwj.symm
      rw [h1, h2, hgc_ends]
     exact hr1_ne_gc (hSimple r₁ gc hr1_ne_e0 hgc_ne_e0 hsym)
   have hC_path_no_gc : ∀ (χ' : E -> Fin 3),
     (∀ k : Fin n, k ≠ i -> χ' (colorEdge hcubic hχ (w k) (if k.1 % 2 = 0 then 1 else 2)) ≠ 0) ->
     ∀ k : Fin n, (G.jd χ').Reachable v₀ (w k) := by
    intro χ' hkeep k
    have hstep_adj : ∀ t : Fin n, t ≠ i -> (G.jd χ').Adj (w t) (w (z1 hn0 t)) := by
     intro t hti
     let et := colorEdge hcubic hχ (w t) (if t.1 % 2 = 0 then 1 else 2)
     have htsp := qq hcubic hχ (w t) (if t.1 % 2 = 0 then 1 else 2)
     have hoe := qt htsp.1
     have hs := hw_step t
     refine ⟨by rw [<- hs]; exact hoe.2.1.symm, et, hkeep t hti, ?_⟩
     have hsym := hoe.2.2.2; rw [show G.qs et (w t) = w (z1 hn0 t) from hs] at hsym
     exact Sym2.eq_iff.mp hsym
    have hmod_cases : ∀ x : ℕ, x < 2 * n -> x % n = if x < n then x else x - n := fun x hx => by
     split_ifs with h
     . exact Nat.mod_eq_of_lt h
     . rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hwalk_from_j : ∀ d : ℕ, d < n ->
      (G.jd χ').Reachable (w j) (w ⟨(j.1 + d) % n, Nat.mod_lt _ hn0⟩) := by
     intro d; induction d with
     | zero => intro _; simp [Nat.mod_eq_of_lt j.2]
     | succ d ih =>
      intro hd; refine (ih (by omega)).trans ?_
      let cur : Fin n := ⟨(j.1 + d) % n, Nat.mod_lt _ hn0⟩
      have hcur_v : cur.1 = (j.1 + d) % n := rfl
      have hcur_ne : cur ≠ i := by
       intro h; have hv := congrArg Fin.val h; rw [hcur_v] at hv
       have hm := hmod_cases (j.1 + d) (by have := j.2; omega)
       rw [hm] at hv; have hi2 := i.2; split_ifs at hv hj_val <;> omega
      have hcn : z1 hn0 cur = ⟨(j.1 + (d + 1)) % n, Nat.mod_lt _ hn0⟩ := by
       apply Fin.ext; unfold z1; dsimp only; rw [hcur_v]
       have hm1 := hmod_cases (j.1 + d) (by have := j.2; omega)
       have hm2 := hmod_cases (j.1 + (d + 1)) (by have := j.2; omega)
       rw [hm1, hm2]; split_ifs <;> omega
      rw [<- hcn]; exact SimpleGraph.Adj.reachable (hstep_adj cur hcur_ne)
    have hreach_j : ∀ t : Fin n, (G.jd χ').Reachable (w j) (w t) := by
     intro t
     have hd := q1b j.2 t.2
     have hmod : (j.1 + qo n j.1 t.1) % n = t.1 := by
      have hj2 := j.2; have ht2 := t.2
      have hm := hmod_cases (j.1 + qo n j.1 t.1) (by omega)
      rw [hm]; unfold qo at *; split_ifs <;> omega
     have := hwalk_from_j (qo n j.1 t.1) hd
     simpa [hmod] using this
    have h0r := (hreach_j ⟨0, hn0⟩).symm
    rw [hw0] at h0r; exact h0r.trans (hreach_j k)
   have hK_rb_closed : ∀ e : E, (χ e = 0 \/ (χ e = 2 /\ (G.ends e).1 ∉ C)) ->
     ((G.ends e).1 ∈ K ↔ (G.ends e).2 ∈ K) := by
    intro e hc
    have h1inc : e ∈ G.q0 (G.ends e).1 := (q1 _ _ _).mpr (Or.inl rfl)
    have h2inc : e ∈ G.q0 (G.ends e).2 := (q1 _ _ _).mpr (Or.inr rfl)
    rcases hc with hR | ⟨hB, h1nC⟩
    .
     have he1 := qa hcubic hχ h1inc hR
     have he2 := qa hcubic hχ h2inc hR
     have hs1 : fR (G.ends e).1 = (G.ends e).2 := by unfold fR qh; rw [he1]; simp [qs]
     have hs2 : fR (G.ends e).2 = (G.ends e).1 := by
      unfold fR qh; rw [he2]; simp [qs, G.loopless e]
     exact ⟨fun h => hs1 ▸ hpath_closed_R i _ h, fun h => hs2 ▸ hpath_closed_R i _ h⟩
    .
     have he1 := qa hcubic hχ h1inc hB
     have he2 := qa hcubic hχ h2inc hB
     have hs1 : fB (G.ends e).1 = (G.ends e).2 := by unfold fB qh; rw [he1]; simp [qs]
     have hs2 : fB (G.ends e).2 = (G.ends e).1 := by
      unfold fB qh; rw [he2]; simp [qs, G.loopless e]
     have h2nC : (G.ends e).2 ∉ C := fun h2C => h1nC (by
      rw [<- hs2]; exact (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp h2C)).2))
     exact ⟨fun h => hs1 ▸ hpath_closed_B_ext i _ h h1nC, fun h => hs2 ▸ hpath_closed_B_ext i _ h h2nC⟩
   by_cases hi_odd : i.1 % 2 = 1
   ·
    have hgc_B : χ gc = 2 := by rw [hgc_sp.2, if_neg (by omega)]
    let inQ : E -> Prop := fun e => e = gc \/ ((χ e = 0 \/ (χ e = 2 /\ (G.ends e).1 ∉ C)) /\ (G.ends e).1 ∈ K)
    let χ' : E -> Fin 3 := fun e => if inQ e then (if χ e = 0 then 2 else 0) else χ e
    have hχ'_e0 : χ' e₀ = 0 := by
     have hnQ : ¬ inQ e₀ := by
      rintro (h | ⟨_, hK⟩)
      . exact hgc_ne_e0 h.symm
      . exact hv0_notK hK
     simp [χ', hnQ, he0]
    have hχ'_proper : G.za χ' := by
     intro v e₁ h1 e₂ h2 hne
     by_cases hvK : v ∈ K
     ·
      have hinQ_iff : ∀ e ∈ G.q0 v, inQ e ↔ χ e = 0 \/ χ e = 2 := by
       intro e hev; constructor
       .
        rintro (rfl | ⟨h02, _⟩)
        . exact Or.inr hgc_B
        . exact h02.elim Or.inl (fun h => Or.inr h.1)
       .
        intro h02
        rcases h02 with hR | hB
        .
         right; refine ⟨Or.inl hR, ?_⟩
         rcases (q1 _ _ _).mp hev with h | h
         . exact h.symm ▸ hvK
         . exact (hK_rb_closed e (Or.inl hR)).mpr (h.symm ▸ hvK)
        .
         by_cases hvC : v ∈ C
         .
          left
          have hvw : v = w i \/ v = w j := by
           rcases hpath_inter_C i v hvK hvC with h | h
           . exact Or.inl h
           . exact Or.inr (h.trans hwj.symm)
          have hgc_inc_v : gc ∈ G.q0 v := by
           rcases hvw with rfl | rfl
           . exact hgc_sp.1
           . have := (qt hgc_sp.1).1; rw [hgc_other] at this; exact this
          exact (qa hcubic hχ hev hB).symm.trans (qa hcubic hχ hgc_inc_v hgc_B)
         .
          right
          have h1nC : (G.ends e).1 ∉ C := by
           rcases (q1 _ _ _).mp hev with h | h
           . exact h.symm ▸ hvC
           .
            intro h1C; apply hvC
            have he1 := qa hcubic hχ ((q1 _ _ _).mpr (Or.inl rfl)) hB
            have hs1 : fB (G.ends e).1 = v := by unfold fB qh; rw [he1]; simp [qs, h]
            rw [<- hs1]; exact (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp h1C)).2)
          refine ⟨Or.inr ⟨hB, h1nC⟩, ?_⟩; rcases (q1 _ _ _).mp hev with h | h
          . exact h.symm ▸ hvK
          . exact (hK_rb_closed e (Or.inr ⟨hB, h1nC⟩)).mpr (h.symm ▸ hvK)
      have hcne := hχ v e₁ h1 e₂ h2 hne
      dsimp only [χ']; rw [if_congr (hinQ_iff e₁ h1) rfl rfl, if_congr (hinQ_iff e₂ h2) rfl rfl]
      revert hcne; generalize χ e₁ = a; generalize χ e₂ = b; fin_cases a <;> fin_cases b <;> decide
     ·
      have hnotQ : ∀ e ∈ G.q0 v, ¬ inQ e := by
       intro e hev hq; rcases hq with rfl | ⟨hc, h1K⟩
       .
        have h12 := Sym2.eq_iff.mp hgc_ends
        have hvw : v = w i \/ v = w j := by
         rcases (q1 _ _ _).mp hev with h | h <;> rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          [exact Or.inl (h.symm.trans ha); exact Or.inr (h.symm.trans ha);
           exact Or.inr (h.symm.trans hb); exact Or.inl (h.symm.trans hb)]
        rcases hvw with rfl | rfl
        . exact hvK (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)
        . exact hvK (by rw [hwj, hmatch_w i]; exact mem_image.mpr ⟨L i, mem_range.mpr (by omega), rfl⟩)
       .
        rcases (q1 _ _ _).mp hev with h | h
        . exact hvK (h ▸ h1K)
        . exact hvK (h ▸ (hK_rb_closed e hc).mp h1K)
      dsimp only [χ']; rw [if_neg (hnotQ e₁ h1), if_neg (hnotQ e₂ h2)]; exact hχ v e₁ h1 e₂ h2 hne
    have hkeep : ∀ k : Fin n, k ≠ i -> χ' (colorEdge hcubic hχ (w k) (if k.1 % 2 = 0 then 1 else 2)) ≠ 0 := by
     intro k hki
     set ek := colorEdge hcubic hχ (w k) (if k.1 % 2 = 0 then 1 else 2)
     have hksp := qq hcubic hχ (w k) (if k.1 % 2 = 0 then 1 else 2)
     have hnotQ : ¬ inQ ek := by
      rintro (h | ⟨hR | ⟨_, h1nC⟩, _⟩)
      .
       have hsym : s(w k, w (z1 hn0 k)) = s(w i, w j) := by
        have hk_e : s((G.ends ek).1, (G.ends ek).2) = s(w k, w (z1 hn0 k)) :=
         (qt hksp.1).2.2.2.trans (congrArg (fun x => s(w k, x)) (hw_step k))
        rw [<- hk_e, h, hgc_ends]
       rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
       . exact hki (hw_inj h1)
       .
        have hk_eq : k = j := hw_inj h1
        have hcn_eq : z1 hn0 j = i := hw_inj (hk_eq ▸ h2)
        have hv := congrArg Fin.val hcn_eq; unfold z1 at hv; simp only at hv
        split_ifs at hv hj_val <;> omega
      . rw [hR] at hksp; split_ifs at hksp <;> exact absurd hksp.2 (by decide)
      .
       apply h1nC
       have hwkC : w k ∈ C := mem_image_of_mem w (mem_univ k)
       rcases (q1 _ _ _).mp hksp.1 with h | h
       . exact h ▸ hwkC
       .
        have h1eq : (G.ends ek).1 = qh hcubic hχ (if k.1 % 2 = 0 then 1 else 2) (w k) := by
         unfold qh; rw [show colorEdge hcubic hχ (w k) _ = ek from rfl]; unfold qs; rw [if_neg (fun h' => G.loopless ek (h'.trans h.symm))]
        rw [h1eq, hw_step k]; exact mem_image_of_mem w (mem_univ _)
     dsimp only [χ']; rw [if_neg hnotQ, hksp.2]; split_ifs <;> decide
    have hr1_inQ : inQ r₁ := by
     right; refine ⟨Or.inl hr1_sp.2, ?_⟩; rcases (q1 _ _ _).mp hr1_sp.1 with h | h
     . exact h.symm ▸ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)
     . exact (hK_rb_closed r₁ (Or.inl hr1_sp.2)).mpr (h.symm ▸ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩))
    have hr1_B' : χ' r₁ = 2 := by dsimp only [χ']; rw [if_pos hr1_inQ, if_pos hr1_sp.2]
    have ha1_reach : (G.jd χ').Reachable v₀ a₁ := by
     refine (hC_path_no_gc χ' hkeep i).trans (SimpleGraph.Adj.reachable ?_)
     have hoe := qt hr1_sp.1
     exact ⟨hoe.2.1.symm, r₁, by rw [hr1_B']; decide, Sym2.eq_iff.mp hoe.2.2.2⟩
    have hle_max := hχ_max χ' hχ'_proper hχ'_e0 (insert a₁ C) (fun v hv => by
     rcases mem_insert.mp hv with rfl | hvC
     . exact ha1_reach
     . obtain ⟨k, rfl⟩ := (hC_iff v).mp hvC; exact hC_path_no_gc χ' hkeep k)
    rw [card_insert_of_notMem ha1_notC, card_image_of_injective _ hw_inj, Finset.card_fin] at hle_max; omega
   ·
    have hi_ev : i.1 % 2 = 0 := by omega
    have hgc_G : χ gc = 1 := by rw [hgc_sp.2, if_pos hi_ev]
    have hGB_closed_C : ∀ e : E, χ e ≠ 0 -> ((G.ends e).1 ∈ C ↔ (G.ends e).2 ∈ C) := by
     intro e hc
     have h12 : χ e = 1 \/ χ e = 2 := by revert hc; generalize χ e = c; fin_cases c <;> decide
     have h1inc : e ∈ G.q0 (G.ends e).1 := (q1 _ _ _).mpr (Or.inl rfl)
     have h2inc : e ∈ G.q0 (G.ends e).2 := (q1 _ _ _).mpr (Or.inr rfl)
     rcases h12 with h1 | h2
     .
      have hs1 : qh hcubic hχ 1 (G.ends e).1 = (G.ends e).2 := by
       unfold qh; rw [qa hcubic hχ h1inc h1]; simp [qs]
      have hs2 : qh hcubic hχ 1 (G.ends e).2 = (G.ends e).1 := by
       unfold qh; rw [qa hcubic hχ h2inc h1]; simp [qs, G.loopless e]
      exact ⟨fun h => hs1 ▸ (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp h)).1),
          fun h => hs2 ▸ (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp h)).1)⟩
     .
      have hs1 : qh hcubic hχ 2 (G.ends e).1 = (G.ends e).2 := by
       unfold qh; rw [qa hcubic hχ h1inc h2]; simp [qs]
      have hs2 : qh hcubic hχ 2 (G.ends e).2 = (G.ends e).1 := by
       unfold qh; rw [qa hcubic hχ h2inc h2]; simp [qs, G.loopless e]
      exact ⟨fun h => hs1 ▸ (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp h)).2),
          fun h => hs2 ▸ (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp h)).2)⟩
    let χ₁ : E -> Fin 3 := fun e =>
     if χ e ≠ 0 /\ (G.ends e).1 ∉ C then (if χ e = 1 then 2 else 1) else χ e
    have hχ₁_proper : G.za χ₁ := by
     intro v e₁ h1 e₂ h2 hne
     have hiff : ∀ e ∈ G.q0 v, (χ e ≠ 0 /\ (G.ends e).1 ∉ C) ↔ (χ e ≠ 0 /\ v ∉ C) := by
      intro e hev; constructor
      .
       rintro ⟨hc, h1n⟩; refine ⟨hc, ?_⟩
       rcases (q1 _ _ _).mp hev with h | h
       . exact h.symm ▸ h1n
       . exact fun hvC => h1n ((hGB_closed_C e hc).mpr (h.symm ▸ hvC))
      .
       rintro ⟨hc, hvn⟩; refine ⟨hc, ?_⟩
       rcases (q1 _ _ _).mp hev with h | h
       . exact h.symm ▸ hvn
       . exact fun h1C => hvn (h ▸ (hGB_closed_C e hc).mp h1C)
     have hcne := hχ v e₁ h1 e₂ h2 hne
     dsimp only [χ₁]; rw [if_congr (hiff e₁ h1) rfl rfl, if_congr (hiff e₂ h2) rfl rfl]
     by_cases hvC : v ∈ C
     . simp [hvC, hcne]
     .
      simp only [hvC, not_false_eq_true, and_true]
      revert hcne; generalize χ e₁ = a; generalize χ e₂ = b; fin_cases a <;> fin_cases b <;> decide
    have hχ₁_e0 : χ₁ e₀ = 0 := by simp [χ₁, he0]
    let inQ : E -> Prop := fun e => e = gc \/ ((χ e = 0 \/ (χ e = 2 /\ (G.ends e).1 ∉ C)) /\ (G.ends e).1 ∈ K)
    let χ₂ : E -> Fin 3 := fun e => if inQ e then (if χ₁ e = 0 then 1 else 0) else χ₁ e
    have hχ₂_e0 : χ₂ e₀ = 0 := by
     have hnQ : ¬ inQ e₀ := by
      rintro (h | ⟨_, hK⟩); exact hgc_ne_e0 h.symm; exact hv0_notK hK
     simp [χ₂, hnQ, hχ₁_e0]
    have hχ₂_proper : G.za χ₂ := by
     intro v e₁ h1 e₂ h2 hne
     by_cases hvK : v ∈ K
     .
      have hinQ_iff : ∀ e ∈ G.q0 v, inQ e ↔ χ₁ e = 0 \/ χ₁ e = 1 := by
       intro e hev; constructor
       .
        rintro (rfl | ⟨hR | ⟨hB, h1nC⟩, _⟩)
        .
         right; dsimp only [χ₁]
         have h1inC : (G.ends gc).1 ∈ C := by
          have h12 := Sym2.eq_iff.mp hgc_ends
          rcases h12 with ⟨ha, _⟩ | ⟨ha, _⟩
          . exact ha ▸ mem_image_of_mem w (mem_univ i)
          . exact ha ▸ mem_image_of_mem w (mem_univ j)
         simp [h1inC, hgc_G]
        . left; simp [χ₁, hR]
        . right; dsimp only [χ₁]; rw [if_pos ⟨by rw [hB]; decide, h1nC⟩, if_neg (by rw [hB]; decide)]
       .
        intro h01
        rcases h01 with hR1 | hG1
        .
         have hR : χ e = 0 := by
          dsimp only [χ₁] at hR1; split_ifs at hR1
          . exact absurd hR1 (by decide)
          . exact absurd hR1 (by decide)
          . exact hR1
         right; refine ⟨Or.inl hR, ?_⟩; rcases (q1 _ _ _).mp hev with h | h
         . exact h.symm ▸ hvK
         . exact (hK_rb_closed e (Or.inl hR)).mpr (h.symm ▸ hvK)
        .
         by_cases hvC : v ∈ C
         .
          have hG : χ e = 1 := by
           dsimp only [χ₁] at hG1; split_ifs at hG1 with hcond
           . exact absurd hG1 (by decide)
           .
            exfalso; exact hcond.2 (by
             rcases (q1 _ _ _).mp hev with h | h
             . exact h ▸ hvC
             . exact (hGB_closed_C e hcond.1).mpr (h ▸ hvC))
           . exact hG1
          left
          have hvw : v = w i \/ v = w j := by
           rcases hpath_inter_C i v hvK hvC with h | h
           . exact Or.inl h
           . exact Or.inr (h.trans hwj.symm)
          have hgc_inc_v : gc ∈ G.q0 v := by
           rcases hvw with rfl | rfl
           . exact hgc_sp.1
           . have := (qt hgc_sp.1).1; rw [hgc_other] at this; exact this
          exact (qa hcubic hχ hev hG).symm.trans (qa hcubic hχ hgc_inc_v hgc_G)
         .
          have hB : χ e = 2 /\ (G.ends e).1 ∉ C := by
           dsimp only [χ₁] at hG1
           by_cases h0 : χ e = 0
           . rw [if_neg (by simp [h0]), h0] at hG1; exact absurd hG1 (by decide)
           .
            have h1nC : (G.ends e).1 ∉ C := by
             rcases (q1 _ _ _).mp hev with h | h
             . exact h.symm ▸ hvC
             . exact fun h1C => hvC (h ▸ (hGB_closed_C e h0).mp h1C)
            rw [if_pos ⟨h0, h1nC⟩] at hG1
            split_ifs at hG1 with h1
            . exact absurd hG1 (by decide)
            . exact ⟨by revert h0 h1; generalize χ e = c; fin_cases c <;> decide, h1nC⟩
          right; refine ⟨Or.inr hB, ?_⟩; rcases (q1 _ _ _).mp hev with h | h
          . exact h.symm ▸ hvK
          . exact (hK_rb_closed e (Or.inr hB)).mpr (h.symm ▸ hvK)
      have hcne := hχ₁_proper v e₁ h1 e₂ h2 hne
      dsimp only [χ₂]; rw [if_congr (hinQ_iff e₁ h1) rfl rfl, if_congr (hinQ_iff e₂ h2) rfl rfl]
      revert hcne; generalize χ₁ e₁ = a; generalize χ₁ e₂ = b; fin_cases a <;> fin_cases b <;> decide
     .
      have hnotQ : ∀ e ∈ G.q0 v, ¬ inQ e := by
       intro e hev hq; rcases hq with rfl | ⟨hc, h1K⟩
       .
        have h12 := Sym2.eq_iff.mp hgc_ends
        have hvw : v = w i \/ v = w j := by
         rcases (q1 _ _ _).mp hev with h | h <;> rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          [exact Or.inl (h.symm.trans ha); exact Or.inr (h.symm.trans ha);
           exact Or.inr (h.symm.trans hb); exact Or.inl (h.symm.trans hb)]
        rcases hvw with rfl | rfl
        . exact hvK (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)
        . exact hvK (by rw [hwj, hmatch_w i]; exact mem_image.mpr ⟨L i, mem_range.mpr (by omega), rfl⟩)
       .
        rcases (q1 _ _ _).mp hev with h | h
        . exact hvK (h ▸ h1K)
        . exact hvK (h ▸ (hK_rb_closed e hc).mp h1K)
      dsimp only [χ₂]; rw [if_neg (hnotQ e₁ h1), if_neg (hnotQ e₂ h2)]; exact hχ₁_proper v e₁ h1 e₂ h2 hne
    have hkeep : ∀ k : Fin n, k ≠ i -> χ₂ (colorEdge hcubic hχ (w k) (if k.1 % 2 = 0 then 1 else 2)) ≠ 0 := by
     intro k hki
     set ek := colorEdge hcubic hχ (w k) (if k.1 % 2 = 0 then 1 else 2)
     have hksp := qq hcubic hχ (w k) (if k.1 % 2 = 0 then 1 else 2)
     have h1inC : (G.ends ek).1 ∈ C := by
      have hwkC : w k ∈ C := mem_image_of_mem w (mem_univ k)
      rcases (q1 _ _ _).mp hksp.1 with h | h
      . exact h ▸ hwkC
      . exact (hGB_closed_C ek (by rw [hksp.2]; split_ifs <;> decide)).mpr (h ▸ hwkC)
     have hnotQ : ¬ inQ ek := by
      rintro (h | ⟨hR | ⟨_, h1nC⟩, _⟩)
      .
       have hsym : s(w k, w (z1 hn0 k)) = s(w i, w j) := by
        have hk_e : s((G.ends ek).1, (G.ends ek).2) = s(w k, w (z1 hn0 k)) :=
         (qt hksp.1).2.2.2.trans (congrArg (fun x => s(w k, x)) (hw_step k))
        rw [<- hk_e, h, hgc_ends]
       rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
       . exact hki (hw_inj h1)
       .
        have hk_eq : k = j := hw_inj h1
        have hcn_eq : z1 hn0 j = i := hw_inj (hk_eq ▸ h2)
        have hv := congrArg Fin.val hcn_eq; unfold z1 at hv; simp only at hv
        split_ifs at hv hj_val <;> omega
      . rw [hR] at hksp; split_ifs at hksp <;> exact absurd hksp.2 (by decide)
      . exact h1nC h1inC
     have hχ1_ek : χ₁ ek = χ ek := by dsimp only [χ₁]; rw [if_neg (by simp [h1inC])]
     dsimp only [χ₂]; rw [if_neg hnotQ, hχ1_ek, hksp.2]; split_ifs <;> decide
    have hr1_inQ : inQ r₁ := by
     right; refine ⟨Or.inl hr1_sp.2, ?_⟩; rcases (q1 _ _ _).mp hr1_sp.1 with h | h
     . exact h.symm ▸ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)
     . exact (hK_rb_closed r₁ (Or.inl hr1_sp.2)).mpr (h.symm ▸ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩))
    have hr1_G2 : χ₂ r₁ = 1 := by
     have hr1_1 : χ₁ r₁ = 0 := by dsimp only [χ₁]; rw [if_neg (fun h => h.1 hr1_sp.2), hr1_sp.2]
     dsimp only [χ₂]; rw [if_pos hr1_inQ, if_pos hr1_1]
    have ha1_reach : (G.jd χ₂).Reachable v₀ a₁ := by
     refine (hC_path_no_gc χ₂ hkeep i).trans (SimpleGraph.Adj.reachable ?_)
     have hoe := qt hr1_sp.1
     exact ⟨hoe.2.1.symm, r₁, by rw [hr1_G2]; decide, Sym2.eq_iff.mp hoe.2.2.2⟩
    have hle_max := hχ_max χ₂ hχ₂_proper hχ₂_e0 (insert a₁ C) (fun v hv => by
     rcases mem_insert.mp hv with rfl | hvC
     . exact ha1_reach
     . obtain ⟨k, rfl⟩ := (hC_iff v).mp hvC; exact hC_path_no_gc χ₂ hkeep k)
    rw [card_insert_of_notMem ha1_notC, card_image_of_injective _ hw_inj, Finset.card_fin] at hle_max; omega
  intro i hi0 hij0; refine ⟨fun h => haux i hi0 hij0 (Fin.ext h), fun h => ?_⟩
  have hm_ne0 : (matchF i).1 ≠ 0 := fun h0 => hij0 (by
   have h1 : matchF i = ⟨0, hn0⟩ := Fin.ext h0
   have h2 := congrArg matchF h1; rw [hinv i] at h2; exact h2)
  have hm_nej0 : matchF i ≠ matchF ⟨0, hn0⟩ := fun h0 => by
   have h2 : i = ⟨0, hn0⟩ := by
    have h3 := congrArg matchF h0; rw [hinv i, hinv ⟨0, hn0⟩] at h3; exact h3
   exact hi0 (congrArg Fin.val h2)
  exact haux (matchF i) hm_ne0 hm_nej0 (by rw [hinv i]; exact Fin.ext h)
 exact hno_par
theorem jj {G : MG V E}
  (hcubic : G.qv) (h3ec : G.j2)
  (e₀ : E) (hSimple : G.kl e₀) (c_target : Fin 13) :
  ∃ (color : E -> Fin 13) (c₁ c₂ : Fin 13), G.qm e₀ c_target color c₁ c₂ := by
 classical
 let v₀ := (G.ends e₀).1
 let v₁ := (G.ends e₀).2
 let Good : Finset (E -> Fin 3) := Finset.univ.filter fun χ => G.za χ /\ χ e₀ = 0
 have hGood_ne : Good.Nonempty := by
  obtain ⟨col, hcol⟩ := h3ec
  let swap0 : Fin 3 -> Fin 3 := fun c => if c = col e₀ then 0 else if c = 0 then col e₀ else c
  have hsw_inj : Function.Injective swap0 := fun a b hab => by
   dsimp only [swap0] at hab
   revert hab; generalize col e₀ = c0
   fin_cases a <;> fin_cases b <;> fin_cases c0 <;> decide
  refine ⟨fun e => swap0 (col e), mem_filter.mpr ⟨mem_univ _, ?_, by simp [swap0]⟩⟩; intro v e₁ h1 e₂ h2 hne heq; exact hcol v e₁ h1 e₂ h2 hne (hsw_inj heq)
 let gbCard : (E -> Fin 3) -> ℕ := fun χ => (Finset.univ.filter fun v : V => (G.jd χ).Reachable v₀ v).card
 obtain ⟨χ, hχ_mem, hχ_max⟩ := Finset.exists_max_image Good gbCard hGood_ne; obtain ⟨hχ, he0⟩ := (mem_filter.mp hχ_mem).2; obtain ⟨n, hn4, heven, w, hw_inj, hw0, hw_step, hw_closed⟩ := q1h hcubic hSimple hχ he0
 have hn0 : 0 < n := by omega
 let C : Finset V := Finset.univ.image w
 have hC_iff : ∀ v : V, v ∈ C ↔ ∃ i : Fin n, w i = v := fun v => by simp [C]
 have hgb_eq : ∀ v : V, (G.jd χ).Reachable v₀ v ↔ v ∈ C := fun v =>
  (q16 hcubic hχ hn0 w hw0 hw_step hw_closed v).trans (hC_iff v).symm
 have hgbCard_eq : gbCard χ = n := by
  have heq : (Finset.univ.filter fun v : V => (G.jd χ).Reachable v₀ v) = C := by
   ext v; simp [hgb_eq]
  dsimp only [gbCard]; rw [heq, card_image_of_injective _ hw_inj, Finset.card_fin]
 let fR := qh hcubic hχ 0
 let fB := qh hcubic hχ 2
 have hfR : ∀ v, fR (fR v) = v := fun v => (km hcubic hχ 0 v).2.2
 have hfB : ∀ v, fB (fB v) = v := fun v => (km hcubic hχ 2 v).2.2
 have hnR : ∀ v, fR v ≠ v := fun v => (km hcubic hχ 0 v).1
 have hnB : ∀ v, fB v ≠ v := fun v => (km hcubic hχ 2 v).1
 have hex_hit : ∀ i : Fin n, ∃ k : ℕ, 0 < k /\ k2 fR fB (w i) k ∈ C := fun i => by
  obtain ⟨m, hm_pos, hm_per⟩ := j5 hfR hfB (w i); exact ⟨2 * m, by omega, by rw [hm_per]; exact mem_image_of_mem w (mem_univ i)⟩
 let L : Fin n -> ℕ := fun i => Nat.find (hex_hit i)
 have hL_pos : ∀ i, 0 < L i := fun i => (Nat.find_spec (hex_hit i)).1
 have hL_inC : ∀ i, k2 fR fB (w i) (L i) ∈ C := fun i => (Nat.find_spec (hex_hit i)).2
 have hL_min : ∀ i k, 0 < k -> k < L i -> k2 fR fB (w i) k ∉ C :=
  fun i k hpos hlt hmem => Nat.find_min (hex_hit i) hlt ⟨hpos, hmem⟩
 have hL_odd : ∀ i, L i % 2 = 1 := by
  intro i; by_contra hno
  have hge2 : 2 ≤ L i := by have := hL_pos i; omega
  have hprev_in : k2 fR fB (w i) (L i - 1) ∈ C := by
   have hback := ki hfR hfB (w i) (L i - 1)
   have hadd : L i - 1 + 1 = L i := by omega
   rw [hadd, if_neg (by omega)] at hback; rw [<- hback]; exact (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp (hL_inC i))).2)
  exact hL_min i (L i - 1) (by omega) (by omega) hprev_in
 let matchF : Fin n -> Fin n := fun i => ((hC_iff _).mp (hL_inC i)).choose
 have hmatch_w : ∀ i, w (matchF i) = k2 fR fB (w i) (L i) :=
  fun i => ((hC_iff _).mp (hL_inC i)).choose_spec
 have hfix : ∀ i, matchF i ≠ i := fun i h => by
  have hw_eq : k2 fR fB (w i) 0 = k2 fR fB (w i) (L i) := by
   rw [<- hmatch_w i, h]; rfl
  exact jb hfR hfB hnR hnB (w i) (hL_pos i) (by rw [hL_odd i]; omega) hw_eq
 have hrev_path : ∀ i, L (matchF i) = L i /\ matchF (matchF i) = i := by
  intro i
  have hrev := jp hfR hfB (w i) (hL_odd i)
  have hle : L (matchF i) ≤ L i := by
   apply Nat.find_min' (hex_hit (matchF i))
   refine ⟨hL_pos i, ?_⟩; rw [hmatch_w i, hrev (L i) le_rfl, Nat.sub_self]; exact mem_image_of_mem w (mem_univ i)
  have hge : L i ≤ L (matchF i) := by
   by_contra hlt; push Not at hlt
   have hsub_pos : 0 < L i - L (matchF i) := by omega
   have hsub_lt : L i - L (matchF i) < L i := by have := hL_pos (matchF i); omega
   have hm := hL_inC (matchF i)
   rw [hmatch_w i, hrev (L (matchF i)) (le_of_lt hlt)] at hm; exact hL_min i (L i - L (matchF i)) hsub_pos hsub_lt hm
  have hLeq : L (matchF i) = L i := le_antisymm hle hge
  refine ⟨hLeq, hw_inj ?_⟩; rw [hmatch_w (matchF i), hLeq, hmatch_w i, hrev (L i) le_rfl, Nat.sub_self]; rfl
 have hinv : ∀ i, matchF (matchF i) = i := fun i => (hrev_path i).2
 let pathVerts : Fin n -> Finset V := fun i =>
  (Finset.range (L i + 1)).image (k2 fR fB (w i))
 have hpath_sym : ∀ i, pathVerts (matchF i) = pathVerts i := by
  intro i; ext x; simp only [pathVerts, mem_image, mem_range]; constructor
  .
   rintro ⟨k, hk, rfl⟩
   rw [(hrev_path i).1] at hk; refine ⟨L i - k, by omega, ?_⟩; rw [hmatch_w i, jp hfR hfB (w i) (hL_odd i) k (by omega)]
  .
   rintro ⟨k, hk, rfl⟩
   refine ⟨L i - k, by rw [(hrev_path i).1]; omega, ?_⟩; rw [hmatch_w i, jp hfR hfB (w i) (hL_odd i) (L i - k) (by omega),
     Nat.sub_sub_self (by omega)]
 have hpath_inter_C : ∀ i v, v ∈ pathVerts i -> v ∈ C -> v = w i \/ v = w (matchF i) := by
  intro i v hv hvC; obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; rw [mem_range] at hk
  by_cases hk0 : k = 0
  . left; subst hk0; rfl
  .
   by_cases hkL : k = L i
   . right; subst hkL; exact (hmatch_w i).symm
   . exact False.elim (hL_min i k (by omega) (by omega) hvC)
 have hpath_closed_R : ∀ i v, v ∈ pathVerts i -> fR v ∈ pathVerts i := by
  intro i v hv; obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; rw [mem_range] at hk
  by_cases hke : k % 2 = 0
  .
   have hklt : k < L i := by have := hL_odd i; omega
   have hstep : fR (k2 fR fB (w i) k) = k2 fR fB (w i) (k + 1) := by
    dsimp only [k2]; rw [if_pos hke]
   rw [hstep]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
  .
   have hkpos : 0 < k := by omega
   have hback := ki hfR hfB (w i) (k - 1)
   rw [show k - 1 + 1 = k by omega, if_pos (by omega)] at hback; rw [hback]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
 have hpath_closed_B_ext : ∀ i v, v ∈ pathVerts i -> v ∉ C -> fB v ∈ pathVerts i := by
  intro i v hv hvC; obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; rw [mem_range] at hk
  have hk0 : k ≠ 0 := fun h => hvC (by subst h; exact mem_image_of_mem w (mem_univ i))
  have hkL : k ≠ L i := fun h => hvC (by subst h; exact hL_inC i)
  by_cases hke : k % 2 = 1
  .
   have hstep : fB (k2 fR fB (w i) k) = k2 fR fB (w i) (k + 1) := by
    dsimp only [k2]; rw [if_neg (by omega)]
   rw [hstep]; exact mem_image.mpr ⟨k + 1, mem_range.mpr (by omega), rfl⟩
  .
   have hback := ki hfR hfB (w i) (k - 1)
   rw [show k - 1 + 1 = k by omega, if_neg (by omega)] at hback; rw [hback]; exact mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩
 have hpath_eq_or_disj : ∀ i j : Fin n, ∀ v, v ∈ pathVerts i -> v ∈ pathVerts j -> j = i \/ j = matchF i := by
  intro i j v hvi hvj; obtain ⟨k, hk, rfl⟩ := mem_image.mp hvi; rw [mem_range] at hk
  have hreach0 : ∀ t : ℕ, t ≤ L i -> k2 fR fB (w i) t ∈ pathVerts j -> w i ∈ pathVerts j := by
   intro t
   induction t with
   | zero => intro _ h; exact h
   | succ t ih =>
    intro ht hmem
    apply ih (by omega)
    have hback := ki hfR hfB (w i) t
    rw [<- hback]
    split_ifs with hte
    . exact hpath_closed_R j _ hmem
    .
     have hnotC : k2 fR fB (w i) (t + 1) ∉ C :=
      hL_min i (t + 1) (by omega) (by have := hL_odd i; omega)
     exact hpath_closed_B_ext j _ hmem hnotC
  have hwi_in : w i ∈ pathVerts j := hreach0 k (by omega) hvj
  rcases hpath_inter_C j (w i) hwi_in (mem_image_of_mem w (mem_univ i)) with h | h
  . left; exact (hw_inj h).symm
  . right; exact (hinv j).symm.trans (congrArg matchF (hw_inj h)).symm
 have hno_par : ∀ i : Fin n, i.1 ≠ 0 -> i ≠ matchF ⟨0, hn0⟩ ->
   (matchF i).1 ≠ (z1 hn0 i).1 /\ i.1 ≠ (z1 hn0 (matchF i)).1 :=
  q0b hcubic hSimple hχ he0 hn4
   (fun χ' h1 h2 s hs => by
    have hsub : s ⊆ Finset.univ.filter fun v : V => (G.jd χ').Reachable v₀ v :=
     fun v hv => mem_filter.mpr ⟨mem_univ _, hs v hv⟩
    exact (card_le_card hsub).trans
     (hgbCard_eq ▸ hχ_max χ' (mem_filter.mpr ⟨mem_univ _, h1, h2⟩)))
   w hw_inj hw0 hw_step hw_closed L matchF hinv hmatch_w
   hpath_inter_C hpath_closed_R hpath_closed_B_ext
 obtain ⟨cycCol, chordCol, c₁, c₂, c_h₀, used, hused_le5, hchord_sym, hvstar, hc1_u, hc2_u,
  h0_blk, hj0_blk, hoth_blk⟩ := jz hn4 heven matchF hinv hfix hno_par
 have hξ_ex : (Finset.univ \ used).Nonempty := by
  rw [<- Finset.card_pos, card_sdiff_of_subset (subset_univ used), Finset.card_fin]; omega
 obtain ⟨ξ₀, hξ_mem⟩ := hξ_ex
 have hξ_not_u : ξ₀ ∉ used := (mem_sdiff.mp hξ_mem).2
 let α₀ : Fin 13 := ξ₀ + 1
 have hα_ne_ξ : α₀ ≠ ξ₀ := by
  intro h; simp [α₀] at h
 let redColAt : V -> Fin 13 := fun v =>
  if v ∈ pathVerts ⟨0, hn0⟩ then c₂
  else if h : ∃ i : Fin n, v ∈ pathVerts i then chordCol h.choose
  else α₀
 have hredCol_ne_ξ : ∀ v : V, redColAt v ≠ ξ₀ := by
  intro v; dsimp only [redColAt]
  split_ifs with h0 h1
  . exact fun h => hξ_not_u (h ▸ hc2_u)
  .
   let hi := h1.choose
   have hspec : v ∈ pathVerts hi := h1.choose_spec
   have hi0 : hi.1 ≠ 0 := fun h => h0 (by rwa [show hi = ⟨0, hn0⟩ from Fin.ext h] at hspec)
   have hij0 : hi ≠ matchF ⟨0, hn0⟩ := fun h => h0 (by rw [h, hpath_sym] at hspec; exact hspec)
   exact fun h => hξ_not_u (h ▸ (hoth_blk hi hi0 hij0).1)
  . exact hα_ne_ξ
 have hredCol_eq_of_path : ∀ i : Fin n, ∀ v ∈ pathVerts i,
   redColAt v = if i = ⟨0, hn0⟩ \/ i = matchF ⟨0, hn0⟩ then c₂ else chordCol i := by
  intro i v hv; dsimp only [redColAt]
  by_cases hi0 : i = ⟨0, hn0⟩ \/ i = matchF ⟨0, hn0⟩
  .
   have hv0 : v ∈ pathVerts ⟨0, hn0⟩ := by
    rcases hi0 with rfl | rfl
    . exact hv
    . rwa [hpath_sym] at hv
   rw [if_pos hv0, if_pos hi0]
  .
   have hnv0 : v ∉ pathVerts ⟨0, hn0⟩ := fun h => by
    rcases hpath_eq_or_disj ⟨0, hn0⟩ i v h hv with rfl | rfl <;> exact hi0 (by tauto)
   rw [if_neg hnv0, if_neg hi0, dif_pos ⟨i, hv⟩]
   have hch := (⟨i, hv⟩ : ∃ j : Fin n, v ∈ pathVerts j).choose_spec
   rcases hpath_eq_or_disj i _ v hv hch with h | h
   . rw [h]
   . rw [h, hchord_sym]
 have hredCol_R_inv : ∀ v : V, redColAt (fR v) = redColAt v := by
  intro v
  by_cases hex : ∃ i : Fin n, v ∈ pathVerts i
  .
   obtain ⟨i, hvi⟩ := hex
   rw [hredCol_eq_of_path i (fR v) (hpath_closed_R i v hvi), hredCol_eq_of_path i v hvi]
  .
   have hex' : ¬ ∃ i : Fin n, fR v ∈ pathVerts i := fun ⟨i, h⟩ =>
    hex ⟨i, hfR v ▸ hpath_closed_R i (fR v) h⟩
   have hn0v : v ∉ pathVerts ⟨0, hn0⟩ := fun h => hex ⟨⟨0, hn0⟩, h⟩
   have hn0f : fR v ∉ pathVerts ⟨0, hn0⟩ := fun h => hex' ⟨⟨0, hn0⟩, h⟩
   simp [redColAt, hn0v, hn0f, hex, hex']
 have hredCol_B_inv : ∀ v : V, v ∉ C -> redColAt (fB v) = redColAt v := by
  intro v hvC
  have hfvC : fB v ∉ C := fun h => hvC (by rw [<- hfB v]; exact (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp h)).2))
  by_cases hex : ∃ i : Fin n, v ∈ pathVerts i
  .
   obtain ⟨i, hvi⟩ := hex
   rw [hredCol_eq_of_path i (fB v) (hpath_closed_B_ext i v hvi hvC), hredCol_eq_of_path i v hvi]
  .
   have hex' : ¬ ∃ i : Fin n, fB v ∈ pathVerts i := fun ⟨i, h⟩ =>
    hex ⟨i, hfB v ▸ hpath_closed_B_ext i (fB v) h hfvC⟩
   have hn0v : v ∉ pathVerts ⟨0, hn0⟩ := fun h => hex ⟨⟨0, hn0⟩, h⟩
   have hn0f : fB v ∉ pathVerts ⟨0, hn0⟩ := fun h => hex' ⟨⟨0, hn0⟩, h⟩
   simp [redColAt, hn0v, hn0f, hex, hex']
 let cycEdge : Fin n -> E := fun i => colorEdge hcubic hχ (w i) (if i.1 % 2 = 0 then 1 else 2)
 have hcyc_ends : ∀ i : Fin n, s((G.ends (cycEdge i)).1, (G.ends (cycEdge i)).2) = s(w i, w (z1 hn0 i)) := fun i => by
  have hisp := qq hcubic hχ (w i) (if i.1 % 2 = 0 then 1 else 2)
  have hoe := qt hisp.1
  exact hoe.2.2.2.trans (congrArg (fun x => s(w i, x)) (hw_step i))
 have hcycEdge_inj : Function.Injective cycEdge := by
  intro i j hij
  have hisp := qq hcubic hχ (w i) (if i.1 % 2 = 0 then 1 else 2)
  have hjsp := qq hcubic hχ (w j) (if j.1 % 2 = 0 then 1 else 2)
  have hpar : i.1 % 2 = j.1 % 2 := by
   have hce : χ (cycEdge i) = χ (cycEdge j) := congrArg χ hij
   rw [hisp.2, hjsp.2] at hce; split_ifs at hce <;> omega
  have hsym : s(w i, w (z1 hn0 i)) = s(w j, w (z1 hn0 j)) := by
   rw [<- hcyc_ends i, hij, hcyc_ends j]
  rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
  . exact hw_inj h1
  .
   exfalso; have h2 := congrArg Fin.val (hw_inj h1)
   unfold z1 at h2; simp only at h2; split_ifs at h2 <;> omega
 have hcycEdge_inc : ∀ i : Fin n,
   cycEdge i ∈ G.q0 (w i) /\ cycEdge (qu hn0 i) ∈ G.q0 (w i) /\
   cycEdge i ≠ cycEdge (qu hn0 i) := by
  intro i
  have h1 := (qq hcubic hχ (w i) (if i.1 % 2 = 0 then 1 else 2)).1
  have hp_sp := qq hcubic hχ (w (qu hn0 i)) (if (qu hn0 i).1 % 2 = 0 then 1 else 2)
  have h2 := (qt hp_sp.1).1
  have hcn : z1 hn0 (qu hn0 i) = i := by apply Fin.ext; unfold z1 qu; simp only; split_ifs <;> omega
  have hstep_p : G.qs (cycEdge (qu hn0 i)) (w (qu hn0 i)) = w i :=
   (hw_step (qu hn0 i)).trans (congrArg w hcn)
  rw [hstep_p] at h2
  have hne : cycEdge i ≠ cycEdge (qu hn0 i) := fun h => by
   have := congrArg Fin.val (hcycEdge_inj h); unfold qu at this; simp only at this; split_ifs at this <;> omega
  exact ⟨h1, h2, hne⟩
 have hcycEdge_ne_red : ∀ i : Fin n, χ (cycEdge i) ≠ 0 := fun i => by
  rw [(qq hcubic hχ (w i) _).2]; split_ifs <;> decide
 let color : E -> Fin 13 := fun e =>
  if h : ∃ i : Fin n, cycEdge i = e then cycCol h.choose
  else if χ e = 0 then redColAt (G.ends e).1
  else if χ e = 1 then ξ₀
  else kk (redColAt (G.ends e).1) ξ₀
 have hcol_cyc : ∀ i : Fin n, color (cycEdge i) = cycCol i := fun i => by
  dsimp only [color]; rw [dif_pos ⟨i, rfl⟩, hcycEdge_inj (⟨i, rfl⟩ : ∃ j, cycEdge j = cycEdge i).choose_spec]
 have hcol_red : ∀ v : V, color (colorEdge hcubic hχ v 0) = redColAt v := fun v => by
  set e := colorEdge hcubic hχ v 0
  have hsp := qq hcubic hχ v 0
  have hnc : ¬ ∃ i : Fin n, cycEdge i = e := fun ⟨i, h⟩ => hcycEdge_ne_red i (h.symm ▸ hsp.2)
  dsimp only [color]; rw [dif_neg hnc, if_pos hsp.2]; rcases (q1 _ _ _).mp hsp.1 with h | h
  . rw [h]
  .
   have hs1 : fR (G.ends e).1 = v := by
    unfold fR qh; rw [qa hcubic hχ ((q1 _ _ _).mpr (Or.inl rfl)) hsp.2]; unfold qs; rw [if_pos rfl, h]
   rw [<- hredCol_R_inv (G.ends e).1, hs1]
 have hcol_ext_green : ∀ v : V, v ∉ C -> color (colorEdge hcubic hχ v 1) = ξ₀ := fun v hvC => by
  set e := colorEdge hcubic hχ v 1
  have hsp := qq hcubic hχ v 1
  have hnc : ¬ ∃ i : Fin n, cycEdge i = e := fun ⟨i, h⟩ => by
   have h12 := Sym2.eq_iff.mp (h ▸ hcyc_ends i)
   have hvw : v = w i \/ v = w (z1 hn0 i) := by
    rcases (q1 _ _ _).mp hsp.1 with h' | h' <;> rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
     [exact Or.inl (h'.symm.trans ha); exact Or.inr (h'.symm.trans ha);
      exact Or.inr (h'.symm.trans hb); exact Or.inl (h'.symm.trans hb)]
   rcases hvw with rfl | rfl <;> exact hvC (mem_image_of_mem w (mem_univ _))
  dsimp only [color]; rw [dif_neg hnc, if_neg (by rw [hsp.2]; decide), if_pos hsp.2]
 have hcol_ext_blue : ∀ v : V, v ∉ C -> color (colorEdge hcubic hχ v 2) = kk (redColAt v) ξ₀ := fun v hvC => by
  set e := colorEdge hcubic hχ v 2
  have hsp := qq hcubic hχ v 2
  have hnc : ¬ ∃ i : Fin n, cycEdge i = e := fun ⟨i, h⟩ => by
   have h12 := Sym2.eq_iff.mp (h ▸ hcyc_ends i)
   have hvw : v = w i \/ v = w (z1 hn0 i) := by
    rcases (q1 _ _ _).mp hsp.1 with h' | h' <;> rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
     [exact Or.inl (h'.symm.trans ha); exact Or.inr (h'.symm.trans ha);
      exact Or.inr (h'.symm.trans hb); exact Or.inl (h'.symm.trans hb)]
   rcases hvw with rfl | rfl <;> exact hvC (mem_image_of_mem w (mem_univ _))
  dsimp only [color]; rw [dif_neg hnc, if_neg (by rw [hsp.2]; decide), if_neg (by rw [hsp.2]; decide)]; rcases (q1 _ _ _).mp hsp.1 with h | h
  . rw [h]
  .
   have hs1 : fB (G.ends e).1 = v := by
    unfold fB qh; rw [qa hcubic hχ ((q1 _ _ _).mpr (Or.inl rfl)) hsp.2]; unfold qs; rw [if_pos rfl, h]
   have h1nC : (G.ends e).1 ∉ C := fun h1C => hvC (by
    rw [<- hs1]; exact (hC_iff _).mpr ((hw_closed _ ((hC_iff _).mp h1C)).2))
   rw [<- hredCol_B_inv (G.ends e).1 h1nC, hs1]
 have hinc_3 : ∀ v : V, G.q0 v =
   {colorEdge hcubic hχ v 0, colorEdge hcubic hχ v 1, colorEdge hcubic hχ v 2} := by
  intro v; ext e; simp only [mem_insert, mem_singleton]; constructor
  .
   intro hev
   have h012 : χ e = 0 \/ χ e = 1 \/ χ e = 2 := by generalize χ e = c; fin_cases c <;> decide
   rcases h012 with h | h | h
   . exact Or.inl (qa hcubic hχ hev h).symm
   . exact Or.inr (Or.inl (qa hcubic hχ hev h).symm)
   . exact Or.inr (Or.inr (qa hcubic hχ hev h).symm)
  . rintro (rfl | rfl | rfl) <;> exact (qq hcubic hχ v _).1
 have hinc_C : ∀ i : Fin n, G.q0 (w i) =
   {cycEdge (qu hn0 i), cycEdge i, colorEdge hcubic hχ (w i) 0} := by
  intro i
  have hci := hcycEdge_inc i
  have hspR := qq hcubic hχ (w i) 0
  have hne1 : cycEdge (qu hn0 i) ≠ colorEdge hcubic hχ (w i) 0 := fun h => hcycEdge_ne_red _ (h ▸ hspR.2)
  have hne2 : cycEdge i ≠ colorEdge hcubic hχ (w i) 0 := fun h => hcycEdge_ne_red _ (h ▸ hspR.2)
  have hsub : ({cycEdge (qu hn0 i), cycEdge i, colorEdge hcubic hχ (w i) 0} : Finset E) ⊆ G.q0 (w i) := by
   intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl | rfl; exact hci.2.1; exact hci.1; exact hspR.1
  have hcard : ({cycEdge (qu hn0 i), cycEdge i, colorEdge hcubic hχ (w i) 0} : Finset E).card = 3 := by
   rw [card_insert_of_notMem (by simp [hci.2.2.symm, hne1]),
     card_insert_of_notMem (by simp [hne2]), card_singleton]
  exact (eq_of_subset_of_card_le hsub (by rw [hcubic (w i), hcard])).symm
 have hsubdiv : G.qm e₀ c_h₀ color c₁ c₂ := by
  refine ⟨?_, ?_, ?_, hvstar⟩
  ·
   intro v hv0 hv1
   by_cases hvC : v ∈ C
   .
    obtain ⟨i, rfl⟩ := (hC_iff v).mp hvC
    have hi0 : i.1 ≠ 0 := fun h => hv0 (by rw [show i = ⟨0, hn0⟩ from Fin.ext h, hw0])
    rw [hinc_C i, image_insert, image_insert, image_singleton,
      hcol_cyc, hcol_cyc, hcol_red,
      hredCol_eq_of_path i (w i) (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)]
    by_cases hij0 : i = matchF ⟨0, hn0⟩
    . subst hij0; rw [if_pos (Or.inr rfl)]; exact hj0_blk
    .
     rw [if_neg (by rintro (h | h); exact hi0 (congrArg Fin.val h); exact hij0 h)]
     exact (hoth_blk i hi0 hij0).2
   .
    rw [hinc_3 v, image_insert, image_insert, image_singleton,
      hcol_red v, hcol_ext_green v hvC, hcol_ext_blue v hvC]
    exact q0y (redColAt v) ξ₀ (hredCol_ne_ξ v)
  ·
   have he0_red : colorEdge hcubic hχ v₀ 0 = e₀ :=
    qa hcubic hχ ((q1 _ _ _).mpr (Or.inl rfl)) he0
   have h0inc := hinc_C ⟨0, hn0⟩
   rw [hw0, he0_red] at h0inc
   have herase : (G.q0 v₀).erase e₀ = {cycEdge (qu hn0 ⟨0, hn0⟩), cycEdge ⟨0, hn0⟩} := by
    rw [h0inc]; ext e; simp only [mem_erase, mem_insert, mem_singleton]
    have h1 : cycEdge (qu hn0 ⟨0, hn0⟩) ≠ e₀ := fun h => hcycEdge_ne_red _ (h ▸ he0)
    have h2 : cycEdge ⟨0, hn0⟩ ≠ e₀ := fun h => hcycEdge_ne_red _ (h ▸ he0)
    constructor
    . rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hne
    . rintro (rfl | rfl); exact ⟨h1, Or.inl rfl⟩; exact ⟨h2, Or.inr (Or.inl rfl)⟩
   change insert c₁ (((G.q0 v₀).erase e₀).image color) ∈ b13; rw [herase, image_insert, image_singleton, hcol_cyc, hcol_cyc]
   have hsw : ({c₁, cycCol (qu hn0 ⟨0, hn0⟩), cycCol ⟨0, hn0⟩} : Finset (Fin 13)) =
     {cycCol (qu hn0 ⟨0, hn0⟩), cycCol ⟨0, hn0⟩, c₁} := by
    ext x; simp only [mem_insert, mem_singleton]; tauto
   rw [hsw]; exact h0_blk
  ·
   have he0_red : colorEdge hcubic hχ v₁ 0 = e₀ :=
    qa hcubic hχ ((q1 _ _ _).mpr (Or.inr rfl)) he0
   have hv1_inP0 : v₁ ∈ pathVerts ⟨0, hn0⟩ := by
    have h0in : v₀ ∈ pathVerts ⟨0, hn0⟩ := by
     dsimp only [v₀]; rw [<- hw0]; exact mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
    have hs : fR v₀ = v₁ := by
     unfold fR qh; rw [qa hcubic hχ ((q1 _ _ _).mpr (Or.inl rfl)) he0]; simp [qs, v₀, v₁]
    exact hs ▸ hpath_closed_R ⟨0, hn0⟩ v₀ h0in
   change insert c₂ (((G.q0 v₁).erase e₀).image color) ∈ b13
   by_cases hv1C : v₁ ∈ C
   .
    have hv1_eq : v₁ = w (matchF ⟨0, hn0⟩) := by
     rcases hpath_inter_C ⟨0, hn0⟩ v₁ hv1_inP0 hv1C with h | h
     . exact False.elim (G.loopless e₀ (hw0.symm.trans h.symm))
     . exact h
    have hjinc := hinc_C (matchF ⟨0, hn0⟩)
    rw [<- hv1_eq, he0_red] at hjinc
    have herase : (G.q0 v₁).erase e₀ = {cycEdge (qu hn0 (matchF ⟨0, hn0⟩)), cycEdge (matchF ⟨0, hn0⟩)} := by
     rw [hjinc]; ext e; simp only [mem_erase, mem_insert, mem_singleton]
     have h1 : cycEdge (qu hn0 (matchF ⟨0, hn0⟩)) ≠ e₀ := fun h => hcycEdge_ne_red _ (h ▸ he0)
     have h2 : cycEdge (matchF ⟨0, hn0⟩) ≠ e₀ := fun h => hcycEdge_ne_red _ (h ▸ he0)
     constructor
     . rintro ⟨hne, rfl | rfl | rfl⟩; exact Or.inl rfl; exact Or.inr rfl; exact absurd rfl hne
     . rintro (rfl | rfl); exact ⟨h1, Or.inl rfl⟩; exact ⟨h2, Or.inr (Or.inl rfl)⟩
    rw [herase, image_insert, image_singleton, hcol_cyc, hcol_cyc]
    have hsw : ({c₂, cycCol (qu hn0 (matchF ⟨0, hn0⟩)), cycCol (matchF ⟨0, hn0⟩)} : Finset (Fin 13)) =
      {cycCol (qu hn0 (matchF ⟨0, hn0⟩)), cycCol (matchF ⟨0, hn0⟩), c₂} := by
     ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [hsw]; exact hj0_blk
   .
    have h3v1 := hinc_3 v₁
    rw [he0_red] at h3v1
    have h1ne : colorEdge hcubic hχ v₁ 1 ≠ e₀ := fun h => by
     have := (qq hcubic hχ v₁ 1).2; rw [h, he0] at this; exact absurd this (by decide)
    have h2ne : colorEdge hcubic hχ v₁ 2 ≠ e₀ := fun h => by
     have := (qq hcubic hχ v₁ 2).2; rw [h, he0] at this; exact absurd this (by decide)
    have herase : (G.q0 v₁).erase e₀ = {colorEdge hcubic hχ v₁ 1, colorEdge hcubic hχ v₁ 2} := by
     rw [h3v1]; ext e; simp only [mem_erase, mem_insert, mem_singleton]; constructor
     . rintro ⟨hne, rfl | rfl | rfl⟩; exact absurd rfl hne; exact Or.inl rfl; exact Or.inr rfl
     . rintro (rfl | rfl); exact ⟨h1ne, Or.inr (Or.inl rfl)⟩; exact ⟨h2ne, Or.inr (Or.inr rfl)⟩
    have hrc_v1 : redColAt v₁ = c₂ := by
     have := hredCol_eq_of_path ⟨0, hn0⟩ v₁ hv1_inP0; simp at this; exact this
    rw [herase, image_insert, image_singleton,
      hcol_ext_green v₁ hv1C, hcol_ext_blue v₁ hv1C, hrc_v1]
    exact q0y c₂ ξ₀ (fun h => hξ_not_u (h ▸ hc2_u))
 have htr := hsubdiv.translate (c_target - c_h₀)
 rw [add_sub_cancel] at htr; exact ⟨_, _, _, htr⟩
omit [Fintype V] [DecidableEq E] in
def kd (G : MG V E) : Prop :=
 ∀ v : V, (G.q0 v).card = 2 \/ (G.q0 v).card = 3
omit [DecidableEq E] in
def qd (G : MG V E) : Finset V :=
 Finset.univ.filter fun v => (G.q0 v).card = 2
omit [Fintype V] [DecidableEq E] in
def qf (G : MG V E) (col : E -> Fin 13) (hcol : V -> Fin 13) : Prop :=
 ∀ v : V,
  ((G.q0 v).card = 3 -> (G.q0 v).image col ∈ b13) /\
  ((G.q0 v).card = 2 -> insert (hcol v) ((G.q0 v).image col) ∈ b13)
omit [Fintype V] [DecidableEq E] in
lemma qw.toHalfEdge {G : MG V E} {col : E -> Fin 13}
  (hcubic : G.qv) (h : G.qw col) :
  G.qf col (fun _ => 0) := fun v =>
 ⟨fun _ => h v, fun h2 => absurd (hcubic v) (by omega)⟩
def zo (G : MG V E) (a b : V) (hab : a ≠ b) : MG V (Option E) where
 ends e' := match e' with | none => (a, b) | some e => G.ends e
 loopless e' := by cases e' with | none => exact hab | some e => exact G.loopless e
omit [Fintype V] in
lemma ku {G : MG V E} {a b : V} (hab : a ≠ b) (v : V) :
  ((G.zo a b hab).q0 v).card =
   (G.q0 v).card + if v = a \/ v = b then 1 else 0 := by
 have heq : (G.zo a b hab).q0 v =
   (if v = a \/ v = b then {none} else ∅) ∪ (G.q0 v).image Option.some := by
  ext e'; simp only [q1, mem_union, mem_image]; rcases e' with _ | e
  .
   dsimp only [zo]; split_ifs with h
   . simp; rcases h with rfl | rfl <;> tauto
   . simp; tauto
  . dsimp only [zo]; split_ifs <;> simp
 rw [heq, card_union_of_disjoint]
 . rw [card_image_of_injective _ (Option.some_injective E)]; split_ifs <;> simp [add_comm]
 .
  rw [Finset.disjoint_left]; intro e' h1 h2
  obtain ⟨e, _, rfl⟩ := mem_image.mp h2
  split_ifs at h1 <;> simp at h1
lemma z8 {G : MG V E} (h2ec : G.q7)
  {a b : V} (hab : a ≠ b) : (G.zo a b hab).q7 := by
 intro U hU hUc
 have hsub : (G.q2 U).image Option.some ⊆ (G.zo a b hab).q2 U := by
  intro e' he'; obtain ⟨e, he, rfl⟩ := mem_image.mp he'; rw [q3] at he ⊢; exact he
 calc 2 ≤ (G.q2 U).card := h2ec U hU hUc
  _ = ((G.q2 U).image Option.some).card := (card_image_of_injective _ (Option.some_injective E)).symm
  _ ≤ ((G.zo a b hab).q2 U).card := card_le_card hsub
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma q0k {G : MG V E} (hsimp : G.IsSimple) {a b : V} (hab : a ≠ b)
  (hnonadj : ∀ e : E, s((G.ends e).1, (G.ends e).2) ≠ s(a, b)) :
  (G.zo a b hab).IsSimple := by
 intro e₁ e₂ h; rcases e₁ with _ | e₁ <;> rcases e₂ with _ | e₂
 . rfl
 . exact False.elim (hnonadj e₂ h.symm)
 . exact False.elim (hnonadj e₁ h)
 . exact congrArg some (hsimp e₁ e₂ h)
lemma z9 {G : MG V E} (hdeg : G.kd)
  {a b : V} (hab : a ≠ b) (ha : a ∈ G.qd) (hb : b ∈ G.qd) :
  (G.zo a b hab).kd /\
  ((G.zo a b hab).qd).card + 2 = (G.qd).card := by
 have ha2 : (G.q0 a).card = 2 := (mem_filter.mp ha).2
 have hb2 : (G.q0 b).card = 2 := (mem_filter.mp hb).2
 have hsub : (G.zo a b hab).kd := by
  intro v; rw [ku hab v]
  by_cases hv : v = a \/ v = b
  . rw [if_pos hv]; right; rcases hv with rfl | rfl <;> omega
  . rw [if_neg hv]; simpa using hdeg v
 have heq : (G.zo a b hab).qd = (G.qd.erase a).erase b := by
  ext v; simp only [qd, mem_filter, mem_erase, mem_univ, true_and]; rw [ku hab v]
  by_cases hva : v = a
  . subst hva; simp [ha2]
  .
   by_cases hvb : v = b
   . subst hvb; simp [hb2]
   . simp [hva, hvb]
 refine ⟨hsub, ?_⟩; rw [heq, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩),
   card_erase_of_mem ha]
 have h2 : 2 ≤ (G.qd).card := by
  have : ({a, b} : Finset V).card ≤ (G.qd).card :=
   card_le_card (by intro x hx; rcases (by simpa using hx : x = a \/ x = b) with rfl | rfl; exact ha; exact hb)
  rwa [card_pair hab] at this
 omega
omit [Fintype V] in
theorem kn {G : MG V E}
  {a b : V} (hab : a ≠ b) (ha : (G.q0 a).card = 2) (hb : (G.q0 b).card = 2)
  {col' : Option E -> Fin 13} {hcol' : V -> Fin 13}
  (hvalid : (G.zo a b hab).qf col' hcol') :
  G.qf (fun e => col' (some e))
   (fun v => if v = a \/ v = b then col' none else hcol' v) := by
 intro v
 have hinc_img_ab : ∀ w : V, w = a \/ w = b ->
   ((G.zo a b hab).q0 w).image col' =
    insert (col' none) ((G.q0 w).image (fun e => col' (some e))) := by
  intro w hw; ext z; simp only [mem_image, mem_insert, q1]; constructor
  .
   rintro ⟨e', he', rfl⟩
   rcases e' with _ | e
   . exact Or.inl rfl
   . exact Or.inr ⟨e, he', rfl⟩
  .
   rintro (rfl | ⟨e, he, rfl⟩)
   . exact ⟨none, by dsimp only [zo]; rcases hw with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl, rfl⟩
   . exact ⟨some e, he, rfl⟩
 have hinc_img_other : ∀ w : V, w ≠ a -> w ≠ b ->
   ((G.zo a b hab).q0 w).image col' = (G.q0 w).image (fun e => col' (some e)) := by
  intro w hwa hwb; ext z; simp only [mem_image, q1]; constructor
  .
   rintro ⟨e', he', rfl⟩
   rcases e' with _ | e
   . dsimp only [zo] at he'; rcases he' with h | h; exact False.elim (hwa h.symm); exact False.elim (hwb h.symm)
   . exact ⟨e, he', rfl⟩
  . rintro ⟨e, he, rfl⟩; exact ⟨some e, he, rfl⟩
 constructor
 .
  intro hv3
  have hva : v ≠ a := fun h => by rw [h] at hv3; omega
  have hvb : v ≠ b := fun h => by rw [h] at hv3; omega
  rw [<- hinc_img_other v hva hvb]; refine (hvalid v).1 ?_; rw [ku hab v, if_neg (by tauto), hv3]
 .
  intro hv2
  dsimp only
  by_cases hvab : v = a \/ v = b
  .
   rw [if_pos hvab, <- hinc_img_ab v hvab]
   refine (hvalid v).1 ?_; rw [ku hab v, if_pos hvab, hv2]
  .
   push Not at hvab
   rw [if_neg (by tauto), <- hinc_img_other v hvab.1 hvab.2]; refine (hvalid v).2 ?_; rw [ku hab v, if_neg (by tauto), hv2]
omit [DecidableEq E] in
lemma jc {G : MG V E}
  (hge4 : 4 ≤ (G.qd).card) :
  ∃ a b : V, a ∈ G.qd /\ b ∈ G.qd /\ a ≠ b /\
   ∀ e : E, s((G.ends e).1, (G.ends e).2) ≠ s(a, b) := by
 have hne : (G.qd).Nonempty := Finset.card_pos.mp (by omega)
 obtain ⟨a, ha⟩ := hne
 have ha2 : (G.q0 a).card = 2 := (mem_filter.mp ha).2
 let N : Finset V := (G.q0 a).image (fun e => G.qs e a)
 have hN_card : N.card ≤ 2 := (card_image_le).trans (by omega)
 let S : Finset V := G.qd \ insert a N
 have hS_pos : 0 < S.card := by
  have h1 : (insert a N).card ≤ 3 := (Finset.card_insert_le a N).trans (by omega)
  have h2 : (G.qd \ insert a N).card + (G.qd ∩ insert a N).card = (G.qd).card :=
   Finset.card_sdiff_add_card_inter G.qd (insert a N)
  have h3 : (G.qd ∩ insert a N).card ≤ (insert a N).card :=
   card_le_card (inter_subset_right (s₁ := G.qd) (s₂ := insert a N))
  dsimp only [S]; omega
 obtain ⟨b, hbS⟩ := Finset.card_pos.mp hS_pos; obtain ⟨hb, hb_not⟩ := mem_sdiff.mp hbS
 have hab : a ≠ b := fun h => hb_not (by simp [h])
 have hb_notN : b ∉ N := fun h => hb_not (mem_insert_of_mem h)
 refine ⟨a, b, ha, hb, hab, fun e he => hb_notN ?_⟩
 have hea : e ∈ G.q0 a := by
  rw [q1]; rcases Sym2.eq_iff.mp he with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
 have hoe : G.qs e a = b := by
  rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . simp [qs, h1, h2]
  . simp [qs, hab.symm, h1]
 exact mem_image.mpr ⟨e, hea, hoe⟩
lemma zv {G : MG V E}
  (h2ec : G.q7) (hcard3 : (G.qd).card = 3) :
  (∃ a b : V, a ∈ G.qd /\ b ∈ G.qd /\ a ≠ b /\
   ∀ e : E, s((G.ends e).1, (G.ends e).2) ≠ s(a, b)) \/
  (∃ col : E -> Fin 13, ∃ hcol : V -> Fin 13, G.qf col hcol) := by
 by_cases hex : ∃ a b : V, a ∈ G.qd /\ b ∈ G.qd /\ a ≠ b /\
   ∀ e : E, s((G.ends e).1, (G.ends e).2) ≠ s(a, b)
 . exact Or.inl hex
 .
  right
  push Not at hex; obtain ⟨a, b, c, hab, hac, hbc, hD_eq⟩ := card_eq_three.mp hcard3
  have ha : a ∈ G.qd := by rw [hD_eq]; simp
  have hb : b ∈ G.qd := by rw [hD_eq]; simp
  have hc : c ∈ G.qd := by rw [hD_eq]; simp
  have ha2 : (G.q0 a).card = 2 := (mem_filter.mp ha).2
  have hb2 : (G.q0 b).card = 2 := (mem_filter.mp hb).2
  have hc2 : (G.q0 c).card = 2 := (mem_filter.mp hc).2
  obtain ⟨eab, heab⟩ := hex a b ha hb hab; obtain ⟨eac, heac⟩ := hex a c ha hc hac; obtain ⟨ebc, hebc⟩ := hex b c hb hc hbc
  have heab_a : eab ∈ G.q0 a := by
   rw [q1]; rcases Sym2.eq_iff.mp heab with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
  have heab_b : eab ∈ G.q0 b := by
   rw [q1]; rcases Sym2.eq_iff.mp heab with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
  have heac_a : eac ∈ G.q0 a := by
   rw [q1]; rcases Sym2.eq_iff.mp heac with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
  have heac_c : eac ∈ G.q0 c := by
   rw [q1]; rcases Sym2.eq_iff.mp heac with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
  have hebc_b : ebc ∈ G.q0 b := by
   rw [q1]; rcases Sym2.eq_iff.mp hebc with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
  have hebc_c : ebc ∈ G.q0 c := by
   rw [q1]; rcases Sym2.eq_iff.mp hebc with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
  have hne_ab_ac : eab ≠ eac := fun h => by
   rw [h] at heab; have := heab.symm.trans heac; rcases Sym2.eq_iff.mp this with ⟨_, h2⟩ | ⟨h1, _⟩; exact hbc h2; exact hac h1
  have hne_ab_bc : eab ≠ ebc := fun h => by
   rw [h] at heab; have := heab.symm.trans hebc; rcases Sym2.eq_iff.mp this with ⟨h1, _⟩ | ⟨h1, _⟩; exact hab h1; exact hac h1
  have hne_ac_bc : eac ≠ ebc := fun h => by
   rw [h] at heac; have := heac.symm.trans hebc; rcases Sym2.eq_iff.mp this with ⟨h1, _⟩ | ⟨_, h2⟩; exact hab h1; exact hbc h2.symm
  have hinc_a : G.q0 a = {eab, eac} := by
   refine (eq_of_subset_of_card_le ?_ (by rw [card_pair hne_ab_ac, ha2])).symm; intro e he; rcases (by simpa using he : e = eab \/ e = eac) with rfl | rfl; exact heab_a; exact heac_a
  have hinc_b : G.q0 b = {eab, ebc} := by
   refine (eq_of_subset_of_card_le ?_ (by rw [card_pair hne_ab_bc, hb2])).symm; intro e he; rcases (by simpa using he : e = eab \/ e = ebc) with rfl | rfl; exact heab_b; exact hebc_b
  have hinc_c : G.q0 c = {eac, ebc} := by
   refine (eq_of_subset_of_card_le ?_ (by rw [card_pair hne_ac_bc, hc2])).symm; intro e he; rcases (by simpa using he : e = eac \/ e = ebc) with rfl | rfl; exact heac_c; exact hebc_c
  have hcut_empty : G.q2 ({a, b, c} : Finset V) = ∅ := by
   ext e; simp only [q3, notMem_empty, iff_false]
   have h_in : ∀ w ∈ ({a, b, c} : Finset V), e ∈ G.q0 w ->
     (G.ends e).1 ∈ ({a, b, c} : Finset V) /\ (G.ends e).2 ∈ ({a, b, c} : Finset V) := by
    intro w hw hew; rcases (by simpa using hw : w = a \/ w = b \/ w = c) with rfl | rfl | rfl
    .
     rw [hinc_a] at hew; rcases (by simpa using hew : e = eab \/ e = eac) with rfl | rfl
     . rcases Sym2.eq_iff.mp heab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
     . rcases Sym2.eq_iff.mp heac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    .
     rw [hinc_b] at hew; rcases (by simpa using hew : e = eab \/ e = ebc) with rfl | rfl
     . rcases Sym2.eq_iff.mp heab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
     . rcases Sym2.eq_iff.mp hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    .
     rw [hinc_c] at hew; rcases (by simpa using hew : e = eac \/ e = ebc) with rfl | rfl
     . rcases Sym2.eq_iff.mp heac with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
     . rcases Sym2.eq_iff.mp hebc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
   rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
   . exact h2 (h_in _ h1 ((q1 _ _ _).mpr (Or.inl rfl))).2
   . exact h1 (h_in _ h2 ((q1 _ _ _).mpr (Or.inr rfl))).1
  have hV_all : ∀ w : V, w = a \/ w = b \/ w = c := by
   intro w; by_contra hnot
   have hge := h2ec {a, b, c} ⟨a, by simp⟩ ⟨w, by simp; tauto⟩
   rw [hcut_empty, Finset.card_empty] at hge; omega
  let col : E -> Fin 13 := fun e => if e = eab then 0 else if e = eac then 1 else 2
  let hcol : V -> Fin 13 := fun w => if w = a then 4 else if w = b then 7 else 5
  refine ⟨col, hcol, fun w => ?_⟩; rcases hV_all w with rfl | rfl | rfl
  .
   refine ⟨fun h3 => absurd ha2 (by omega), fun _ => ?_⟩
   rw [hinc_a, image_insert, image_singleton]; simp only [col, hcol, ↓reduceIte, hne_ab_ac.symm]; decide
  .
   refine ⟨fun h3 => absurd hb2 (by omega), fun _ => ?_⟩
   rw [hinc_b, image_insert, image_singleton]; simp only [col, hcol, ↓reduceIte, hab.symm, hne_ab_bc.symm, hne_ac_bc.symm]; decide
  .
   refine ⟨fun h3 => absurd hc2 (by omega), fun _ => ?_⟩
   rw [hinc_c, image_insert, image_singleton]; simp only [col, hcol, ↓reduceIte, hac.symm, hbc.symm, hne_ab_ac.symm, hne_ab_bc.symm, hne_ac_bc.symm]; decide
lemma zw {G : MG V E}
  (hdeg : G.kd) (hsimp : G.IsSimple) (h2ec : G.q7)
  (hcard1 : (G.qd).card = 1)
  (hEndOracle : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G₀ : MG W F) (e₀ : F),
   G₀.qv -> G₀.q7 -> G₀.kl e₀ ->
   ∃ (c_h : Fin 13) (col₀ : F -> Fin 13) (c₁ c₂ : Fin 13), G₀.qm e₀ c_h col₀ c₁ c₂) :
  ∃ (col : E -> Fin 13) (hcol : V -> Fin 13), G.qf col hcol := by
 obtain ⟨vstar, hvstar_eq⟩ := card_eq_one.mp hcard1
 have hv2 : (G.q0 vstar).card = 2 := by
  have : vstar ∈ G.qd := by rw [hvstar_eq]; simp
  exact (mem_filter.mp this).2
 have hoth3 : ∀ w : V, w ≠ vstar -> (G.q0 w).card = 3 := fun w hw => by
  rcases hdeg w with h2 | h3
  .
   exfalso
   have : w ∈ G.qd := mem_filter.mpr ⟨mem_univ w, h2⟩
   rw [hvstar_eq] at this; exact hw (mem_singleton.mp this)
  . exact h3
 obtain ⟨e₁, e₂, he12, hinc_vs⟩ := card_eq_two.mp hv2
 have he1_vs : e₁ ∈ G.q0 vstar := by rw [hinc_vs]; simp
 have he2_vs : e₂ ∈ G.q0 vstar := by rw [hinc_vs]; simp
 have hx_sp := qt he1_vs
 have hy_sp := qt he2_vs
 set x := G.qs e₁ vstar
 set y := G.qs e₂ vstar
 have hx_ne : x ≠ vstar := hx_sp.2.1
 have hy_ne : y ≠ vstar := hy_sp.2.1
 have hxy : x ≠ y := fun h => he12 (hsimp e₁ e₂ (by rw [hx_sp.2.2.2, hy_sp.2.2.2, h]))
 have he1_inc : ∀ w : V, e₁ ∈ G.q0 w -> w = vstar \/ w = x := fun w hw => by
  rcases (q1 _ _ _).mp hw with h | h <;> rcases Sym2.eq_iff.mp hx_sp.2.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
   [exact Or.inl (h.symm.trans ha); exact Or.inr (h.symm.trans ha);
    exact Or.inr (h.symm.trans hb); exact Or.inl (h.symm.trans hb)]
 have he2_inc : ∀ w : V, e₂ ∈ G.q0 w -> w = vstar \/ w = y := fun w hw => by
  rcases (q1 _ _ _).mp hw with h | h <;> rcases Sym2.eq_iff.mp hy_sp.2.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
   [exact Or.inl (h.symm.trans ha); exact Or.inr (h.symm.trans ha);
    exact Or.inr (h.symm.trans hb); exact Or.inl (h.symm.trans hb)]
 let G₀ : MG {w : V // w ≠ vstar} (Option {e : E // e ≠ e₁ /\ e ≠ e₂}) :=
  { ends e' := match e' with
    | none => (⟨x, hx_ne⟩, ⟨y, hy_ne⟩)
    | some ⟨e, h1, h2⟩ =>
     have hn1 : (G.ends e).1 ≠ vstar := fun h => by
      have : e ∈ G.q0 vstar := (q1 _ _ _).mpr (Or.inl h)
      rw [hinc_vs] at this; simp [h1, h2] at this
     have hn2 : (G.ends e).2 ≠ vstar := fun h => by
      have : e ∈ G.q0 vstar := (q1 _ _ _).mpr (Or.inr h)
      rw [hinc_vs] at this; simp [h1, h2] at this
     (⟨(G.ends e).1, hn1⟩, ⟨(G.ends e).2, hn2⟩)
    loopless e' := by
     rcases e' with _ | ⟨e, h1, h2⟩
     . intro h; exact hxy (congrArg Subtype.val h)
     . intro h; exact G.loopless e (congrArg Subtype.val h) }
 have hG0_cubic : G₀.qv := by
  intro ⟨w, hwn⟩; rw [<- hoth3 w hwn]
  let f : Option {e : E // e ≠ e₁ /\ e ≠ e₂} -> E := fun e' =>
   match e' with | none => if w = x then e₁ else e₂ | some e => e.1
  refine card_bij (fun e' _ => f e') ?_ ?_ ?_
  .
   intro e' he'
   rcases e' with _ | ⟨e, h1, h2⟩
   .
    rw [q1] at he'; dsimp only [G₀, f] at he' ⊢
    rcases he' with h | h
    .
     have hwx : w = x := (congrArg Subtype.val h).symm
     rw [if_pos hwx, hwx]; exact hx_sp.1
    .
     have hwy : w = y := (congrArg Subtype.val h).symm
     rw [if_neg (hwy ▸ hxy.symm), hwy]; exact hy_sp.1
   .
    rw [q1] at he' ⊢; dsimp only [G₀, f] at he' ⊢
    rcases he' with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
  .
   intro a _ b _ hab
   rcases a with _ | ⟨ea, ha1, ha2⟩ <;> rcases b with _ | ⟨eb, hb1, hb2⟩
   . rfl
   . exfalso; dsimp only [f] at hab; split_ifs at hab <;> [exact hb1 hab.symm; exact hb2 hab.symm]
   . exfalso; dsimp only [f] at hab; split_ifs at hab <;> [exact ha1 hab; exact ha2 hab]
   . exact congrArg some (Subtype.ext hab)
  .
   intro e he
   by_cases h1 : e = e₁
   .
    subst h1; have hwx : w = x := (he1_inc w he).resolve_left hwn
    exact ⟨none, (q1 _ _ _).mpr (Or.inl (Subtype.ext hwx.symm)), by simp [f, hwx]⟩
   by_cases h2 : e = e₂
   .
    subst h2; have hwy : w = y := (he2_inc w he).resolve_left hwn
    exact ⟨none, (q1 _ _ _).mpr (Or.inr (Subtype.ext hwy.symm)), by simp [f, hwy, hxy.symm]⟩
   refine ⟨some ⟨e, h1, h2⟩, ?_, rfl⟩; rw [q1] at he ⊢; rcases he with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
 have hG0_2ec : G₀.q7 := by
  intro A' hA' hA'c
  let x' : {w : V // w ≠ vstar} := ⟨x, hx_ne⟩
  let y' : {w : V // w ≠ vstar} := ⟨y, hy_ne⟩
  let A : Finset V := A'.image Subtype.val
  let U : Finset V := if x' ∈ A' then insert vstar A else A
  have hmem_U : ∀ w : {w : V // w ≠ vstar}, w.1 ∈ U ↔ w ∈ A' := fun w => by
   dsimp only [U, A]; split_ifs <;> simp [w.2]
  have hvs_in : vstar ∈ U ↔ x' ∈ A' := by
   dsimp only [U, A]; split_ifs with h
   . simp [h]
   . simp only [h, iff_false, mem_image]; rintro ⟨w, _, hw⟩; exact w.2 hw
  have hx_in : x ∈ U ↔ x' ∈ A' := hmem_U x'
  have hy_in : y ∈ U ↔ y' ∈ A' := hmem_U y'
  have he1_ncut : e₁ ∉ G.q2 U := by
   rw [q3]; rcases Sym2.eq_iff.mp hx_sp.2.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;>
    simp [hvs_in, hx_in]
  have he2_cut_iff : e₂ ∈ G.q2 U ↔ none ∈ G₀.q2 A' := by
   rw [q3, q3]
   have hrhs : ((G₀.ends none).1 ∈ A' /\ (G₀.ends none).2 ∉ A' \/
     (G₀.ends none).1 ∉ A' /\ (G₀.ends none).2 ∈ A') ↔
     (x' ∈ A' /\ y' ∉ A' \/ x' ∉ A' /\ y' ∈ A') := Iff.rfl
   rw [hrhs]; rcases Sym2.eq_iff.mp hy_sp.2.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
   . rw [ha, hb]; simp only [hvs_in, hy_in]
   .
    rw [ha, hb]; simp only [hvs_in, hy_in]
    by_cases hxA : x' ∈ A' <;> by_cases hyA : y' ∈ A' <;> simp [hxA, hyA]
  have hU_ne : U.Nonempty := let ⟨w, hw⟩ := hA'; ⟨w.1, (hmem_U w).mpr hw⟩
  have hUc_ne : Uᶜ.Nonempty := let ⟨w, hw⟩ := hA'c; ⟨w.1, mem_compl.mpr (mt (hmem_U w).mp (mem_compl.mp hw))⟩
  have hcard_eq : (G₀.q2 A').card = (G.q2 U).card := by
   let f : Option {e : E // e ≠ e₁ /\ e ≠ e₂} -> E := fun e' => match e' with | none => e₂ | some e => e.1
   refine card_bij (fun e' _ => f e') ?_ ?_ ?_
   .
    intro e' he'; rcases e' with _ | ⟨e, h1, h2⟩
    . exact he2_cut_iff.mpr he'
    .
     rw [q3] at he' ⊢
     have h1U := hmem_U ((G₀.ends (some ⟨e, h1, h2⟩)).1)
     have h2U := hmem_U ((G₀.ends (some ⟨e, h1, h2⟩)).2)
     dsimp only [G₀, f] at h1U h2U ⊢; rw [h1U, h2U]; exact he'
   .
    intro a _ b _ hab
    rcases a with _ | ⟨ea, ha1, ha2⟩ <;> rcases b with _ | ⟨eb, hb1, hb2⟩
    . rfl
    . exact False.elim (hb2 hab.symm)
    . exact False.elim (ha2 hab)
    . exact congrArg some (Subtype.ext hab)
   .
    intro e he
    by_cases h1 : e = e₁; . exact False.elim (he1_ncut (h1 ▸ he))
    by_cases h2 : e = e₂; . subst h2; exact ⟨none, he2_cut_iff.mp he, rfl⟩
    refine ⟨some ⟨e, h1, h2⟩, ?_, rfl⟩; rw [q3] at he ⊢
    have h1U := hmem_U ((G₀.ends (some ⟨e, h1, h2⟩)).1)
    have h2U := hmem_U ((G₀.ends (some ⟨e, h1, h2⟩)).2)
    dsimp only [G₀] at h1U h2U
    rwa [<- h1U, <- h2U]
  rw [hcard_eq]; exact h2ec U hU_ne hUc_ne
 have hG0_simp : G₀.kl none := by
  intro f₁ f₂ h1 h2 hsym
  rcases f₁ with _ | ⟨e₁', ha1, ha2⟩
  . exact False.elim (h1 rfl)
  rcases f₂ with _ | ⟨e₂', hb1, hb2⟩
  . exact False.elim (h2 rfl)
  apply congrArg some; apply Subtype.ext
  apply hsimp e₁' e₂'
  dsimp only [G₀] at hsym; rcases Sym2.eq_iff.mp hsym with ⟨hA, hB⟩ | ⟨hA, hB⟩
  . exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val hA, congrArg Subtype.val hB⟩)
  . exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val hA, congrArg Subtype.val hB⟩)
 obtain ⟨c_h, col₀, c₁, c₂, hother, hx_blk, hy_blk, hvs_blk⟩ :=
  hEndOracle G₀ none hG0_cubic hG0_2ec hG0_simp
 let col : E -> Fin 13 := fun e =>
  if h1 : e = e₁ then c₁ else if h2 : e = e₂ then c₂ else col₀ (some ⟨e, h1, h2⟩)
 have hcol_e1 : col e₁ = c₁ := by simp [col]
 have hcol_e2 : col e₂ = c₂ := by simp [col, he12.symm]
 have hcol_s : ∀ (e : E) (h1 : e ≠ e₁) (h2 : e ≠ e₂), col e = col₀ (some ⟨e, h1, h2⟩) := fun e h1 h2 => by
  simp [col, h1, h2]
 refine ⟨col, fun _ => c_h, fun w => ?_⟩
 by_cases hvs : w = vstar
 .
  subst hvs
  refine ⟨fun h3 => absurd hv2 (by omega), fun _ => ?_⟩; rw [hinc_vs, image_insert, image_singleton, hcol_e1, hcol_e2]
  have hsw : ({c_h, c₁, c₂} : Finset (Fin 13)) = {c₁, c₂, c_h} := by
   ext z; simp only [mem_insert, mem_singleton]; tauto
  rw [hsw]; exact hvs_blk
 .
  refine ⟨fun _ => ?_, fun h2 => absurd (hoth3 w hvs) (by omega)⟩
  by_cases hwx : w = x
  .
   subst hwx
   have himg : (G.q0 x).image col = insert c₁ (((G₀.q0 ⟨x, hx_ne⟩).erase none).image col₀) := by
    ext z; simp only [mem_image, mem_insert, mem_erase, q1]; constructor
    .
     rintro ⟨e, he, rfl⟩
     by_cases h1 : e = e₁; . subst h1; exact Or.inl hcol_e1
     by_cases h2 : e = e₂; . exfalso; subst h2; rcases he2_inc x ((q1 _ _ _).mpr he) with h | h; exact hx_ne h; exact hxy h
     right; refine ⟨some ⟨e, h1, h2⟩, ⟨by simp, ?_⟩, (hcol_s e h1 h2).symm⟩; rcases he with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
    .
     rintro (rfl | ⟨e', ⟨hne, he'⟩, rfl⟩)
     . exact ⟨e₁, (q1 _ _ _).mp hx_sp.1, hcol_e1⟩
     .
      rcases e' with _ | ⟨e, h1, h2⟩; . exact False.elim (hne rfl)
      refine ⟨e, ?_, hcol_s e h1 h2⟩; rcases he' with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
   rw [himg]; exact hx_blk
  .
   by_cases hwy : w = y
   .
    subst hwy
    have himg : (G.q0 y).image col = insert c₂ (((G₀.q0 ⟨y, hy_ne⟩).erase none).image col₀) := by
     ext z; simp only [mem_image, mem_insert, mem_erase, q1]; constructor
     .
      rintro ⟨e, he, rfl⟩
      by_cases h1 : e = e₁; . exfalso; subst h1; rcases he1_inc y ((q1 _ _ _).mpr he) with h | h; exact hy_ne h; exact hxy h.symm
      by_cases h2 : e = e₂; . subst h2; exact Or.inl hcol_e2
      right; refine ⟨some ⟨e, h1, h2⟩, ⟨by simp, ?_⟩, (hcol_s e h1 h2).symm⟩; rcases he with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
     .
      rintro (rfl | ⟨e', ⟨hne, he'⟩, rfl⟩)
      . exact ⟨e₂, (q1 _ _ _).mp hy_sp.1, hcol_e2⟩
      .
       rcases e' with _ | ⟨e, h1, h2⟩; . exact False.elim (hne rfl)
       refine ⟨e, ?_, hcol_s e h1 h2⟩; rcases he' with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
    rw [himg]; exact hy_blk
   .
    have himg : (G.q0 w).image col = (G₀.q0 ⟨w, hvs⟩).image col₀ := by
     ext z; simp only [mem_image, q1]; constructor
     .
      rintro ⟨e, he, rfl⟩
      by_cases h1 : e = e₁; . exfalso; subst h1; rcases he1_inc w ((q1 _ _ _).mpr he) with h | h; exact hvs h; exact hwx h
      by_cases h2 : e = e₂; . exfalso; subst h2; rcases he2_inc w ((q1 _ _ _).mpr he) with h | h; exact hvs h; exact hwy h
      refine ⟨some ⟨e, h1, h2⟩, ?_, (hcol_s e h1 h2).symm⟩; rcases he with h | h; exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)
     .
      rintro ⟨e', he', rfl⟩
      rcases e' with _ | ⟨e, h1, h2⟩
      . dsimp only [G₀] at he'; rcases he' with h | h; exact False.elim (hwx (congrArg Subtype.val h).symm); exact False.elim (hwy (congrArg Subtype.val h).symm)
      .
       refine ⟨e, ?_, hcol_s e h1 h2⟩
       rcases he' with h | h; exact Or.inl (congrArg Subtype.val h); exact Or.inr (congrArg Subtype.val h)
    rw [himg]; exact hother ⟨w, hvs⟩ (fun h => hwx (congrArg Subtype.val h)) (fun h => hwy (congrArg Subtype.val h))
theorem jq
  (hMultiOracle : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (H : MG W F), H.qv -> H.q7 ->
   ∃ col : F -> Fin 13, H.qw col)
  (hEndOracle : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G₀ : MG W F) (e₀ : F),
   G₀.qv -> G₀.q7 -> G₀.kl e₀ ->
   ∃ (c_h : Fin 13) (col₀ : F -> Fin 13) (c₁ c₂ : Fin 13), G₀.qm e₀ c_h col₀ c₁ c₂) :
  ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G : MG W F), G.kd -> G.IsSimple -> G.q7 ->
   ∃ (col : F -> Fin 13) (hcol : W -> Fin 13), G.qf col hcol := by
 suffices h : ∀ k : ℕ, ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G : MG W F), (G.qd).card = k ->
   G.kd -> G.IsSimple -> G.q7 ->
   ∃ (col : F -> Fin 13) (hcol : W -> Fin 13), G.qf col hcol by
  intro W F _ _ _ _ G hd hs h2; exact h _ G rfl hd hs h2
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
  intro W F _ _ _ _ G hk hdeg hsimp h2ec
  by_cases hk0 : k = 0
  ·
   have hcubic : G.qv := fun v => by
    rcases hdeg v with h2 | h3
    .
     exfalso
     have hmem : v ∈ G.qd := mem_filter.mpr ⟨mem_univ v, h2⟩
     have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
    . exact h3
   obtain ⟨col, hcol⟩ := hMultiOracle G hcubic h2ec; exact ⟨col, fun _ => 0, hcol.toHalfEdge hcubic⟩
  .
   by_cases hk1 : k = 1
   ·
    exact zw hdeg hsimp h2ec (by omega) hEndOracle
   .
    by_cases hk2 : k = 2
    ·
     obtain ⟨a, b, hab, hD_eq⟩ := card_eq_two.mp (by omega : (G.qd).card = 2)
     have ha : a ∈ G.qd := by rw [hD_eq]; simp
     have hb : b ∈ G.qd := by rw [hD_eq]; simp
     have ha2 : (G.q0 a).card = 2 := (mem_filter.mp ha).2
     have hb2 : (G.q0 b).card = 2 := (mem_filter.mp hb).2
     obtain ⟨hdeg', hcard'⟩ := z9 hdeg hab ha hb
     have hcubic' : (G.zo a b hab).qv := fun v => by
      rcases hdeg' v with h2 | h3
      .
       exfalso
       have hmem : v ∈ (G.zo a b hab).qd := mem_filter.mpr ⟨mem_univ v, h2⟩
       have := Finset.card_pos.mpr ⟨v, hmem⟩; omega
      . exact h3
     have h2ec' := z8 h2ec hab
     obtain ⟨col', hcol'⟩ := hMultiOracle _ hcubic' h2ec'; exact ⟨_, _, kn hab ha2 hb2 (hcol'.toHalfEdge hcubic')⟩
    .
     by_cases hk3 : k = 3
     ·
      rcases zv h2ec (by omega) with
       ⟨a, b, ha, hb, hab, hnonadj⟩ | htri
      .
       have ha2 : (G.q0 a).card = 2 := (mem_filter.mp ha).2
       have hb2 : (G.q0 b).card = 2 := (mem_filter.mp hb).2
       obtain ⟨hdeg', hcard'⟩ := z9 hdeg hab ha hb
       have hsimp' := q0k hsimp hab hnonadj
       have h2ec' := z8 h2ec hab
       obtain ⟨col', hcol', hvalid'⟩ := ih (k - 2) (by omega) _ (by omega) hdeg' hsimp' h2ec'; exact ⟨_, _, kn hab ha2 hb2 hvalid'⟩
      . exact htri
     ·
      obtain ⟨a, b, ha, hb, hab, hnonadj⟩ := jc (G := G) (by omega)
      have ha2 : (G.q0 a).card = 2 := (mem_filter.mp ha).2
      have hb2 : (G.q0 b).card = 2 := (mem_filter.mp hb).2
      obtain ⟨hdeg', hcard'⟩ := z9 hdeg hab ha hb
      have hsimp' := q0k hsimp hab hnonadj
      have h2ec' := z8 h2ec hab
      obtain ⟨col', hcol', hvalid'⟩ := ih (k - 2) (by omega) _ (by omega) hdeg' hsimp' h2ec'; exact ⟨_, _, kn hab ha2 hb2 hvalid'⟩
omit [Fintype V] [DecidableEq E] in
lemma qf.translate {G : MG V E} {col : E -> Fin 13} {hcol : V -> Fin 13}
  (h : G.qf col hcol) (t : Fin 13) :
  G.qf (fun e => col e + t) (fun v => hcol v + t) := by
 intro v; refine ⟨fun h3 => ?_, fun h2 => ?_⟩
 .
  have htr := ko t _ ((h v).1 h3)
  simpa [Finset.image_image, Function.comp_def] using htr
 .
  have htr := ko t _ ((h v).2 h2)
  simpa [image_insert, Finset.image_image, Function.comp_def] using htr
def zl (G : MG V E) (r : V) : Prop :=
 G.IsSimple /\ G.IsConnected /\ (G.q0 r).card = 2 /\ ∀ v : V, v ≠ r -> (G.q0 v).card = 3
def k0 (G : MG V E) (S : Finset V) :
  MG {w : V // w ∈ S} {e : E // (G.ends e).1 ∈ S /\ (G.ends e).2 ∈ S} where
 ends e := (⟨(G.ends e.1).1, e.2.1⟩, ⟨(G.ends e.1).2, e.2.2⟩)
 loopless e h := G.loopless e.1 (congrArg Subtype.val h)
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma je {G : MG V E} (hsimp : G.IsSimple) (S : Finset V) :
  (G.k0 S).IsSimple := by
 intro e₁ e₂ h
 apply Subtype.ext; apply hsimp
 rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
 . exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
 . exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
lemma j3 {S : Finset V} (hSc : Sᶜ.Nonempty) :
  Fintype.card {w : V // w ∈ S} < Fintype.card V := by
 rw [Fintype.card_subtype, <- Finset.card_univ]
 have hfilt : (Finset.univ.filter fun x : V => x ∈ S) = S := by ext x; simp
 rw [hfilt]; obtain ⟨w, hw⟩ := hSc; rw [mem_compl] at hw; exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
  ⟨subset_univ _, fun heq => hw (by rw [heq]; exact mem_univ w)⟩)
omit [Fintype V] in
lemma q0c (G : MG V E) (S : Finset V) (w : {w : V // w ∈ S}) :
  ((G.k0 S).q0 w).image Subtype.val =
   (G.q0 w.1).filter fun e => (G.ends e).1 ∈ S /\ (G.ends e).2 ∈ S := by
 ext e; simp only [mem_image, mem_filter, q1]; constructor
 .
  rintro ⟨⟨e', h1, h2⟩, he', rfl⟩
  refine ⟨?_, h1, h2⟩; rcases he' with h | h
  . exact Or.inl (congrArg Subtype.val h)
  . exact Or.inr (congrArg Subtype.val h)
 .
  rintro ⟨he, h1, h2⟩
  refine ⟨⟨e, h1, h2⟩, ?_, rfl⟩; rcases he with h | h
  . exact Or.inl (Subtype.ext h)
  . exact Or.inr (Subtype.ext h)
omit [Fintype V] in
lemma k1 (G : MG V E) (S : Finset V) (w : {w : V // w ∈ S}) :
  ((G.k0 S).q0 w).image Subtype.val = (G.q0 w.1) \ (G.q2 S) := by
 rw [q0c]; ext e; simp only [mem_filter, mem_sdiff, q1, q3]; constructor
 .
  rintro ⟨he, h1, h2⟩
  exact ⟨he, fun hcut => by rcases hcut with ⟨_, hn⟩ | ⟨hn, _⟩; exact hn h2; exact hn h1⟩
 .
  rintro ⟨he, hncut⟩
  refine ⟨he, ?_⟩; rcases he with h1 | h2
  .
   have hm1 : (G.ends e).1 ∈ S := h1 ▸ w.2
   exact ⟨hm1, by by_contra hm2; exact hncut (Or.inl ⟨hm1, hm2⟩)⟩
  .
   have hm2 : (G.ends e).2 ∈ S := h2 ▸ w.2
   exact ⟨by by_contra hm1; exact hncut (Or.inr ⟨hm1, hm2⟩), hm2⟩
omit [Fintype V] in
lemma qy (G : MG V E) (S : Finset V) (w : {w : V // w ∈ S}) :
  ((G.k0 S).q0 w).card + ((G.q0 w.1) ∩ (G.q2 S)).card =
   (G.q0 w.1).card := by
 have hinj : Function.Injective (Subtype.val : {e : E // (G.ends e).1 ∈ S /\ (G.ends e).2 ∈ S} -> E) :=
  Subtype.val_injective
 rw [<- card_image_of_injective _ hinj, k1]; exact Finset.card_sdiff_add_card_inter (G.q0 w.1) (G.q2 S)
lemma kh {G : MG V E} (hsimp : G.IsSimple) (hconn : G.IsConnected)
  {S : Finset V} {b : E} (hcut : G.q2 S = {b})
  {u : V} (hu : u ∈ S) (hbu : b ∈ G.q0 u)
  (hdegS : ∀ w ∈ S, (G.q0 w).card = 3) :
  (G.k0 S).zl ⟨u, hu⟩ := by
 have hb_cut : b ∈ G.q2 S := by rw [hcut]; simp
 have hbu_only : ∀ w ∈ S, b ∈ G.q0 w -> w = u := fun w hw hbw => by
  rcases (q3 _ _ _).mp hb_cut with ⟨h1, h2⟩ | ⟨h1, h2⟩
  .
   rcases (q1 _ _ _).mp hbu with ha | ha
   .
    rcases (q1 _ _ _).mp hbw with hb | hb
    . exact hb.symm.trans ha
    . exact False.elim (h2 (hb ▸ hw))
   . exact False.elim (h2 (ha ▸ hu))
  .
   rcases (q1 _ _ _).mp hbu with ha | ha
   . exact False.elim (h1 (ha ▸ hu))
   .
    rcases (q1 _ _ _).mp hbw with hb | hb
    . exact False.elim (h1 (hb ▸ hw))
    . exact hb.symm.trans ha
 have hconn_S : (G.k0 S).IsConnected := by
  intro A hA hAc
  let A0 : Finset V := A.image Subtype.val
  let B0 : Finset V := S \ A0
  have hA0_sub : A0 ⊆ S := fun w hw => by obtain ⟨x, _, rfl⟩ := mem_image.mp hw; exact x.2
  have hA0_ne : A0.Nonempty := let ⟨x, hx⟩ := hA; ⟨x.1, mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hB0_ne : B0.Nonempty := by
   obtain ⟨x, hx⟩ := hAc; rw [mem_compl] at hx; refine ⟨x.1, mem_sdiff.mpr ⟨x.2, fun hm => hx ?_⟩⟩; obtain ⟨y, hy, hyx⟩ := mem_image.mp hm; exact Subtype.ext hyx ▸ hy
  have hmem_A0 : ∀ w : {w : V // w ∈ S}, w.1 ∈ A0 ↔ w ∈ A := fun w => by
   simp only [A0, mem_image]; constructor
   . rintro ⟨y, hy, hyw⟩; exact Subtype.ext hyw ▸ hy
   . intro hw; exact ⟨w, hw, rfl⟩
  have hcut_sub : ∀ T : Finset V, T ⊆ S -> u ∉ T -> G.q2 T ⊆ ((G.k0 S).q2 A).image Subtype.val ->
    T.Nonempty -> Tᶜ.Nonempty -> 1 ≤ ((G.k0 S).q2 A).card := fun T _ _ hsub hT hTc => by
   have hge := hconn T hT hTc
   calc 1 ≤ (G.q2 T).card := hge
    _ ≤ (((G.k0 S).q2 A).image Subtype.val).card := card_le_card hsub
    _ ≤ ((G.k0 S).q2 A).card := card_image_le
  by_cases huA : u ∈ A0
  .
   have huB : u ∉ B0 := fun h => (mem_sdiff.mp h).2 huA
   have hB0c : B0ᶜ.Nonempty := ⟨u, mem_compl.mpr huB⟩
   refine hcut_sub B0 Finset.sdiff_subset huB ?_ hB0_ne hB0c; intro e he
   have hne_b : e ≠ b := by
    intro heb; rw [heb] at he; rcases (q3 _ _ _).mp he with ⟨h1, _⟩ | ⟨_, h2⟩
    .
     have h1S : (G.ends b).1 ∈ S := (mem_sdiff.mp h1).1
     exact huB (hbu_only _ h1S ((q1 _ _ _).mpr (Or.inl rfl)) ▸ h1)
    .
     have h2S : (G.ends b).2 ∈ S := (mem_sdiff.mp h2).1
     exact huB (hbu_only _ h2S ((q1 _ _ _).mpr (Or.inr rfl)) ▸ h2)
   have hnot_cutS : e ∉ G.q2 S := by rw [hcut, mem_singleton]; exact hne_b
   have h12S : (G.ends e).1 ∈ S /\ (G.ends e).2 ∈ S := by
    rcases (q3 _ _ _).mp he with ⟨h1, _⟩ | ⟨_, h2⟩
    .
     have hm1 : (G.ends e).1 ∈ S := (mem_sdiff.mp h1).1
     exact ⟨hm1, by by_contra hm2; exact hnot_cutS ((q3 _ _ _).mpr (Or.inl ⟨hm1, hm2⟩))⟩
    .
     have hm2 : (G.ends e).2 ∈ S := (mem_sdiff.mp h2).1
     exact ⟨by by_contra hm1; exact hnot_cutS ((q3 _ _ _).mpr (Or.inr ⟨hm1, hm2⟩)), hm2⟩
   refine mem_image.mpr ⟨⟨e, h12S⟩, (q3 _ _ _).mpr ?_, rfl⟩; rcases (q3 _ _ _).mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
   .
    right; refine ⟨fun hm => (mem_sdiff.mp h1).2 ((hmem_A0 _).mpr hm),
     (hmem_A0 ⟨(G.ends e).2, h12S.2⟩).mp ?_⟩
    by_contra hnot; exact h2 (mem_sdiff.mpr ⟨h12S.2, hnot⟩)
   .
    left; refine ⟨(hmem_A0 ⟨(G.ends e).1, h12S.1⟩).mp ?_,
     fun hm => (mem_sdiff.mp h2).2 ((hmem_A0 _).mpr hm)⟩
    by_contra hnot; exact h1 (mem_sdiff.mpr ⟨h12S.1, hnot⟩)
  .
   have hA0c : A0ᶜ.Nonempty := ⟨u, mem_compl.mpr huA⟩
   refine hcut_sub A0 hA0_sub huA ?_ hA0_ne hA0c; intro e he
   have hne_b : e ≠ b := by
    intro heb; rw [heb] at he; rcases (q3 _ _ _).mp he with ⟨h1, _⟩ | ⟨_, h2⟩
    . exact huA (hbu_only _ (hA0_sub h1) ((q1 _ _ _).mpr (Or.inl rfl)) ▸ h1)
    . exact huA (hbu_only _ (hA0_sub h2) ((q1 _ _ _).mpr (Or.inr rfl)) ▸ h2)
   have hnot_cutS : e ∉ G.q2 S := by rw [hcut, mem_singleton]; exact hne_b
   have h12S : (G.ends e).1 ∈ S /\ (G.ends e).2 ∈ S := by
    rcases (q3 _ _ _).mp he with ⟨h1, _⟩ | ⟨_, h2⟩
    .
     have hm1 : (G.ends e).1 ∈ S := hA0_sub h1
     exact ⟨hm1, by by_contra hm2; exact hnot_cutS ((q3 _ _ _).mpr (Or.inl ⟨hm1, hm2⟩))⟩
    .
     have hm2 : (G.ends e).2 ∈ S := hA0_sub h2
     exact ⟨by by_contra hm1; exact hnot_cutS ((q3 _ _ _).mpr (Or.inr ⟨hm1, hm2⟩)), hm2⟩
   refine mem_image.mpr ⟨⟨e, h12S⟩, (q3 _ _ _).mpr ?_, rfl⟩; rcases (q3 _ _ _).mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
   . left; exact ⟨(hmem_A0 ⟨(G.ends e).1, h12S.1⟩).mp h1, fun hm => h2 ((hmem_A0 _).mpr hm)⟩
   . right; exact ⟨fun hm => h1 ((hmem_A0 _).mpr hm), (hmem_A0 ⟨(G.ends e).2, h12S.2⟩).mp h2⟩
 refine ⟨je hsimp S, hconn_S, ?_, ?_⟩
 .
  have hadd := qy G S ⟨u, hu⟩
  have hinter : G.q0 u ∩ G.q2 S = {b} := by
   rw [hcut]; ext e; simp [hbu]
  rw [hinter, card_singleton, hdegS u hu] at hadd; omega
 .
  intro ⟨w, hw⟩ hne
  have hwu : w ≠ u := fun h => hne (Subtype.ext h)
  have hadd := qy G S ⟨w, hw⟩
  have hinter : G.q0 w ∩ G.q2 S = ∅ := by
   rw [hcut]; ext e; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]; rintro ⟨h1, rfl⟩; exact hwu (hbu_only w hw h1)
  rw [hinter, Finset.card_empty, hdegS w hw] at hadd; omega
theorem jy {G : MG V E}
  {S : Finset V} {b : E} (hcut : G.q2 S = {b})
  {u v : V} (hu : u ∈ S) (hv : v ∈ Sᶜ)
  (hbu : b ∈ G.q0 u) (hbv : b ∈ G.q0 v)
  (hdegS : ∀ w : {w : V // w ∈ S}, w.1 ≠ u -> ((G.k0 S).q0 w).card = 3)
  (hdegSc : ∀ w : {w : V // w ∈ Sᶜ}, w.1 ≠ v -> ((G.k0 Sᶜ).q0 w).card = 3)
  (hu2 : ((G.k0 S).q0 ⟨u, hu⟩).card = 2)
  (hv2 : ((G.k0 Sᶜ).q0 ⟨v, hv⟩).card = 2)
  {colL : {e : E // (G.ends e).1 ∈ S /\ (G.ends e).2 ∈ S} -> Fin 13}
  {hcolL : {w : V // w ∈ S} -> Fin 13}
  (hL : (G.k0 S).qf colL hcolL)
  {colR : {e : E // (G.ends e).1 ∈ Sᶜ /\ (G.ends e).2 ∈ Sᶜ} -> Fin 13}
  {hcolR : {w : V // w ∈ Sᶜ} -> Fin 13}
  (hR : (G.k0 Sᶜ).qf colR hcolR)
  (c_target : Fin 13) :
  ∃ col : E -> Fin 13, G.qw col /\ col b = c_target := by
 have hsub_add : ∀ a c : Fin 13, a + (c - a) = c := by decide
 let tL : Fin 13 := c_target - hcolL ⟨u, hu⟩
 let tR : Fin 13 := c_target - hcolR ⟨v, hv⟩
 have hL' := hL.translate tL
 have hR' := hR.translate tR
 let colL' := fun e => colL e + tL
 let colR' := fun e => colR e + tR
 have hL_u : hcolL ⟨u, hu⟩ + tL = c_target := hsub_add _ _
 have hR_v : hcolR ⟨v, hv⟩ + tR = c_target := hsub_add _ _
 have hb_cut : b ∈ G.q2 S := by rw [hcut]; simp
 have hbu_only : ∀ w ∈ S, b ∈ G.q0 w -> w = u := fun w hw hbw => by
  rcases (q3 _ _ _).mp hb_cut with ⟨h1, h2⟩ | ⟨h1, h2⟩
  .
   rcases (q1 _ _ _).mp hbu with ha | ha
   . rcases (q1 _ _ _).mp hbw with hb | hb; exact hb.symm.trans ha; exact False.elim (h2 (hb ▸ hw))
   . exact False.elim (h2 (ha ▸ hu))
  .
   rcases (q1 _ _ _).mp hbu with ha | ha
   . exact False.elim (h1 (ha ▸ hu))
   . rcases (q1 _ _ _).mp hbw with hb | hb; exact False.elim (h1 (hb ▸ hw)); exact hb.symm.trans ha
 have hbv_only : ∀ w ∈ Sᶜ, b ∈ G.q0 w -> w = v := fun w hw hbw => by
  have hb_cut' : b ∈ G.q2 Sᶜ := by rw [qc]; exact hb_cut
  rcases (q3 _ _ _).mp hb_cut' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  .
   rcases (q1 _ _ _).mp hbv with ha | ha
   . rcases (q1 _ _ _).mp hbw with hb | hb; exact hb.symm.trans ha; exact False.elim (h2 (hb ▸ hw))
   . exact False.elim (h2 (ha ▸ hv))
  .
   rcases (q1 _ _ _).mp hbv with ha | ha
   . exact False.elim (h1 (ha ▸ hv))
   . rcases (q1 _ _ _).mp hbw with hb | hb; exact False.elim (h1 (hb ▸ hw)); exact hb.symm.trans ha
 let col : E -> Fin 13 := fun e =>
  if h1 : (G.ends e).1 ∈ S /\ (G.ends e).2 ∈ S then colL' ⟨e, h1⟩
  else if h2 : (G.ends e).1 ∈ Sᶜ /\ (G.ends e).2 ∈ Sᶜ then colR' ⟨e, h2⟩
  else c_target
 have hcol_b : col b = c_target := by
  have hn1 : ¬((G.ends b).1 ∈ S /\ (G.ends b).2 ∈ S) := fun ⟨h1, h2⟩ => by
   rcases (q3 _ _ _).mp hb_cut with ⟨_, hn⟩ | ⟨hn, _⟩; exact hn h2; exact hn h1
  have hn2 : ¬((G.ends b).1 ∈ Sᶜ /\ (G.ends b).2 ∈ Sᶜ) := fun ⟨h1, h2⟩ => by
   rw [mem_compl] at h1 h2; rcases (q3 _ _ _).mp hb_cut with ⟨ha, _⟩ | ⟨_, ha⟩; exact h1 ha; exact h2 ha
  dsimp only [col]; rw [dif_neg hn1, dif_neg hn2]
 refine ⟨col, fun w => ?_, hcol_b⟩
 by_cases hwS : w ∈ S
 .
  have hpart : G.q0 w =
    ((G.k0 S).q0 ⟨w, hwS⟩).image Subtype.val ∪ (G.q0 w ∩ G.q2 S) := by
   rw [k1]; exact (Finset.sdiff_union_inter _ _).symm
  have himg_in : (((G.k0 S).q0 ⟨w, hwS⟩).image Subtype.val).image col =
    ((G.k0 S).q0 ⟨w, hwS⟩).image colL' := by
   ext z; simp only [mem_image]; constructor
   .
    rintro ⟨e, ⟨⟨e', h1, h2⟩, he', rfl⟩, rfl⟩
    exact ⟨⟨e', h1, h2⟩, he', by simp [col, h1, h2]⟩
   .
    rintro ⟨⟨e', h1, h2⟩, he', rfl⟩
    exact ⟨e', ⟨⟨e', h1, h2⟩, he', rfl⟩, by simp [col, h1, h2]⟩
  by_cases hwu : w = u
  .
   subst w
   have hinter : G.q0 u ∩ G.q2 S = {b} := by rw [hcut]; ext e; simp [hbu]
   rw [hpart, hinter, image_union, himg_in, image_singleton, Finset.union_singleton, hcol_b]
   have hblk := (hL' ⟨u, hwS⟩).2 hu2
   simpa [colL', hL_u] using hblk
  .
   have hinter : G.q0 w ∩ G.q2 S = ∅ := by
    rw [hcut]; ext e; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]; rintro ⟨he, rfl⟩; exact hwu (hbu_only w hwS he)
   rw [hpart, hinter, union_empty, himg_in]; exact (hL' ⟨w, hwS⟩).1 (hdegS ⟨w, hwS⟩ hwu)
 .
  have hwSc : w ∈ Sᶜ := mem_compl.mpr hwS
  have hcut' : G.q2 Sᶜ = {b} := by rw [qc]; exact hcut
  have hpart : G.q0 w =
    ((G.k0 Sᶜ).q0 ⟨w, hwSc⟩).image Subtype.val ∪ (G.q0 w ∩ G.q2 Sᶜ) := by
   rw [k1]; exact (Finset.sdiff_union_inter _ _).symm
  have himg_in : (((G.k0 Sᶜ).q0 ⟨w, hwSc⟩).image Subtype.val).image col =
    ((G.k0 Sᶜ).q0 ⟨w, hwSc⟩).image colR' := by
   ext z; simp only [mem_image]; constructor
   .
    rintro ⟨e, ⟨⟨e', h1, h2⟩, he', rfl⟩, rfl⟩
    have hn1 : ¬((G.ends e').1 ∈ S /\ (G.ends e').2 ∈ S) := fun ⟨ha, _⟩ => mem_compl.mp h1 ha
    exact ⟨⟨e', h1, h2⟩, he', by dsimp only [col]; rw [dif_neg hn1, dif_pos ⟨h1, h2⟩]⟩
   .
    rintro ⟨⟨e', h1, h2⟩, he', rfl⟩
    have hn1 : ¬((G.ends e').1 ∈ S /\ (G.ends e').2 ∈ S) := fun ⟨ha, _⟩ => mem_compl.mp h1 ha
    exact ⟨e', ⟨⟨e', h1, h2⟩, he', rfl⟩, by dsimp only [col]; rw [dif_neg hn1, dif_pos ⟨h1, h2⟩]⟩
  by_cases hwv : w = v
  .
   subst w
   have hinter : G.q0 v ∩ G.q2 Sᶜ = {b} := by rw [hcut']; ext e; simp [hbv]
   rw [hpart, hinter, image_union, himg_in, image_singleton, Finset.union_singleton, hcol_b]
   have hblk := (hR' ⟨v, hwSc⟩).2 hv2
   simpa [colR', hR_v] using hblk
  .
   have hinter : G.q0 w ∩ G.q2 Sᶜ = ∅ := by
    rw [hcut']; ext e; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]; rintro ⟨he, rfl⟩; exact hwv (hbv_only w hwSc he)
   rw [hpart, hinter, union_empty, himg_in]; exact (hR' ⟨w, hwSc⟩).1 (hdegSc ⟨w, hwSc⟩ hwv)
omit [Fintype V] in
theorem zy {H : MG V E} {r : V}
  {e₁ e₂ : E} (he12 : e₁ ≠ e₂) (hinc_r : H.q0 r = {e₁, e₂})
  {C₁ C₂ : Finset V} (hdisj : Disjoint C₁ C₂)
  (hr1 : r ∉ C₁) (hr2 : r ∉ C₂)
  (hcover : ∀ w : V, w = r \/ w ∈ C₁ \/ w ∈ C₂)
  (hcut1 : H.q2 C₁ = {e₁}) (hcut2 : H.q2 C₂ = {e₂})
  {x₁ x₂ : V} (hx1 : x₁ ∈ C₁) (hx2 : x₂ ∈ C₂)
  (he1_x1 : e₁ ∈ H.q0 x₁) (he2_x2 : e₂ ∈ H.q0 x₂)
  (hdeg1 : ∀ w : {w : V // w ∈ C₁}, w.1 ≠ x₁ -> ((H.k0 C₁).q0 w).card = 3)
  (hdeg2 : ∀ w : {w : V // w ∈ C₂}, w.1 ≠ x₂ -> ((H.k0 C₂).q0 w).card = 3)
  (hx1_deg : ((H.k0 C₁).q0 ⟨x₁, hx1⟩).card = 2)
  (hx2_deg : ((H.k0 C₂).q0 ⟨x₂, hx2⟩).card = 2)
  (hr_other : ∀ w : V, w ≠ r -> (H.q0 w).card = 3)
  (c_target : Fin 13)
  {col1 : {e : E // (H.ends e).1 ∈ C₁ /\ (H.ends e).2 ∈ C₁} -> Fin 13}
  {hcol1 : {w : V // w ∈ C₁} -> Fin 13}
  (h1 : (H.k0 C₁).qf col1 hcol1) (h1_root : hcol1 ⟨x₁, hx1⟩ = c_target + 1)
  {col2 : {e : E // (H.ends e).1 ∈ C₂ /\ (H.ends e).2 ∈ C₂} -> Fin 13}
  {hcol2 : {w : V // w ∈ C₂} -> Fin 13}
  (h2 : (H.k0 C₂).qf col2 hcol2) (h2_root : hcol2 ⟨x₂, hx2⟩ = c_target + 4) :
  ∃ (col : E -> Fin 13) (hcol : V -> Fin 13),
   H.qf col hcol /\ hcol r = c_target := by
 have he1_cut : e₁ ∈ H.q2 C₁ := by rw [hcut1]; simp
 have he2_cut : e₂ ∈ H.q2 C₂ := by rw [hcut2]; simp
 have he1_only : ∀ w ∈ C₁, e₁ ∈ H.q0 w -> w = x₁ := fun w hw hbw => by
  rcases (q3 _ _ _).mp he1_cut with ⟨ha, hb⟩ | ⟨ha, hb⟩
  .
   rcases (q1 _ _ _).mp he1_x1 with h | h
   . rcases (q1 _ _ _).mp hbw with h' | h'; exact h'.symm.trans h; exact False.elim (hb (h' ▸ hw))
   . exact False.elim (hb (h ▸ hx1))
  .
   rcases (q1 _ _ _).mp he1_x1 with h | h
   . exact False.elim (ha (h ▸ hx1))
   . rcases (q1 _ _ _).mp hbw with h' | h'; exact False.elim (ha (h' ▸ hw)); exact h'.symm.trans h
 have he2_only : ∀ w ∈ C₂, e₂ ∈ H.q0 w -> w = x₂ := fun w hw hbw => by
  rcases (q3 _ _ _).mp he2_cut with ⟨ha, hb⟩ | ⟨ha, hb⟩
  .
   rcases (q1 _ _ _).mp he2_x2 with h | h
   . rcases (q1 _ _ _).mp hbw with h' | h'; exact h'.symm.trans h; exact False.elim (hb (h' ▸ hw))
   . exact False.elim (hb (h ▸ hx2))
  .
   rcases (q1 _ _ _).mp he2_x2 with h | h
   . exact False.elim (ha (h ▸ hx2))
   . rcases (q1 _ _ _).mp hbw with h' | h'; exact False.elim (ha (h' ▸ hw)); exact h'.symm.trans h
 let col : E -> Fin 13 := fun e =>
  if hc1 : (H.ends e).1 ∈ C₁ /\ (H.ends e).2 ∈ C₁ then col1 ⟨e, hc1⟩
  else if hc2 : (H.ends e).1 ∈ C₂ /\ (H.ends e).2 ∈ C₂ then col2 ⟨e, hc2⟩
  else if e = e₁ then c_target + 1
  else c_target + 4
 have hcol_e1 : col e₁ = c_target + 1 := by
  have hn1 : ¬((H.ends e₁).1 ∈ C₁ /\ (H.ends e₁).2 ∈ C₁) := fun ⟨ha, hb⟩ => by
   rcases (q3 _ _ _).mp he1_cut with ⟨_, hn⟩ | ⟨hn, _⟩; exact hn hb; exact hn ha
  have hn2 : ¬((H.ends e₁).1 ∈ C₂ /\ (H.ends e₁).2 ∈ C₂) := fun ⟨ha, hb⟩ => by
   rcases (q3 _ _ _).mp he1_cut with ⟨hc, _⟩ | ⟨_, hc⟩
   . exact Finset.disjoint_left.mp hdisj hc ha
   . exact Finset.disjoint_left.mp hdisj hc hb
  simp [col, hn1, hn2]
 have hcol_e2 : col e₂ = c_target + 4 := by
  have hn1 : ¬((H.ends e₂).1 ∈ C₁ /\ (H.ends e₂).2 ∈ C₁) := fun ⟨ha, hb⟩ => by
   rcases (q3 _ _ _).mp he2_cut with ⟨hc, _⟩ | ⟨_, hc⟩
   . exact Finset.disjoint_right.mp hdisj hc ha
   . exact Finset.disjoint_right.mp hdisj hc hb
  have hn2 : ¬((H.ends e₂).1 ∈ C₂ /\ (H.ends e₂).2 ∈ C₂) := fun ⟨ha, hb⟩ => by
   rcases (q3 _ _ _).mp he2_cut with ⟨_, hn⟩ | ⟨hn, _⟩; exact hn hb; exact hn ha
  simp [col, hn1, hn2, he12.symm]
 refine ⟨col, fun _ => c_target, fun w => ?_, rfl⟩; rcases hcover w with rfl | hw1 | hw2
 .
  refine ⟨fun h3 => ?_, fun _ => ?_⟩
  . rw [hinc_r, card_pair he12] at h3; omega
  .
   rw [hinc_r, image_insert, image_singleton, hcol_e1, hcol_e2]
   exact q0w c_target
 .
  have hne_r : w ≠ r := fun h => hr1 (h ▸ hw1)
  refine ⟨fun _ => ?_, fun h2 => absurd (hr_other w hne_r) (by omega)⟩
  have hpart : H.q0 w =
    ((H.k0 C₁).q0 ⟨w, hw1⟩).image Subtype.val ∪ (H.q0 w ∩ H.q2 C₁) := by
   rw [k1]; exact (Finset.sdiff_union_inter _ _).symm
  have himg : (((H.k0 C₁).q0 ⟨w, hw1⟩).image Subtype.val).image col =
    ((H.k0 C₁).q0 ⟨w, hw1⟩).image col1 := by
   ext z; simp only [mem_image]; constructor
   . rintro ⟨e, ⟨⟨e', ha, hb⟩, he', rfl⟩, rfl⟩; exact ⟨⟨e', ha, hb⟩, he', by simp [col, ha, hb]⟩
   . rintro ⟨⟨e', ha, hb⟩, he', rfl⟩; exact ⟨e', ⟨⟨e', ha, hb⟩, he', rfl⟩, by simp [col, ha, hb]⟩
  by_cases hwx : w = x₁
  .
   subst w
   have hinter : H.q0 x₁ ∩ H.q2 C₁ = {e₁} := by rw [hcut1]; ext e; simp [he1_x1]
   rw [hpart, hinter, image_union, himg, image_singleton, Finset.union_singleton, hcol_e1]
   have hblk := (h1 ⟨x₁, hw1⟩).2 hx1_deg
   rwa [h1_root] at hblk
  .
   have hinter : H.q0 w ∩ H.q2 C₁ = ∅ := by
    rw [hcut1]; ext e; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]; rintro ⟨he, rfl⟩; exact hwx (he1_only w hw1 he)
   rw [hpart, hinter, union_empty, himg]; exact (h1 ⟨w, hw1⟩).1 (hdeg1 ⟨w, hw1⟩ hwx)
 .
  have hne_r : w ≠ r := fun h => hr2 (h ▸ hw2)
  refine ⟨fun _ => ?_, fun h2 => absurd (hr_other w hne_r) (by omega)⟩
  have hpart : H.q0 w =
    ((H.k0 C₂).q0 ⟨w, hw2⟩).image Subtype.val ∪ (H.q0 w ∩ H.q2 C₂) := by
   rw [k1]; exact (Finset.sdiff_union_inter _ _).symm
  have himg : (((H.k0 C₂).q0 ⟨w, hw2⟩).image Subtype.val).image col =
    ((H.k0 C₂).q0 ⟨w, hw2⟩).image col2 := by
   ext z; simp only [mem_image]; constructor
   .
    rintro ⟨e, ⟨⟨e', ha, hb⟩, he', rfl⟩, rfl⟩
    have hn1 : ¬((H.ends e').1 ∈ C₁ /\ (H.ends e').2 ∈ C₁) := fun ⟨hc, _⟩ => Finset.disjoint_left.mp hdisj hc ha
    exact ⟨⟨e', ha, hb⟩, he', by simp [col, hn1, ha, hb]⟩
   .
    rintro ⟨⟨e', ha, hb⟩, he', rfl⟩
    have hn1 : ¬((H.ends e').1 ∈ C₁ /\ (H.ends e').2 ∈ C₁) := fun ⟨hc, _⟩ => Finset.disjoint_left.mp hdisj hc ha
    exact ⟨e', ⟨⟨e', ha, hb⟩, he', rfl⟩, by simp [col, hn1, ha, hb]⟩
  by_cases hwx : w = x₂
  .
   subst w
   have hinter : H.q0 x₂ ∩ H.q2 C₂ = {e₂} := by rw [hcut2]; ext e; simp [he2_x2]
   rw [hpart, hinter, image_union, himg, image_singleton, Finset.union_singleton, hcol_e2]
   have hblk := (h2 ⟨x₂, hw2⟩).2 hx2_deg
   rwa [h2_root] at hblk
  .
   have hinter : H.q0 w ∩ H.q2 C₂ = ∅ := by
    rw [hcut2]; ext e; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]; rintro ⟨he, rfl⟩; exact hwx (he2_only w hw2 he)
   rw [hpart, hinter, union_empty, himg]; exact (h2 ⟨w, hw2⟩).1 (hdeg2 ⟨w, hw2⟩ hwx)
def jr (H : MG V E) (u v : V) : Prop :=
 ∀ S : Finset V, (H.q2 S).card ≤ 1 -> (u ∈ S ↔ v ∈ S)
omit [Fintype V] [DecidableEq E] in
lemma q1a (H : MG V E) (u : V) : jr H u u := fun _ _ => Iff.rfl
noncomputable def kr (H : MG V E) (r : V) : Finset V :=
 by classical exact Finset.univ.filter fun v => jr H r v
omit [DecidableEq E] in
lemma mem_rootBlock {H : MG V E} {r v : V} : v ∈ kr H r ↔ jr H r v := by
 classical simp [kr]
omit [DecidableEq E] in
lemma zr (H : MG V E) (r : V) : r ∈ kr H r :=
 mem_rootBlock.mpr (q1a H r)
omit [DecidableEq E] in
lemma z2 {H : MG V E} (hconn : H.IsConnected) (r : V)
  {e : E} (he : e ∈ H.q2 (kr H r)) :
  ∃! S : Finset V, r ∈ S /\ H.q2 S = {e} := by
 set B := kr H r
 have hmem_B : ∀ S : Finset V, (H.q2 S).card ≤ 1 -> r ∈ S -> B ⊆ S := fun S hS hr w hw =>
  (mem_rootBlock.mp hw S hS).mp hr
 have hex : ∃ S : Finset V, r ∈ S /\ H.q2 S = {e} := by
  have hdir : ∀ u v : V, (G_ends : ((H.ends e).1 = u /\ (H.ends e).2 = v) \/ ((H.ends e).1 = v /\ (H.ends e).2 = u)) ->
    u ∈ B -> v ∉ B -> ∃ S : Finset V, r ∈ S /\ H.q2 S = {e} := by
   intro u v huv huB hvB
   have hnot : ¬ jr H r v := fun h => hvB (mem_rootBlock.mpr h)
   unfold jr at hnot; push Not at hnot; obtain ⟨S0, hS0_le, hdiff⟩ := hnot
   have hexS : ∃ S : Finset V, (H.q2 S).card ≤ 1 /\ r ∈ S /\ v ∉ S := by
    rcases hdiff with ⟨hr, hv⟩ | ⟨hr, hv⟩
    . exact ⟨S0, hS0_le, hr, hv⟩
    . exact ⟨S0ᶜ, by rwa [qc], mem_compl.mpr hr, by simp [hv]⟩
   obtain ⟨S, hS_le, hrS, hvS⟩ := hexS
   have huS : u ∈ S := hmem_B S hS_le hrS huB
   have heS : e ∈ H.q2 S := by
    rw [q3]; rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . left; exact ⟨h1.symm ▸ huS, h2.symm ▸ hvS⟩
    . right; exact ⟨h1.symm ▸ hvS, h2.symm ▸ huS⟩
   have hcard1 : (H.q2 S).card = 1 := by
    have hpos : 1 ≤ (H.q2 S).card := Finset.card_pos.mpr ⟨e, heS⟩
    omega
   obtain ⟨e', heq⟩ := card_eq_one.mp hcard1
   have : e = e' := by rw [heq] at heS; exact mem_singleton.mp heS
   exact ⟨S, hrS, this ▸ heq⟩
  rcases (q3 _ _ _).mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . exact hdir (H.ends e).1 (H.ends e).2 (Or.inl ⟨rfl, rfl⟩) h1 h2
  . exact hdir (H.ends e).2 (H.ends e).1 (Or.inr ⟨rfl, rfl⟩) h2 h1
 obtain ⟨S, hrS, hcutS⟩ := hex; refine ⟨S, ⟨hrS, hcutS⟩, fun S' ⟨hrS', hcutS'⟩ => ?_⟩
 have hsub : ∀ A C : Finset V, r ∈ A -> r ∈ C -> H.q2 A = {e} -> H.q2 C = {e} -> A ⊆ C := by
  intro A C hrA hrC hA hC
  by_contra hnsub
  obtain ⟨w, hwA, hwC⟩ := Finset.not_subset.mp hnsub
  have hD_ne : (A \ C).Nonempty := ⟨w, mem_sdiff.mpr ⟨hwA, hwC⟩⟩
  have hDc_ne : (A \ C)ᶜ.Nonempty := ⟨r, mem_compl.mpr (fun h => (mem_sdiff.mp h).2 hrC)⟩
  have hA_le : (H.q2 A).card ≤ 1 := by rw [hA, card_singleton]
  have hC_le : (H.q2 C).card ≤ 1 := by rw [hC, card_singleton]
  have hno_e : e ∉ H.q2 (A \ C) := by
   intro heD
   have hboth : (H.ends e).1 ∉ A \ C /\ (H.ends e).2 ∉ A \ C := by
    rcases (q3 _ _ _).mp he with ⟨h1B, h2B⟩ | ⟨h1B, h2B⟩
    .
     have h1A := hmem_B A hA_le hrA h1B
     have h1C := hmem_B C hC_le hrC h1B
     have h2nA : (H.ends e).2 ∉ A := by
      have heA : e ∈ H.q2 A := by rw [hA]; simp
      rcases (q3 _ _ _).mp heA with ⟨_, hn⟩ | ⟨hn, _⟩; exact hn; exact absurd h1A hn
     exact ⟨fun h => (mem_sdiff.mp h).2 h1C, fun h => h2nA (mem_sdiff.mp h).1⟩
    .
     have h2A := hmem_B A hA_le hrA h2B
     have h2C := hmem_B C hC_le hrC h2B
     have h1nA : (H.ends e).1 ∉ A := by
      have heA : e ∈ H.q2 A := by rw [hA]; simp
      rcases (q3 _ _ _).mp heA with ⟨_, hn⟩ | ⟨hn, _⟩; exact absurd h2A hn; exact hn
     exact ⟨fun h => h1nA (mem_sdiff.mp h).1, fun h => (mem_sdiff.mp h).2 h2C⟩
   rcases (q3 _ _ _).mp heD with ⟨h1, _⟩ | ⟨_, h2⟩
   . exact hboth.1 h1
   . exact hboth.2 h2
  have hempty : H.q2 (A \ C) = ∅ := by
   ext f; simp only [notMem_empty, iff_false]; intro hf
   have hAC : f ∈ H.q2 A \/ f ∈ H.q2 C := by
    rcases (q3 _ _ _).mp hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    .
     obtain ⟨h1A, h1C⟩ := mem_sdiff.mp h1
     by_cases h2A : (H.ends f).2 ∈ A
     . right; exact (q3 _ _ _).mpr (Or.inr ⟨h1C, by by_contra h2C; exact h2 (mem_sdiff.mpr ⟨h2A, h2C⟩)⟩)
     . left; exact (q3 _ _ _).mpr (Or.inl ⟨h1A, h2A⟩)
    .
     obtain ⟨h2A, h2C⟩ := mem_sdiff.mp h2
     by_cases h1A : (H.ends f).1 ∈ A
     . right; exact (q3 _ _ _).mpr (Or.inl ⟨by by_contra h1C; exact h1 (mem_sdiff.mpr ⟨h1A, h1C⟩), h2C⟩)
     . left; exact (q3 _ _ _).mpr (Or.inr ⟨h1A, h2A⟩)
   rcases hAC with hfA | hfC
   . rw [hA, mem_singleton] at hfA; exact hno_e (hfA ▸ hf)
   . rw [hC, mem_singleton] at hfC; exact hno_e (hfC ▸ hf)
  have hge := hconn (A \ C) hD_ne hDc_ne
  rw [hempty, Finset.card_empty] at hge; omega
 exact Finset.Subset.antisymm (hsub S' S hrS' hrS hcutS' hcutS) (hsub S S' hrS hrS' hcutS hcutS')
noncomputable def qb {H : MG V E} (hconn : H.IsConnected) (r : V)
  {e : E} (he : e ∈ H.q2 (kr H r)) : Finset V :=
 Classical.choose (z2 hconn r he).exists
omit [DecidableEq E] in
lemma qz {H : MG V E} (hconn : H.IsConnected) (r : V)
  {e : E} (he : e ∈ H.q2 (kr H r)) :
  r ∈ qb hconn r he /\ H.q2 (qb hconn r he) = {e} :=
 Classical.choose_spec (z2 hconn r he).exists
lemma q10 {H : MG V E} (hconn : H.IsConnected) (r : V)
  {e : E} (he : e ∈ H.q2 (kr H r)) {S : Finset V}
  (hrS : r ∈ S) (hcutS : H.q2 S = {e}) :
  S = qb hconn r he :=
 (z2 hconn r he).unique ⟨hrS, hcutS⟩ (qz hconn r he)
lemma qn {H : MG V E} (hconn : H.IsConnected) (r : V)
  {e : E} (he : e ∈ H.q2 (kr H r)) :
  kr H r ⊆ qb hconn r he := by
 have ⟨hr, hc⟩ := qz hconn r he
 intro w hw; exact (mem_rootBlock.mp hw (qb hconn r he) (by rw [hc, card_singleton])).mp hr
lemma zp {H : MG V E} (hconn : H.IsConnected) (r : V)
  {e₁ e₂ : E} (he₁ : e₁ ∈ H.q2 (kr H r)) (he₂ : e₂ ∈ H.q2 (kr H r))
  (hne : e₁ ≠ e₂) :
  Disjoint (qb hconn r he₁)ᶜ (qb hconn r he₂)ᶜ := by
 set S₁ := qb hconn r he₁
 set S₂ := qb hconn r he₂
 have ⟨hr1, hc1⟩ := qz hconn r he₁
 have ⟨hr2, hc2⟩ := qz hconn r he₂
 have hB1 := qn hconn r he₁
 have hB2 := qn hconn r he₂
 rw [disjoint_iff_inter_eq_empty]
 by_contra hne_T
 set T := S₁ᶜ ∩ S₂ᶜ
 have hT_ne : T.Nonempty := nonempty_iff_ne_empty.mpr hne_T
 have hTc_ne : Tᶜ.Nonempty := ⟨r, mem_compl.mpr (fun h => mem_compl.mp (mem_inter.mp h).1 hr1)⟩
 have hnot_e1 : e₁ ∉ H.q2 T := by
  intro h1T
  have hnot_in : (H.ends e₁).1 ∉ T /\ (H.ends e₁).2 ∉ T := by
   rcases (q3 _ _ _).mp he₁ with ⟨h1B, _⟩ | ⟨_, h2B⟩
   .
    refine ⟨fun h => mem_compl.mp (mem_inter.mp h).1 (hB1 h1B), fun h => ?_⟩
    have h2nS2 : (H.ends e₁).2 ∉ S₂ := mem_compl.mp (mem_inter.mp h).2
    have : e₁ ∈ H.q2 S₂ := (q3 _ _ _).mpr (Or.inl ⟨hB2 h1B, h2nS2⟩)
    rw [hc2, mem_singleton] at this; exact hne this
   .
    refine ⟨fun h => ?_, fun h => mem_compl.mp (mem_inter.mp h).1 (hB1 h2B)⟩
    have h1nS2 : (H.ends e₁).1 ∉ S₂ := mem_compl.mp (mem_inter.mp h).2
    have : e₁ ∈ H.q2 S₂ := (q3 _ _ _).mpr (Or.inr ⟨h1nS2, hB2 h2B⟩)
    rw [hc2, mem_singleton] at this; exact hne this
  rcases (q3 _ _ _).mp h1T with ⟨ha, _⟩ | ⟨_, hb⟩; exact hnot_in.1 ha; exact hnot_in.2 hb
 have hnot_e2 : e₂ ∉ H.q2 T := by
  intro h2T
  have hnot_in : (H.ends e₂).1 ∉ T /\ (H.ends e₂).2 ∉ T := by
   rcases (q3 _ _ _).mp he₂ with ⟨h1B, _⟩ | ⟨_, h2B⟩
   .
    refine ⟨fun h => mem_compl.mp (mem_inter.mp h).2 (hB2 h1B), fun h => ?_⟩
    have h2nS1 : (H.ends e₂).2 ∉ S₁ := mem_compl.mp (mem_inter.mp h).1
    have : e₂ ∈ H.q2 S₁ := (q3 _ _ _).mpr (Or.inl ⟨hB1 h1B, h2nS1⟩)
    rw [hc1, mem_singleton] at this; exact hne this.symm
   .
    refine ⟨fun h => ?_, fun h => mem_compl.mp (mem_inter.mp h).2 (hB2 h2B)⟩
    have h1nS1 : (H.ends e₂).1 ∉ S₁ := mem_compl.mp (mem_inter.mp h).1
    have : e₂ ∈ H.q2 S₁ := (q3 _ _ _).mpr (Or.inr ⟨h1nS1, hB1 h2B⟩)
    rw [hc1, mem_singleton] at this; exact hne this.symm
  rcases (q3 _ _ _).mp h2T with ⟨ha, _⟩ | ⟨_, hb⟩; exact hnot_in.1 ha; exact hnot_in.2 hb
 have hempty : H.q2 T = ∅ := by
  ext f; simp only [notMem_empty, iff_false]; intro hf
  have h12 : f ∈ H.q2 S₁ \/ f ∈ H.q2 S₂ := by
   rcases (q3 _ _ _).mp hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
   .
    obtain ⟨h1a, h1b⟩ := mem_inter.mp h1
    rw [mem_compl] at h1a h1b
    by_cases h2a : (H.ends f).2 ∈ S₁
    . left; exact (q3 _ _ _).mpr (Or.inr ⟨h1a, h2a⟩)
    .
     right; refine (q3 _ _ _).mpr (Or.inr ⟨h1b, ?_⟩)
     by_contra h2b; exact h2 (mem_inter.mpr ⟨mem_compl.mpr h2a, mem_compl.mpr h2b⟩)
   .
    obtain ⟨h2a, h2b⟩ := mem_inter.mp h2
    rw [mem_compl] at h2a h2b
    by_cases h1a : (H.ends f).1 ∈ S₁
    . left; exact (q3 _ _ _).mpr (Or.inl ⟨h1a, h2a⟩)
    .
     right; refine (q3 _ _ _).mpr (Or.inl ⟨?_, h2b⟩)
     by_contra h1b; exact h1 (mem_inter.mpr ⟨mem_compl.mpr h1a, mem_compl.mpr h1b⟩)
  rcases h12 with hf1 | hf2
  . rw [hc1, mem_singleton] at hf1; exact hnot_e1 (hf1 ▸ hf)
  . rw [hc2, mem_singleton] at hf2; exact hnot_e2 (hf2 ▸ hf)
 have hge := hconn T hT_ne hTc_ne
 rw [hempty, Finset.card_empty] at hge; omega
lemma zx {H : MG V E} (hconn : H.IsConnected) (r : V)
  {w : V} (hw : w ∉ kr H r) :
  ∃ (e : E) (he : e ∈ H.q2 (kr H r)), w ∈ (qb hconn r he)ᶜ := by
 have hex0 : ∃ S : Finset V, r ∈ S /\ w ∉ S /\ (H.q2 S).card = 1 := by
  have hnot : ¬ jr H r w := fun h => hw (mem_rootBlock.mpr h)
  unfold jr at hnot; push Not at hnot; obtain ⟨S0, hle, hdiff⟩ := hnot; rcases hdiff with ⟨hr, hnw⟩ | ⟨hr, hw0⟩
  .
   have hge := hconn S0 ⟨r, hr⟩ ⟨w, mem_compl.mpr hnw⟩
   exact ⟨S0, hr, hnw, by omega⟩
  .
   have hge := hconn S0ᶜ ⟨r, mem_compl.mpr hr⟩ ⟨w, by simp [hw0]⟩
   rw [qc] at hge; exact ⟨S0ᶜ, mem_compl.mpr hr, by simp [hw0], by rw [qc]; omega⟩
 let P : ℕ -> Prop := fun k => ∃ S : Finset V, S.card = k /\ r ∈ S /\ w ∉ S /\ (H.q2 S).card = 1
 have hP_ex : ∃ k, P k := let ⟨S, h1, h2, h3⟩ := hex0; ⟨S.card, S, rfl, h1, h2, h3⟩
 classical
 let kmin := Nat.find hP_ex
 obtain ⟨Sstar, hkmin, hrS, hwS, hcard1⟩ := Nat.find_spec hP_ex; obtain ⟨estar, hestar_eq⟩ := card_eq_one.mp hcard1
 have hestar_cut : estar ∈ H.q2 Sstar := by rw [hestar_eq]; simp
 have huv_ex : ∃ u v : V, u ∈ Sstar /\ v ∉ Sstar /\
   (((H.ends estar).1 = u /\ (H.ends estar).2 = v) \/ ((H.ends estar).1 = v /\ (H.ends estar).2 = u)) := by
  rcases (q3 _ _ _).mp hestar_cut with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . exact ⟨(H.ends estar).1, (H.ends estar).2, h1, h2, Or.inl ⟨rfl, rfl⟩⟩
  . exact ⟨(H.ends estar).2, (H.ends estar).1, h2, h1, Or.inr ⟨rfl, rfl⟩⟩
 obtain ⟨u, v, huS, hvS, huv⟩ := huv_ex
 have huB : u ∈ kr H r := by
  by_contra hunB
  have hnot : ¬ jr H r u := fun h => hunB (mem_rootBlock.mpr h)
  unfold jr at hnot; push Not at hnot; obtain ⟨S0, hle0, hdiff0⟩ := hnot
  have hexS' : ∃ S' : Finset V, r ∈ S' /\ u ∉ S' /\ (H.q2 S').card = 1 := by
   rcases hdiff0 with ⟨hr, hnu⟩ | ⟨hr, hu0⟩
   .
    have hge := hconn S0 ⟨r, hr⟩ ⟨u, mem_compl.mpr hnu⟩
    exact ⟨S0, hr, hnu, by omega⟩
   .
    have hge := hconn S0ᶜ ⟨r, mem_compl.mpr hr⟩ ⟨u, by simp [hu0]⟩
    rw [qc] at hge; exact ⟨S0ᶜ, mem_compl.mpr hr, by simp [hu0], by rw [qc]; omega⟩
  obtain ⟨S', hrS', huS', hcard1'⟩ := hexS'; obtain ⟨e', he'_eq⟩ := card_eq_one.mp hcard1'
  set I := Sstar ∩ S'
  have hrI : r ∈ I := mem_inter.mpr ⟨hrS, hrS'⟩
  have hwI : w ∉ I := fun h => hwS (mem_inter.mp h).1
  have hI_lt : I.card < Sstar.card := card_lt_card
   (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq => huS' (mem_inter.mp (heq ▸ huS)).2⟩)
  have hno_estar : estar ∉ H.q2 I := by
   intro hI
   have h12 : (H.ends estar).1 ∉ I /\ (H.ends estar).2 ∉ I := by
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . exact ⟨fun h => huS' (h1 ▸ (mem_inter.mp h).2), fun h => hvS (h2 ▸ (mem_inter.mp h).1)⟩
    . exact ⟨fun h => hvS (h1 ▸ (mem_inter.mp h).1), fun h => huS' (h2 ▸ (mem_inter.mp h).2)⟩
   rcases (q3 _ _ _).mp hI with ⟨ha, _⟩ | ⟨_, hb⟩; exact h12.1 ha; exact h12.2 hb
  have hsub_e' : H.q2 I ⊆ {e'} := by
   intro f hf
   have hf_in : f ∈ H.q2 Sstar \/ f ∈ H.q2 S' := by
    rcases (q3 _ _ _).mp hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    .
     obtain ⟨h1a, h1b⟩ := mem_inter.mp h1
     by_cases h2a : (H.ends f).2 ∈ Sstar
     . right; exact (q3 _ _ _).mpr (Or.inl ⟨h1b, fun h2b => h2 (mem_inter.mpr ⟨h2a, h2b⟩)⟩)
     . left; exact (q3 _ _ _).mpr (Or.inl ⟨h1a, h2a⟩)
    .
     obtain ⟨h2a, h2b⟩ := mem_inter.mp h2
     by_cases h1a : (H.ends f).1 ∈ Sstar
     . right; exact (q3 _ _ _).mpr (Or.inr ⟨fun h1b => h1 (mem_inter.mpr ⟨h1a, h1b⟩), h2b⟩)
     . left; exact (q3 _ _ _).mpr (Or.inr ⟨h1a, h2a⟩)
   rcases hf_in with hfs | hfs'
   . rw [hestar_eq, mem_singleton] at hfs; exact False.elim (hno_estar (hfs ▸ hf))
   . rwa [he'_eq] at hfs'
  have hge := hconn I ⟨r, hrI⟩ ⟨w, mem_compl.mpr hwI⟩
  have hle : (H.q2 I).card ≤ 1 := (card_le_card hsub_e').trans (by simp)
  exact Nat.find_min hP_ex (hkmin ▸ hI_lt) ⟨I, rfl, hrI, hwI, by omega⟩
 have hvB : v ∉ kr H r := fun hv =>
  hvS ((mem_rootBlock.mp hv Sstar (by rw [hcard1])).mp hrS)
 have hestar_B : estar ∈ H.q2 (kr H r) := by
  rw [q3]; rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . left; exact ⟨h1.symm ▸ huB, h2.symm ▸ hvB⟩
  . right; exact ⟨h1.symm ▸ hvB, h2.symm ▸ huB⟩
 have hSstar_eq : Sstar = qb hconn r hestar_B :=
  q10 hconn r hestar_B hrS hestar_eq
 exact ⟨estar, hestar_B, mem_compl.mpr (hSstar_eq ▸ hwS)⟩
lemma jx {H : MG V E} (hconn : H.IsConnected) (r : V) :
  (H.k0 (kr H r)).q7 := by
 set B := kr H r
 intro A hA hAc
 suffices hmain : ∀ A' : Finset {w : V // w ∈ B}, ⟨r, zr H r⟩ ∈ A' -> A'ᶜ.Nonempty ->
   2 ≤ ((H.k0 B).q2 A').card by
  by_cases hrA : ⟨r, zr H r⟩ ∈ A
  . exact hmain A hrA hAc
  .
   rw [<- qc]
   exact hmain Aᶜ (mem_compl.mpr hrA) (by simpa using hA)
 intro A' hrA' hA'c; obtain ⟨⟨b, hbB⟩, hbA'⟩ := hA'c; rw [mem_compl] at hbA'
 let A0 : Finset V := A'.image Subtype.val
 have hmem_A0 : ∀ w : {w : V // w ∈ B}, w.1 ∈ A0 ↔ w ∈ A' := fun w => by
  simp only [A0, mem_image]; constructor
  . rintro ⟨y, hy, hyw⟩; exact Subtype.ext hyw ▸ hy
  . intro hw; exact ⟨w, hw, rfl⟩
 classical
 let U : Finset V :=
  A0 ∪ ((H.q2 B).attach.filter fun e =>
   ((H.ends e.1).1 ∈ B /\ (H.ends e.1).1 ∈ A0) \/ ((H.ends e.1).2 ∈ B /\ (H.ends e.1).2 ∈ A0)).biUnion
    (fun e => (qb hconn r e.2)ᶜ)
 have hmem_U_B : ∀ w : {w : V // w ∈ B}, w.1 ∈ U ↔ w ∈ A' := fun w => by
  simp only [U, mem_union, mem_biUnion, mem_filter, mem_attach, true_and]; constructor
  .
   rintro (h | ⟨e, _, hw_out⟩)
   . exact (hmem_A0 w).mp h
   . exact False.elim (mem_compl.mp hw_out (qn hconn r e.2 w.2))
  . intro hw; exact Or.inl ((hmem_A0 w).mpr hw)
 have hrU : r ∈ U := (hmem_U_B ⟨r, zr H r⟩).mpr hrA'
 have hbU : b ∉ U := fun h => hbA' ((hmem_U_B ⟨b, hbB⟩).mp h)
 have hcut_in_B : ∀ e ∈ H.q2 U, (H.ends e).1 ∈ B /\ (H.ends e).2 ∈ B := by
  intro e heU
  by_contra hnot
  have hU_out : ∀ (f : E) (hf : f ∈ H.q2 B) (w : V), w ∈ (qb hconn r hf)ᶜ ->
    (w ∈ U ↔ ((H.ends f).1 ∈ B /\ (H.ends f).1 ∈ A0) \/ ((H.ends f).2 ∈ B /\ (H.ends f).2 ∈ A0)) := by
   intro f hf w hw
   have hwB : w ∉ B := fun h => mem_compl.mp hw (qn hconn r hf h)
   have hwA0 : w ∉ A0 := fun h => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp h; exact hwB x.2
   simp only [U, mem_union, hwA0, false_or, mem_biUnion, mem_filter, mem_attach, true_and]; constructor
   .
    rintro ⟨g, hgP, hwg⟩
    by_cases hfg : g.1 = f
    . subst hfg; exact hgP
    . exfalso; exact Finset.disjoint_left.mp (zp hconn r g.2 hf hfg) hwg hw
   . intro hfP; exact ⟨⟨f, hf⟩, hfP, hw⟩
  by_cases heB : e ∈ H.q2 B
  .
   rcases (q3 _ _ _).mp heB with ⟨h1B, h2B⟩ | ⟨h1B, h2B⟩
   .
    have h2out : (H.ends e).2 ∈ (qb hconn r heB)ᶜ := by
     have ⟨_, hce⟩ := qz hconn r heB
     have h1S := qn hconn r heB h1B
     have heS : e ∈ H.q2 (qb hconn r heB) := by rw [hce]; simp
     rcases (q3 _ _ _).mp heS with ⟨_, hn⟩ | ⟨hn, _⟩
     . exact mem_compl.mpr hn
     . exact absurd h1S hn
    have h1U : (H.ends e).1 ∈ U ↔ (H.ends e).1 ∈ A0 := by
     rw [hmem_U_B ⟨(H.ends e).1, h1B⟩, <- hmem_A0 ⟨(H.ends e).1, h1B⟩]
    have h2U : (H.ends e).2 ∈ U ↔ (H.ends e).1 ∈ A0 := by
     rw [hU_out e heB _ h2out]; simp [h1B, h2B]
    rcases (q3 _ _ _).mp heU with ⟨ha, hb⟩ | ⟨ha, hb⟩
    . exact hb (h2U.mpr (h1U.mp ha))
    . exact ha (h1U.mpr (h2U.mp hb))
   .
    have h1out : (H.ends e).1 ∈ (qb hconn r heB)ᶜ := by
     have ⟨_, hce⟩ := qz hconn r heB
     have h2S := qn hconn r heB h2B
     have heS : e ∈ H.q2 (qb hconn r heB) := by rw [hce]; simp
     rcases (q3 _ _ _).mp heS with ⟨_, hn⟩ | ⟨hn, _⟩
     . exact absurd h2S hn
     . exact mem_compl.mpr hn
    have h2U : (H.ends e).2 ∈ U ↔ (H.ends e).2 ∈ A0 := by
     rw [hmem_U_B ⟨(H.ends e).2, h2B⟩, <- hmem_A0 ⟨(H.ends e).2, h2B⟩]
    have h1U : (H.ends e).1 ∈ U ↔ (H.ends e).2 ∈ A0 := by
     rw [hU_out e heB _ h1out]; simp [h1B, h2B]
    rcases (q3 _ _ _).mp heU with ⟨ha, hb⟩ | ⟨ha, hb⟩
    . exact hb (h2U.mpr (h1U.mp ha))
    . exact ha (h1U.mpr (h2U.mp hb))
  .
   have h1nB : (H.ends e).1 ∉ B := by
    intro h1B; apply hnot; refine ⟨h1B, ?_⟩
    by_contra h2B; exact heB ((q3 _ _ _).mpr (Or.inl ⟨h1B, h2B⟩))
   obtain ⟨f, hfB, h1out⟩ := zx hconn r h1nB
   have hne_ef : e ≠ f := fun h => heB (h ▸ hfB)
   have h2out : (H.ends e).2 ∈ (qb hconn r hfB)ᶜ := by
    by_contra h2n
    have h2S : (H.ends e).2 ∈ qb hconn r hfB := by simpa using h2n
    have heS : e ∈ H.q2 (qb hconn r hfB) :=
     (q3 _ _ _).mpr (Or.inr ⟨mem_compl.mp h1out, h2S⟩)
    rw [(qz hconn r hfB).2, mem_singleton] at heS; exact hne_ef heS
   have h12_eq : ((H.ends e).1 ∈ U) ↔ ((H.ends e).2 ∈ U) := by
    rw [hU_out f hfB _ h1out, hU_out f hfB _ h2out]
   rcases (q3 _ _ _).mp heU with ⟨ha, hb⟩ | ⟨ha, hb⟩
   . exact hb (h12_eq.mp ha)
   . exact ha (h12_eq.mpr hb)
 have hsub : H.q2 U ⊆ ((H.k0 B).q2 A').image Subtype.val := by
  intro e heU
  have h12B := hcut_in_B e heU
  refine mem_image.mpr ⟨⟨e, h12B⟩, (q3 _ _ _).mpr ?_, rfl⟩; rcases (q3 _ _ _).mp heU with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . left; exact ⟨(hmem_U_B ⟨(H.ends e).1, h12B.1⟩).mp h1, fun hm => h2 ((hmem_U_B ⟨(H.ends e).2, h12B.2⟩).mpr hm)⟩
  . right; exact ⟨fun hm => h1 ((hmem_U_B ⟨(H.ends e).1, h12B.1⟩).mpr hm), (hmem_U_B ⟨(H.ends e).2, h12B.2⟩).mp h2⟩
 have hge2 : 2 ≤ (H.q2 U).card := by
  by_contra hlt
  have hle1 : (H.q2 U).card ≤ 1 := by omega
  exact hbU ((mem_rootBlock.mp hbB U hle1).mp hrU)
 calc 2 ≤ (H.q2 U).card := hge2
  _ ≤ (((H.k0 B).q2 A').image Subtype.val).card := card_le_card hsub
  _ ≤ ((H.k0 B).q2 A').card := card_image_le
theorem z5
  (hBlockOracle : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (B : MG W F), B.IsSimple -> B.q7 -> B.kd ->
   ∃ (col : F -> Fin 13) (hcol : W -> Fin 13), B.qf col hcol) :
  ∀ (n : ℕ) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (H : MG V E) (r : V),
   Fintype.card V = n -> H.zl r -> ∀ c_target : Fin 13,
   ∃ (col : E -> Fin 13) (hcol : V -> Fin 13), H.qf col hcol /\ hcol r = c_target := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro V E _ _ _ _ H r hcard ⟨hsimp, hconn, hr2, hoth3⟩ c_target
  classical
  set B := kr H r
  have hrB : r ∈ B := zr H r
  by_cases hB1 : B.card = 1
  ·
   have hB_eq : B = {r} := eq_singleton_iff_unique_mem.mpr
    ⟨hrB, fun w hw => by
     obtain ⟨a, ha⟩ := card_eq_one.mp hB1
     have hr_a : r = a := mem_singleton.mp (ha ▸ hrB)
     have hw_a : w = a := mem_singleton.mp (ha ▸ hw)
     exact hw_a.trans hr_a.symm⟩
   obtain ⟨e₁, e₂, he12, hinc_r⟩ := card_eq_two.mp hr2
   have hcut_B : H.q2 B = {e₁, e₂} := by rw [hB_eq, zd, hinc_r]
   have he1_B : e₁ ∈ H.q2 B := by rw [hcut_B]; simp
   have he2_B : e₂ ∈ H.q2 B := by rw [hcut_B]; simp
   set C₁ := (qb hconn r he1_B)ᶜ
   set C₂ := (qb hconn r he2_B)ᶜ
   have hdisj : Disjoint C₁ C₂ := zp hconn r he1_B he2_B he12
   have hr1 : r ∉ C₁ := by simp [C₁, (qz hconn r he1_B).1]
   have hr2' : r ∉ C₂ := by simp [C₂, (qz hconn r he2_B).1]
   have hcut1 : H.q2 C₁ = {e₁} := by rw [qc]; exact (qz hconn r he1_B).2
   have hcut2 : H.q2 C₂ = {e₂} := by rw [qc]; exact (qz hconn r he2_B).2
   have hcover : ∀ w : V, w = r \/ w ∈ C₁ \/ w ∈ C₂ := fun w => by
    by_cases hwr : w = r
    . exact Or.inl hwr
    .
     have hwB : w ∉ B := by rw [hB_eq]; simp [hwr]
     obtain ⟨e, heB, hwe⟩ := zx hconn r hwB; rw [hcut_B] at heB; rcases (by simpa using heB : e = e₁ \/ e = e₂) with rfl | rfl
     . exact Or.inr (Or.inl hwe)
     . exact Or.inr (Or.inr hwe)
   have he1_r : e₁ ∈ H.q0 r := by rw [hinc_r]; simp
   have he2_r : e₂ ∈ H.q0 r := by rw [hinc_r]; simp
   set x₁ := H.qs e₁ r
   set x₂ := H.qs e₂ r
   have hx1_sp := qt he1_r
   have hx2_sp := qt he2_r
   have hx1_C1 : x₁ ∈ C₁ := by
    have he1S : e₁ ∈ H.q2 C₁ := by rw [hcut1]; simp
    dsimp only [x₁]; rcases Sym2.eq_iff.mp hx1_sp.2.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
     rcases (q3 _ _ _).mp he1S with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . rw [ha] at h1; exact absurd h1 hr1
    . rwa [<- hb]
    . rwa [<- ha]
    . rw [hb] at h2; exact absurd h2 hr1
   have hx2_C2 : x₂ ∈ C₂ := by
    have he2S : e₂ ∈ H.q2 C₂ := by rw [hcut2]; simp
    dsimp only [x₂]; rcases Sym2.eq_iff.mp hx2_sp.2.2.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
     rcases (q3 _ _ _).mp he2S with ⟨h1, h2⟩ | ⟨h1, h2⟩
    . rw [ha] at h1; exact absurd h1 hr2'
    . rwa [<- hb]
    . rwa [<- ha]
    . rw [hb] at h2; exact absurd h2 hr2'
   have hEnd1 : (H.k0 C₁).zl ⟨x₁, hx1_C1⟩ :=
    kh hsimp hconn hcut1 hx1_C1 hx1_sp.1 (fun w hw => hoth3 w (fun h => hr1 (h ▸ hw)))
   have hEnd2 : (H.k0 C₂).zl ⟨x₂, hx2_C2⟩ :=
    kh hsimp hconn hcut2 hx2_C2 hx2_sp.1 (fun w hw => hoth3 w (fun h => hr2' (h ▸ hw)))
   have hlt1 : Fintype.card {w : V // w ∈ C₁} < n := hcard ▸ j3 ⟨r, mem_compl.mpr hr1⟩
   have hlt2 : Fintype.card {w : V // w ∈ C₂} < n := hcard ▸ j3 ⟨r, mem_compl.mpr hr2'⟩
   obtain ⟨col1, hcol1, hv1, hr1_c⟩ := ih _ hlt1 (H.k0 C₁) ⟨x₁, hx1_C1⟩ rfl hEnd1 (c_target + 1); obtain ⟨col2, hcol2, hv2, hr2_c⟩ := ih _ hlt2 (H.k0 C₂) ⟨x₂, hx2_C2⟩ rfl hEnd2 (c_target + 4)
   exact zy he12 hinc_r hdisj hr1 hr2' hcover hcut1 hcut2
    hx1_C1 hx2_C2 hx1_sp.1 hx2_sp.1
    (fun w hne => hEnd1.2.2.2 w (fun h => hne (congrArg Subtype.val h)))
    (fun w hne => hEnd2.2.2.2 w (fun h => hne (congrArg Subtype.val h)))
    hEnd1.2.2.1 hEnd2.2.2.1 hoth3 c_target hv1 hr1_c hv2 hr2_c
  ·
   have hB_ge2 : 2 ≤ B.card := by
    have hpos : 1 ≤ B.card := Finset.card_pos.mpr ⟨r, hrB⟩; omega
   have hB_2ec : (H.k0 B).q7 := jx hconn r
   have hB_simp : (H.k0 B).IsSimple := je hsimp B
   have hB_deg_ge2 : ∀ w : {w : V // w ∈ B}, 2 ≤ ((H.k0 B).q0 w).card := by
    intro w
    have hwc : ({w} : Finset {w : V // w ∈ B})ᶜ.Nonempty := by
     obtain ⟨a, haB, b, hbB, hab⟩ := one_lt_card.mp (by omega : 1 < B.card)
     by_cases hwa : a = w.1
     . exact ⟨⟨b, hbB⟩, by simp [Subtype.ext_iff, hwa ▸ hab.symm]⟩
     . exact ⟨⟨a, haB⟩, by simp [Subtype.ext_iff, hwa]⟩
    have hge := hB_2ec {w} ⟨w, by simp⟩ hwc
    rwa [zd] at hge
   have hB_subcubic : (H.k0 B).kd := by
    intro w
    have hge := hB_deg_ge2 w
    have hle := qy H B w
    by_cases hwr : w.1 = r
    . rw [hwr, hr2] at hle; left; omega
    . rw [hoth3 w.1 hwr] at hle; omega
   have hrB_deg2 : ((H.k0 B).q0 ⟨r, hrB⟩).card = 2 := by
    have hge := hB_deg_ge2 ⟨r, hrB⟩
    have hle := qy H B ⟨r, hrB⟩
    dsimp only at hle; rw [hr2] at hle; omega
   have hr_no_bridge : H.q0 r ∩ H.q2 B = ∅ := by
    have hadd := qy H B ⟨r, hrB⟩
    dsimp only at hadd; rw [hrB_deg2, hr2] at hadd; exact card_eq_zero.mp (by omega)
   obtain ⟨colB0, hcolB0, hB_valid0⟩ := hBlockOracle (H.k0 B) hB_simp hB_2ec hB_subcubic
   have hsub_add : ∀ a c : Fin 13, a + (c - a) = c := by decide
   let tB : Fin 13 := c_target - hcolB0 ⟨r, hrB⟩
   have hB_valid := hB_valid0.translate tB
   let colB := fun e => colB0 e + tB
   let hcolB := fun w => hcolB0 w + tB
   have hcolB_r : hcolB ⟨r, hrB⟩ = c_target := hsub_add _ _
   have hbridge_info : ∀ e : {e : E // e ∈ H.q2 B},
     ∃ (u : {w : V // w ∈ B}) (x : {w : V // w ∈ (qb hconn r e.2)ᶜ}),
      e.1 ∈ H.q0 u.1 /\ e.1 ∈ H.q0 x.1 /\
      (H.k0 (qb hconn r e.2)ᶜ).zl x /\
      ∃ (colC : {f : E // (H.ends f).1 ∈ (qb hconn r e.2)ᶜ /\ (H.ends f).2 ∈ (qb hconn r e.2)ᶜ} -> Fin 13)
       (hcolC : {w : V // w ∈ (qb hconn r e.2)ᶜ} -> Fin 13),
       (H.k0 (qb hconn r e.2)ᶜ).qf colC hcolC /\
       hcolC x = hcolB u := by
    intro ⟨e, heB⟩
    set Ce := (qb hconn r heB)ᶜ
    have hrCe : r ∉ Ce := by simp [Ce, (qz hconn r heB).1]
    have hcutCe : H.q2 Ce = {e} := by rw [qc]; exact (qz hconn r heB).2
    have heCe : e ∈ H.q2 Ce := by rw [hcutCe]; simp
    have hux : ∃ (u : {w : V // w ∈ B}) (x : {w : V // w ∈ Ce}), e ∈ H.q0 u.1 /\ e ∈ H.q0 x.1 := by
     rcases (q3 _ _ _).mp heB with ⟨h1B, _⟩ | ⟨_, h2B⟩
     .
      have h1nCe : (H.ends e).1 ∉ Ce := by simp [Ce, qn hconn r heB h1B]
      have h2Ce : (H.ends e).2 ∈ Ce := by
       rcases (q3 _ _ _).mp heCe with ⟨ha, _⟩ | ⟨_, hb⟩; exact absurd ha h1nCe; exact hb
      exact ⟨⟨(H.ends e).1, h1B⟩, ⟨(H.ends e).2, h2Ce⟩,
       (q1 _ _ _).mpr (Or.inl rfl), (q1 _ _ _).mpr (Or.inr rfl)⟩
     .
      have h2nCe : (H.ends e).2 ∉ Ce := by simp [Ce, qn hconn r heB h2B]
      have h1Ce : (H.ends e).1 ∈ Ce := by
       rcases (q3 _ _ _).mp heCe with ⟨ha, _⟩ | ⟨_, hb⟩; exact ha; exact absurd hb h2nCe
      exact ⟨⟨(H.ends e).2, h2B⟩, ⟨(H.ends e).1, h1Ce⟩,
       (q1 _ _ _).mpr (Or.inr rfl), (q1 _ _ _).mpr (Or.inl rfl)⟩
    obtain ⟨u, x, heu, hex⟩ := hux
    have hEndCe : (H.k0 Ce).zl x :=
     kh hsimp hconn hcutCe x.2 hex (fun w hw => hoth3 w (fun h => hrCe (h ▸ hw)))
    have hltCe : Fintype.card {w : V // w ∈ Ce} < n := hcard ▸ j3 ⟨r, mem_compl.mpr hrCe⟩
    obtain ⟨colC, hcolC, hCv, hCr⟩ := ih _ hltCe (H.k0 Ce) x rfl hEndCe (hcolB u); exact ⟨u, x, heu, hex, hEndCe, colC, hcolC, hCv, hCr⟩
   choose uB xC heuB hexC hEndC colC hcolC hCv hCr using hbridge_info
   have huB_unique : ∀ (e : {e : E // e ∈ H.q2 B}) (w : V), w ∈ B -> e.1 ∈ H.q0 w -> w = (uB e).1 := by
    intro e w hw hew; rcases (q3 _ _ _).mp e.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    .
     rcases (q1 _ _ _).mp (heuB e) with ha | ha
     . rcases (q1 _ _ _).mp hew with hb | hb; exact hb.symm.trans ha; exact False.elim (h2 (hb ▸ hw))
     . exact False.elim (h2 (ha ▸ (uB e).2))
    .
     rcases (q1 _ _ _).mp (heuB e) with ha | ha
     . exact False.elim (h1 (ha ▸ (uB e).2))
     . rcases (q1 _ _ _).mp hew with hb | hb; exact False.elim (h1 (hb ▸ hw)); exact hb.symm.trans ha
   have hxC_unique : ∀ (e : {e : E // e ∈ H.q2 B}) (w : V),
     w ∈ (qb hconn r e.2)ᶜ -> e.1 ∈ H.q0 w -> w = (xC e).1 := by
    intro e w hw hew
    have heCe : e.1 ∈ H.q2 (qb hconn r e.2)ᶜ := by
     rw [qc, (qz hconn r e.2).2]; simp
    rcases (q3 _ _ _).mp heCe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    .
     rcases (q1 _ _ _).mp (hexC e) with ha | ha
     . rcases (q1 _ _ _).mp hew with hb | hb; exact hb.symm.trans ha; exact False.elim (h2 (hb ▸ hw))
     . exact False.elim (h2 (ha ▸ (xC e).2))
    .
     rcases (q1 _ _ _).mp (hexC e) with ha | ha
     . exact False.elim (h1 (ha ▸ (xC e).2))
     . rcases (q1 _ _ _).mp hew with hb | hb; exact False.elim (h1 (hb ▸ hw)); exact hb.symm.trans ha
   let col : E -> Fin 13 := fun f =>
    if hB : (H.ends f).1 ∈ B /\ (H.ends f).2 ∈ B then colB ⟨f, hB⟩
    else if hbr : f ∈ H.q2 B then hcolB (uB ⟨f, hbr⟩)
    else if hexC : ∃ e : {e : E // e ∈ H.q2 B},
      (H.ends f).1 ∈ (qb hconn r e.2)ᶜ /\ (H.ends f).2 ∈ (qb hconn r e.2)ᶜ then
     let e := Classical.choose hexC
     colC e ⟨f, Classical.choose_spec hexC⟩
    else 0
   have hcol_inB : ∀ (f : E) (h12 : (H.ends f).1 ∈ B /\ (H.ends f).2 ∈ B), col f = colB ⟨f, h12⟩ :=
    fun f h12 => by simp [col, h12]
   have hcol_br : ∀ (f : E) (hbr : f ∈ H.q2 B), col f = hcolB (uB ⟨f, hbr⟩) := fun f hbr => by
    have hnB : ¬((H.ends f).1 ∈ B /\ (H.ends f).2 ∈ B) := fun ⟨ha, hb⟩ => by
     rcases (q3 _ _ _).mp hbr with ⟨_, hn⟩ | ⟨hn, _⟩; exact hn hb; exact hn ha
    simp [col, hnB, hbr]
   have hcol_inC : ∀ (e : {e : E // e ∈ H.q2 B}) (f : E)
     (h12 : (H.ends f).1 ∈ (qb hconn r e.2)ᶜ /\ (H.ends f).2 ∈ (qb hconn r e.2)ᶜ),
     col f = colC e ⟨f, h12⟩ := by
    intro e f h12
    have h1nB : (H.ends f).1 ∉ B := fun h =>
     mem_compl.mp h12.1 (qn hconn r e.2 h)
    have h2nB : (H.ends f).2 ∉ B := fun h =>
     mem_compl.mp h12.2 (qn hconn r e.2 h)
    have hnB : ¬((H.ends f).1 ∈ B /\ (H.ends f).2 ∈ B) := fun h => h1nB h.1
    have hnbr : f ∉ H.q2 B := fun h => by
     rcases (q3 _ _ _).mp h with ⟨ha, _⟩ | ⟨_, hb⟩; exact h1nB ha; exact h2nB hb
    have hex : ∃ e' : {e : E // e ∈ H.q2 B},
      (H.ends f).1 ∈ (qb hconn r e'.2)ᶜ /\ (H.ends f).2 ∈ (qb hconn r e'.2)ᶜ := ⟨e, h12⟩
    dsimp only [col]; rw [dif_neg hnB, dif_neg hnbr, dif_pos hex]
    have heq : Classical.choose hex = e := by
     by_contra hne
     have hne' : (Classical.choose hex).1 ≠ e.1 := fun h => hne (Subtype.ext h)
     exact Finset.disjoint_left.mp (zp hconn r (Classical.choose hex).2 e.2 hne')
      (Classical.choose_spec hex).1 h12.1
    have hcolC_congr : ∀ (e₁ e₂ : {e : E // e ∈ H.q2 B})
      (h1 : (H.ends f).1 ∈ (qb hconn r e₁.2)ᶜ /\ (H.ends f).2 ∈ (qb hconn r e₁.2)ᶜ)
      (h2 : (H.ends f).1 ∈ (qb hconn r e₂.2)ᶜ /\ (H.ends f).2 ∈ (qb hconn r e₂.2)ᶜ),
      e₁ = e₂ -> colC e₁ ⟨f, h1⟩ = colC e₂ ⟨f, h2⟩ := by
     rintro e₁ _ h1 h2 rfl; rfl
    exact hcolC_congr _ _ _ _ heq
   refine ⟨col, fun _ => c_target, fun w => ?_, rfl⟩
   by_cases hwB : w ∈ B
   .
    have hpart : H.q0 w =
      ((H.k0 B).q0 ⟨w, hwB⟩).image Subtype.val ∪ (H.q0 w ∩ H.q2 B) := by
     rw [k1]; exact (Finset.sdiff_union_inter _ _).symm
    have himgB : (((H.k0 B).q0 ⟨w, hwB⟩).image Subtype.val).image col =
      ((H.k0 B).q0 ⟨w, hwB⟩).image colB := by
     ext z; simp only [mem_image]; constructor
     . rintro ⟨f, ⟨⟨f', h1, h2⟩, hf', rfl⟩, rfl⟩; exact ⟨⟨f', h1, h2⟩, hf', (hcol_inB f' ⟨h1, h2⟩).symm⟩
     . rintro ⟨⟨f', h1, h2⟩, hf', rfl⟩; exact ⟨f', ⟨⟨f', h1, h2⟩, hf', rfl⟩, hcol_inB f' ⟨h1, h2⟩⟩
    by_cases hwr : w = r
    .
     subst w
     refine ⟨fun h3 => absurd hr2 (by omega), fun _ => ?_⟩; rw [hpart, hr_no_bridge, union_empty, himgB]
     have hblk := (hB_valid ⟨r, hwB⟩).2 hrB_deg2
     simpa [colB, hcolB, hcolB_r] using hblk
    .
     refine ⟨fun _ => ?_, fun h2 => absurd (hoth3 w hwr) (by omega)⟩
     have hadd := qy H B ⟨w, hwB⟩
     dsimp only at hadd; rw [hoth3 w hwr] at hadd
     have hge2 := hB_deg_ge2 ⟨w, hwB⟩
     by_cases hdeg3 : ((H.k0 B).q0 ⟨w, hwB⟩).card = 3
     .
      have hinter : H.q0 w ∩ H.q2 B = ∅ := card_eq_zero.mp (by omega)
      rw [hpart, hinter, union_empty, himgB]; exact (hB_valid ⟨w, hwB⟩).1 hdeg3
     .
      have hdeg2 : ((H.k0 B).q0 ⟨w, hwB⟩).card = 2 := by omega
      have hcard1 : (H.q0 w ∩ H.q2 B).card = 1 := by omega
      obtain ⟨ew, hew_eq⟩ := card_eq_one.mp hcard1
      have hew_mem : ew ∈ H.q0 w ∩ H.q2 B := by rw [hew_eq]; simp
      obtain ⟨hew_w, hew_B⟩ := mem_inter.mp hew_mem
      have hu_eq : uB ⟨ew, hew_B⟩ = ⟨w, hwB⟩ := Subtype.ext (huB_unique ⟨ew, hew_B⟩ w hwB hew_w).symm
      rw [hpart, hew_eq, image_union, himgB, image_singleton, Finset.union_singleton,
        hcol_br ew hew_B, hu_eq]
      exact (hB_valid ⟨w, hwB⟩).2 hdeg2
   ·
    obtain ⟨e, heB, hwC⟩ := zx hconn r hwB
    set Ce := (qb hconn r heB)ᶜ
    have hwr : w ≠ r := fun h => hwB (h ▸ hrB)
    refine ⟨fun _ => ?_, fun h2 => absurd (hoth3 w hwr) (by omega)⟩
    have hcutCe : H.q2 Ce = {e} := by rw [qc]; exact (qz hconn r heB).2
    have hpart : H.q0 w =
      ((H.k0 Ce).q0 ⟨w, hwC⟩).image Subtype.val ∪ (H.q0 w ∩ H.q2 Ce) := by
     rw [k1]; exact (Finset.sdiff_union_inter _ _).symm
    have himgC : (((H.k0 Ce).q0 ⟨w, hwC⟩).image Subtype.val).image col =
      ((H.k0 Ce).q0 ⟨w, hwC⟩).image (colC ⟨e, heB⟩) := by
     ext z; simp only [mem_image]; constructor
     .
      rintro ⟨f, ⟨⟨f', h1, h2⟩, hf', rfl⟩, rfl⟩
      exact ⟨⟨f', h1, h2⟩, hf', (hcol_inC ⟨e, heB⟩ f' ⟨h1, h2⟩).symm⟩
     .
      rintro ⟨⟨f', h1, h2⟩, hf', rfl⟩
      exact ⟨f', ⟨⟨f', h1, h2⟩, hf', rfl⟩, hcol_inC ⟨e, heB⟩ f' ⟨h1, h2⟩⟩
    by_cases hwx : w = (xC ⟨e, heB⟩).1
    .
     have hw_eq : (⟨w, hwC⟩ : {w : V // w ∈ Ce}) = xC ⟨e, heB⟩ := Subtype.ext hwx
     have he_w : e ∈ H.q0 w := hwx ▸ hexC ⟨e, heB⟩
     have hinter : H.q0 w ∩ H.q2 Ce = {e} := by rw [hcutCe]; ext f; simp [he_w]
     rw [hpart, hinter, image_union, himgC, image_singleton, Finset.union_singleton,
       hcol_br e heB, hw_eq]
     have hblk := (hCv ⟨e, heB⟩ (xC ⟨e, heB⟩)).2 (hEndC ⟨e, heB⟩).2.2.1
     rwa [hCr ⟨e, heB⟩] at hblk
    .
     have hinter : H.q0 w ∩ H.q2 Ce = ∅ := by
      rw [hcutCe]; ext f; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]; rintro ⟨hf, hfe⟩; rw [hfe] at hf; exact hwx (hxC_unique ⟨e, heB⟩ w hwC hf)
     rw [hpart, hinter, union_empty, himgC]; exact (hCv ⟨e, heB⟩ ⟨w, hwC⟩).1
      ((hEndC ⟨e, heB⟩).2.2.2 ⟨w, hwC⟩ (fun h => hwx (congrArg Subtype.val h)))
theorem q09
  (hSimpleOracle : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G : MG W F), G.IsSimple -> G.qv -> G.q7 ->
   ∃ col : F -> Fin 13, G.qw col)
  (hBlockOracle : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (B : MG W F), B.IsSimple -> B.q7 -> B.kd ->
   ∃ (col : F -> Fin 13) (hcol : W -> Fin 13), B.qf col hcol) :
  ∀ (n : ℕ) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (G : MG V E),
   Fintype.card V = n -> G.IsSimple -> G.qv ->
   ∃ col : E -> Fin 13, G.qw col := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro V E _ _ _ _ G hcard hsimp hcubic
  classical
  by_cases h2ec : G.q7
  . exact hSimpleOracle G hsimp hcubic h2ec
  .
   by_cases hconn : G.IsConnected
   ·
    unfold q7 at h2ec; push Not at h2ec; obtain ⟨S, hS_ne, hSc_ne, hlt2⟩ := h2ec
    have hge1 := hconn S hS_ne hSc_ne
    have hcard1 : (G.q2 S).card = 1 := by omega
    obtain ⟨b, hcutS⟩ := card_eq_one.mp hcard1
    have hbS : b ∈ G.q2 S := by rw [hcutS]; simp
    have huv : ∃ (u : V) (v : V), u ∈ S /\ v ∈ Sᶜ /\ b ∈ G.q0 u /\ b ∈ G.q0 v := by
     rcases (q3 _ _ _).mp hbS with ⟨h1, h2⟩ | ⟨h1, h2⟩
     .
      exact ⟨(G.ends b).1, (G.ends b).2, h1, mem_compl.mpr h2,
       (q1 _ _ _).mpr (Or.inl rfl), (q1 _ _ _).mpr (Or.inr rfl)⟩
     .
      exact ⟨(G.ends b).2, (G.ends b).1, h2, mem_compl.mpr h1,
       (q1 _ _ _).mpr (Or.inr rfl), (q1 _ _ _).mpr (Or.inl rfl)⟩
    obtain ⟨u, v, huS, hvSc, hbu, hbv⟩ := huv
    have hcutSc : G.q2 Sᶜ = {b} := by rw [qc]; exact hcutS
    have hEndL : (G.k0 S).zl ⟨u, huS⟩ :=
     kh hsimp hconn hcutS huS hbu (fun w _ => hcubic w)
    have hEndR : (G.k0 Sᶜ).zl ⟨v, hvSc⟩ :=
     kh hsimp hconn hcutSc hvSc hbv (fun w _ => hcubic w)
    obtain ⟨colL, hcolL, hvL, _⟩ :=
     z5 hBlockOracle _ (G.k0 S) ⟨u, huS⟩ rfl hEndL 0
    obtain ⟨colR, hcolR, hvR, _⟩ :=
     z5 hBlockOracle _ (G.k0 Sᶜ) ⟨v, hvSc⟩ rfl hEndR 0
    obtain ⟨col, hcol, _⟩ := jy hcutS huS hvSc hbu hbv
     (fun w hne => hEndL.2.2.2 w (fun h => hne (congrArg Subtype.val h)))
     (fun w hne => hEndR.2.2.2 w (fun h => hne (congrArg Subtype.val h)))
     hEndL.2.2.1 hEndR.2.2.1 hvL hvR 0
    exact ⟨col, hcol⟩
   ·
    unfold IsConnected at hconn; push Not at hconn; obtain ⟨U, hU_ne, hUc_ne, hlt1⟩ := hconn
    have hcut0 : G.q2 U = ∅ := card_eq_zero.mp (by omega)
    have hcut0c : G.q2 Uᶜ = ∅ := by rw [qc]; exact hcut0
    have hcubU : (G.k0 U).qv := fun w => by
     have hadd := qy G U w
     rw [hcut0, inter_empty, Finset.card_empty, hcubic w.1] at hadd; omega
    have hcubUc : (G.k0 Uᶜ).qv := fun w => by
     have hadd := qy G Uᶜ w
     rw [hcut0c, inter_empty, Finset.card_empty, hcubic w.1] at hadd; omega
    have hltU : Fintype.card {w : V // w ∈ U} < n := hcard ▸ j3 hUc_ne
    have hltUc : Fintype.card {w : V // w ∈ Uᶜ} < n := hcard ▸ j3 (by simpa using hU_ne)
    obtain ⟨col1, hv1⟩ := ih _ hltU (G.k0 U) rfl (je hsimp U) hcubU; obtain ⟨col2, hv2⟩ := ih _ hltUc (G.k0 Uᶜ) rfl (je hsimp Uᶜ) hcubUc
    let col : E -> Fin 13 := fun e =>
     if h1 : (G.ends e).1 ∈ U /\ (G.ends e).2 ∈ U then col1 ⟨e, h1⟩
     else if h2 : (G.ends e).1 ∈ Uᶜ /\ (G.ends e).2 ∈ Uᶜ then col2 ⟨e, h2⟩
     else 0
    refine ⟨col, fun w => ?_⟩
    by_cases hwU : w ∈ U
    .
     have hpart : G.q0 w = ((G.k0 U).q0 ⟨w, hwU⟩).image Subtype.val := by
      have := k1 G U ⟨w, hwU⟩
      rw [hcut0, sdiff_empty] at this; exact this.symm
     have himg : (G.q0 w).image col = ((G.k0 U).q0 ⟨w, hwU⟩).image col1 := by
      rw [hpart]; ext z; simp only [mem_image]; constructor
      . rintro ⟨e, ⟨⟨e', h1, h2⟩, he', rfl⟩, rfl⟩; exact ⟨⟨e', h1, h2⟩, he', by simp [col, h1, h2]⟩
      . rintro ⟨⟨e', h1, h2⟩, he', rfl⟩; exact ⟨e', ⟨⟨e', h1, h2⟩, he', rfl⟩, by simp [col, h1, h2]⟩
     rw [himg]; exact hv1 ⟨w, hwU⟩
    .
     have hwUc : w ∈ Uᶜ := mem_compl.mpr hwU
     have hpart : G.q0 w = ((G.k0 Uᶜ).q0 ⟨w, hwUc⟩).image Subtype.val := by
      have := k1 G Uᶜ ⟨w, hwUc⟩
      rw [hcut0c, sdiff_empty] at this; exact this.symm
     have himg : (G.q0 w).image col = ((G.k0 Uᶜ).q0 ⟨w, hwUc⟩).image col2 := by
      rw [hpart]; ext z; simp only [mem_image]; constructor
      .
       rintro ⟨e, ⟨⟨e', h1, h2⟩, he', rfl⟩, rfl⟩
       have hn1 : ¬((G.ends e').1 ∈ U /\ (G.ends e').2 ∈ U) := fun h => mem_compl.mp h1 h.1
       exact ⟨⟨e', h1, h2⟩, he', by dsimp only [col]; rw [dif_neg hn1, dif_pos ⟨h1, h2⟩]⟩
      .
       rintro ⟨⟨e', h1, h2⟩, he', rfl⟩
       have hn1 : ¬((G.ends e').1 ∈ U /\ (G.ends e').2 ∈ U) := fun h => mem_compl.mp h1 h.1
       exact ⟨e', ⟨⟨e', h1, h2⟩, he', rfl⟩, by dsimp only [col]; rw [dif_neg hn1, dif_pos ⟨h1, h2⟩]⟩
     rw [himg]; exact hv2 ⟨w, hwUc⟩
noncomputable def ofSimpleGraph {m : ℕ} (G : SimpleGraph (Fin m)) :
  MG (Fin m) G.edgeSet where
 ends e := e.1.out
 loopless e := by
  have hadj : G.Adj e.1.out.1 e.1.out.2 := by
   have hmem : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
    have hout : s(e.1.out.1, e.1.out.2) = e.1 := Quot.out_eq e.1
    rw [hout]; exact e.2
   exact G.mem_edgeSet.mp hmem
  exact G.ne_of_adj hadj
lemma kv {m : ℕ} (G : SimpleGraph (Fin m)) (e : G.edgeSet) :
  s(((ofSimpleGraph G).ends e).1, ((ofSimpleGraph G).ends e).2) = (e : Sym2 (Fin m)) :=
 Quot.out_eq e.1
lemma jl {m : ℕ} (G : SimpleGraph (Fin m)) :
  (ofSimpleGraph G).IsSimple := by
 intro e₁ e₂ h; rw [kv, kv] at h; exact Subtype.ext h
lemma zm {m : ℕ} (G : SimpleGraph (Fin m))
  [Fintype G.edgeSet] [DecidableEq G.edgeSet] (v : Fin m) (e : G.edgeSet) :
  e ∈ (ofSimpleGraph G).q0 v ↔ (e : Sym2 (Fin m)) ∈ G.incidenceSet v := by
 rw [q1]; change ((ofSimpleGraph G).ends e).1 = v \/ ((ofSimpleGraph G).ends e).2 = v ↔
  (e : Sym2 (Fin m)) ∈ G.edgeSet /\ v ∈ (e : Sym2 (Fin m))
 constructor
 .
  intro h
  refine ⟨e.2, ?_⟩; rw [<- kv G e, Sym2.mem_iff]; exact h.imp Eq.symm Eq.symm
 .
  rintro ⟨_, hv⟩
  rw [<- kv G e, Sym2.mem_iff] at hv; exact hv.imp Eq.symm Eq.symm
lemma q0s {m : ℕ} (G : SimpleGraph (Fin m))
  [Fintype G.edgeSet] [DecidableEq G.edgeSet]
  (hcub : ∀ v, (G.neighborSet v).ncard = 3) :
  (ofSimpleGraph G).qv := by
 intro v
 classical
 have hcard_nb : (G.neighborSet v).toFinset.card = 3 := by
  rw [<- Set.ncard_eq_toFinset_card']; exact hcub v
 rw [<- hcard_nb]; refine card_bij (fun e _ => (ofSimpleGraph G).qs e v) ?_ ?_ ?_
 .
  intro e he
  rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet]
  have hsp := qt he
  have hmem : s(v, (ofSimpleGraph G).qs e v) ∈ G.edgeSet := by
   rw [<- hsp.2.2.2, kv]; exact e.2
  exact G.mem_edgeSet.mp hmem
 .
  intro e₁ he₁ e₂ he₂ heq
  apply jl G
  rw [(qt he₁).2.2.2, (qt he₂).2.2.2, heq]
 .
  intro w hw
  rw [Set.mem_toFinset, SimpleGraph.mem_neighborSet] at hw
  let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hw⟩
  have hev : e ∈ (ofSimpleGraph G).q0 v := by
   rw [zm]; exact ⟨e.2, by simp [e]⟩
  refine ⟨e, hev, ?_⟩
  have hsym : s(v, (ofSimpleGraph G).qs e v) = s(v, w) := by
   rw [<- (qt hev).2.2.2, kv]
  rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, h2⟩
  . exact h2
  . exact False.elim (G.ne_of_adj hw h1)
theorem jk
  (hSimpleOracle : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G : MG W F), G.IsSimple -> G.qv -> G.q7 ->
   ∃ col : F -> Fin 13, G.qw col)
  (hBlockOracle : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (B : MG W F), B.IsSimple -> B.q7 -> B.kd ->
   ∃ (col : F -> Fin 13) (hcol : W -> Fin 13), B.qf col hcol) :
  OMA.S_opg_universal_steiner_triple_systems.HasUniversalSystem 13 := by
 refine ⟨b13, blocks13_isSteinerTripleSystem, fun m G hcub => ?_⟩
 classical
 obtain ⟨col, hcol⟩ := q09 hSimpleOracle hBlockOracle m
  (ofSimpleGraph G) (Fintype.card_fin m) (jl G) (q0s G hcub)
 refine ⟨col, fun v => ⟨((ofSimpleGraph G).q0 v).image col, hcol v, ?_⟩⟩; ext c; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_coe, mem_image,
  zm]
theorem q1i {G : MG V E}
  (hcubic : G.qv) (h3ec : G.ke) (e₀ : E) :
  ∃ color : E -> Fin 13, G.qw color /\ color e₀ = 0 := by
 obtain ⟨D⟩ := zn hcubic h3ec e₀; obtain ⟨col, hc14, h0⟩ := j6 hcubic D; exact ⟨col, fun v => kt (hc14 v), h0⟩
theorem q15 :
  ∀ n : ℕ, ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (G : MG V E),
   Fintype.card V = n -> G.qv -> G.q7 -> ∀ e₀ : E,
   ∃ color : E -> Fin 13, G.qw color /\ color e₀ = 0 := by
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
  intro V E _ _ _ _ G hcard hcubic h2ec e₀
  by_cases h3ec : G.ke
  . exact q1i hcubic h3ec e₀
  ·
   unfold ke at h3ec; push Not at h3ec; obtain ⟨U, hU, hUne, hlt3⟩ := h3ec
   have hUc : Uᶜ.Nonempty := nonempty_iff_ne_empty.mpr
    (fun h => hUne (by rw [<- compl_compl U, h, compl_empty]))
   have hge2 : 2 ≤ (G.q2 U).card := h2ec U hU hUc
   have hcard2 : (G.q2 U).card = 2 := by omega
   obtain ⟨e₁, e₂, hne12, hcut⟩ := card_eq_two.mp hcard2
   have he₁ : e₁ ∈ G.q2 U := hcut ▸ mem_insert_self e₁ {e₂}
   have he₂ : e₂ ∈ G.q2 U := hcut ▸ mem_insert_of_mem (mem_singleton_self e₂)
   have hcutc : G.q2 Uᶜ = {e₁, e₂} := (G.qc U).trans hcut
   have he₁c : e₁ ∈ G.q2 Uᶜ := (G.qc U).symm ▸ he₁
   have he₂c : e₂ ∈ G.q2 Uᶜ := (G.qc U).symm ▸ he₂
   obtain ⟨_, _, hdisjL, hdisjR⟩ := z6 hcubic h2ec hU hUc hne12 hcut
   let G_L := G.ka U e₁ e₂ he₁ he₂ hdisjL
   let G_R := G.ka Uᶜ e₁ e₂ he₁c he₂c hdisjR
   have hL_lt : Fintype.card ↥U < n := hcard ▸ zb hUc
   have hR_lt : Fintype.card ↥Uᶜ < n := hcard ▸ zb (by rwa [compl_compl])
   have hL_cub : G_L.qv := q07 hcubic hcut he₁ he₂ hdisjL
   have hR_cub : G_R.qv := q07 hcubic hcutc he₁c he₂c hdisjR
   have hL_2ec : G_L.q7 := zq h2ec hUc hcut he₁ he₂ hdisjL
   have hR_2ec : G_R.q7 :=
    zq h2ec (by rwa [compl_compl]) hcutc he₁c he₂c hdisjR
   have hglue : ∀ (colL : Option ↥(G.q4 U) -> Fin 13)
     (colR : Option ↥(G.q4 Uᶜ) -> Fin 13),
     G_L.qw colL -> G_R.qw colR -> colL none = colR none ->
     let color : E -> Fin 13 := fun e =>
      if hL : e ∈ G.q4 U then colL (some ⟨e, hL⟩)
      else if hR : e ∈ G.q4 Uᶜ then colR (some ⟨e, hR⟩)
      else colL none
     G.qw color := by
    intro colL colR hcolL hcolR hmatch color v
    have hdisj_LR : ∀ e : E, e ∈ G.q4 U -> e ∉ G.q4 Uᶜ := by
     intro e h1 h2; rw [q5] at h1 h2; exact (mem_compl.mp h2.1) h1.1
    have he1_nL : e₁ ∉ G.q4 U := by
     intro hm; rw [q5] at hm; rw [q3] at he₁; tauto
    have he1_nR : e₁ ∉ G.q4 Uᶜ := by
     intro hm; rw [q5] at hm; rw [q3] at he₁c; tauto
    have he2_nL : e₂ ∉ G.q4 U := by
     intro hm; rw [q5] at hm; rw [q3] at he₂; tauto
    have he2_nR : e₂ ∉ G.q4 Uᶜ := by
     intro hm; rw [q5] at hm; rw [q3] at he₂c; tauto
    by_cases hv : v ∈ U
    .
     have himg := zg hcut he₁ he₂ hdisjL colL color
      (fun e he => by dsimp only [color]; rw [dif_pos he])
      (by dsimp only [color]; rw [dif_neg he1_nL, dif_neg he1_nR])
      (by dsimp only [color]; rw [dif_neg he2_nL, dif_neg he2_nR])
      ⟨v, hv⟩
     rw [himg]; exact hcolL ⟨v, hv⟩
    .
     have hvc : v ∈ Uᶜ := mem_compl.mpr hv
     have himg := zg hcutc he₁c he₂c hdisjR colR color
      (fun e he => by
       dsimp only [color]; rw [dif_neg (fun hL => hdisj_LR e hL he), dif_pos he])
      (by dsimp only [color]; rw [dif_neg he1_nL, dif_neg he1_nR, hmatch])
      (by dsimp only [color]; rw [dif_neg he2_nL, dif_neg he2_nR, hmatch])
      ⟨v, hvc⟩
     rw [himg]; exact hcolR ⟨v, hvc⟩
   by_cases h0L : e₀ ∈ G.q4 U
   .
    obtain ⟨colL, hcolL, hcolL0⟩ := ih _ hL_lt G_L rfl hL_cub hL_2ec (some ⟨e₀, h0L⟩)
    obtain ⟨colR, hcolR, hcolR0⟩ := ih _ hR_lt G_R rfl hR_cub hR_2ec none
    let c : Fin 13 := colL none
    let colR' : Option ↥(G.q4 Uᶜ) -> Fin 13 := fun e => colR e + c
    have hcolR' : G_R.qw colR' := hcolR.translate c
    have hmatch : colL none = colR' none := by dsimp only [colR', c]; rw [hcolR0, zero_add]
    refine ⟨_, hglue colL colR' hcolL hcolR' hmatch, ?_⟩; rw [dif_pos h0L, hcolL0]
   .
    by_cases h0R : e₀ ∈ G.q4 Uᶜ
    .
     obtain ⟨colR, hcolR, hcolR0⟩ := ih _ hR_lt G_R rfl hR_cub hR_2ec (some ⟨e₀, h0R⟩)
     obtain ⟨colL, hcolL, hcolL0⟩ := ih _ hL_lt G_L rfl hL_cub hL_2ec none
     let c : Fin 13 := colR none
     let colL' : Option ↥(G.q4 U) -> Fin 13 := fun e => colL e + c
     have hcolL' : G_L.qw colL' := hcolL.translate c
     have hmatch : colL' none = colR none := by dsimp only [colL', c]; rw [hcolL0, zero_add]
     refine ⟨_, hglue colL' colR hcolL' hcolR hmatch, ?_⟩; rw [dif_neg h0L, dif_pos h0R, hcolR0]
    ·
     obtain ⟨colL, hcolL, hcolL0⟩ := ih _ hL_lt G_L rfl hL_cub hL_2ec none; obtain ⟨colR, hcolR, hcolR0⟩ := ih _ hR_lt G_R rfl hR_cub hR_2ec none
     have hmatch : colL none = colR none := hcolL0.trans hcolR0.symm
     refine ⟨_, hglue colL colR hcolL hcolR hmatch, ?_⟩; rw [dif_neg h0L, dif_neg h0R, hcolL0]
theorem q14 {G : MG V E}
  (hcubic : G.qv) (h2ec : G.q7) (e₀ : E) :
  ∃ color : E -> Fin 13, G.qw color /\ color e₀ = 0 :=
 q15 (Fintype.card V) G rfl hcubic h2ec e₀
omit [Fintype V] in
lemma z4 {G : MG V E}
  {U : Finset V} {e₁ e₂ : E}
  (hcut : G.q2 U = {e₁, e₂})
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisj : G.q8 U e₁ ≠ G.q8 U e₂)
  (colL : Option ↥(G.q4 U) -> Fin 13) (col : E -> Fin 13)
  (hagree_int : ∀ (e : E) (he : e ∈ G.q4 U), col e = colL (some ⟨e, he⟩))
  (u : ↥U) (hu1 : u.1 = G.q8 U e₁) :
  ((G.q0 u.1).erase e₁).image col =
   (((G.ka U e₁ e₂ he₁ he₂ hdisj).q0 u).erase none).image colL := by
 ext c; simp only [mem_image, mem_erase]; constructor
 .
  rintro ⟨e, ⟨hne1, he⟩, rfl⟩
  have hncut : e ∉ G.q2 U := by
   intro hc; rw [hcut, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
   . exact hne1 rfl
   . exact hdisj (hu1.symm.trans ((q9 he₂ u.2).mp he))
  have hint : e ∈ G.q4 U := by
   rw [q5]; rw [q3] at hncut; rw [q1] at he; rcases he with ha | hb
   . exact ⟨ha.symm ▸ u.2, by by_contra hn; exact hncut (Or.inl ⟨ha.symm ▸ u.2, hn⟩)⟩
   . exact ⟨by by_contra hn; exact hncut (Or.inr ⟨hn, hb.symm ▸ u.2⟩), hb.symm ▸ u.2⟩
  refine ⟨some ⟨e, hint⟩, ⟨by simp, ?_⟩, (hagree_int e hint).symm⟩; rw [q1] at he ⊢; rcases he with ha | hb; exact Or.inl (Subtype.ext ha); exact Or.inr (Subtype.ext hb)
 .
  rintro ⟨oe, ⟨hnone, hoe⟩, rfl⟩
  rcases oe with _ | ⟨e, hint⟩
  . exact absurd rfl hnone
  .
   have hne1 : e ≠ e₁ := by
    rintro rfl; rw [q5] at hint; rw [q3] at he₁; tauto
   refine ⟨e, ⟨hne1, ?_⟩, hagree_int e hint⟩; rw [q1] at hoe ⊢; rcases hoe with ha | hb; exact Or.inl (congrArg Subtype.val ha); exact Or.inr (congrArg Subtype.val hb)
omit [Fintype V] in
lemma ky {G : MG V E}
  {U : Finset V} {e₁ e₂ : E}
  (hcut : G.q2 U = {e₁, e₂})
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisj : G.q8 U e₁ ≠ G.q8 U e₂)
  (colL : Option ↥(G.q4 U) -> Fin 13) (col : E -> Fin 13)
  (hagree_int : ∀ (e : E) (he : e ∈ G.q4 U), col e = colL (some ⟨e, he⟩))
  (u : ↥U) (hu2 : u.1 = G.q8 U e₂) :
  ((G.q0 u.1).erase e₂).image col =
   (((G.ka U e₁ e₂ he₁ he₂ hdisj).q0 u).erase none).image colL := by
 ext c; simp only [mem_image, mem_erase]; constructor
 .
  rintro ⟨e, ⟨hne2, he⟩, rfl⟩
  have hncut : e ∉ G.q2 U := by
   intro hc; rw [hcut, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
   . exact hdisj.symm (hu2.symm.trans ((q9 he₁ u.2).mp he))
   . exact hne2 rfl
  have hint : e ∈ G.q4 U := by
   rw [q5]; rw [q3] at hncut; rw [q1] at he; rcases he with ha | hb
   . exact ⟨ha.symm ▸ u.2, by by_contra hn; exact hncut (Or.inl ⟨ha.symm ▸ u.2, hn⟩)⟩
   . exact ⟨by by_contra hn; exact hncut (Or.inr ⟨hn, hb.symm ▸ u.2⟩), hb.symm ▸ u.2⟩
  refine ⟨some ⟨e, hint⟩, ⟨by simp, ?_⟩, (hagree_int e hint).symm⟩; rw [q1] at he ⊢; rcases he with ha | hb; exact Or.inl (Subtype.ext ha); exact Or.inr (Subtype.ext hb)
 .
  rintro ⟨oe, ⟨hnone, hoe⟩, rfl⟩
  rcases oe with _ | ⟨e, hint⟩
  . exact absurd rfl hnone
  .
   have hne2 : e ≠ e₂ := by
    rintro rfl; rw [q5] at hint; rw [q3] at he₂; tauto
   refine ⟨e, ⟨hne2, ?_⟩, hagree_int e hint⟩; rw [q1] at hoe ⊢; rcases hoe with ha | hb; exact Or.inl (congrArg Subtype.val ha); exact Or.inr (congrArg Subtype.val hb)
omit [Fintype V] in
lemma z3 {G : MG V E}
  {U : Finset V} {e₁ e₂ e₀ : E}
  (hcut : G.q2 U = {e₁, e₂})
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisj : G.q8 U e₁ ≠ G.q8 U e₂)
  (h0U : e₀ ∈ G.q4 U)
  (colL : Option ↥(G.q4 U) -> Fin 13) (col : E -> Fin 13)
  (hagree_int : ∀ (e : E) (he : e ∈ G.q4 U), col e = colL (some ⟨e, he⟩))
  (hagree_e1 : col e₁ = colL none) (hagree_e2 : col e₂ = colL none)
  (u : ↥U) :
  ((G.q0 u.1).erase e₀).image col =
   (((G.ka U e₁ e₂ he₁ he₂ hdisj).q0 u).erase (some ⟨e₀, h0U⟩)).image colL := by
 ext c; simp only [mem_image, mem_erase]; constructor
 .
  rintro ⟨e, ⟨hne0, he⟩, rfl⟩
  by_cases hecut : e ∈ G.q2 U
  .
   rw [hcut, mem_insert, mem_singleton] at hecut
   rcases hecut with rfl | rfl
   .
    have hu1 := (q9 he₁ u.2).mp he
    exact ⟨none, ⟨by simp, (q1 _ _ _).mpr (Or.inl (Subtype.ext hu1.symm))⟩, hagree_e1.symm⟩
   .
    have hu2 := (q9 he₂ u.2).mp he
    exact ⟨none, ⟨by simp, (q1 _ _ _).mpr (Or.inr (Subtype.ext hu2.symm))⟩, hagree_e2.symm⟩
  .
   have hint : e ∈ G.q4 U := by
    rw [q5]; rw [q3] at hecut; rw [q1] at he; rcases he with ha | hb
    . exact ⟨ha.symm ▸ u.2, by by_contra hn; exact hecut (Or.inl ⟨ha.symm ▸ u.2, hn⟩)⟩
    . exact ⟨by by_contra hn; exact hecut (Or.inr ⟨hn, hb.symm ▸ u.2⟩), hb.symm ▸ u.2⟩
   refine ⟨some ⟨e, hint⟩, ⟨fun h => hne0 (congrArg Subtype.val (Option.some.inj h)), ?_⟩, (hagree_int e hint).symm⟩; rw [q1] at he ⊢; rcases he with ha | hb; exact Or.inl (Subtype.ext ha); exact Or.inr (Subtype.ext hb)
 .
  rintro ⟨oe, ⟨hne0, hoe⟩, rfl⟩
  rcases oe with _ | ⟨e, hint⟩
  .
   rw [q1] at hoe
   rcases hoe with h1 | h2
   .
    have hu1 : u.1 = G.q8 U e₁ := (congrArg Subtype.val h1).symm
    have he1_ne0 : e₁ ≠ e₀ := by rintro rfl; rw [q5] at h0U; rw [q3] at he₁; tauto
    exact ⟨e₁, ⟨he1_ne0, hu1.symm ▸ qi he₁⟩, hagree_e1⟩
   .
    have hu2 : u.1 = G.q8 U e₂ := (congrArg Subtype.val h2).symm
    have he2_ne0 : e₂ ≠ e₀ := by rintro rfl; rw [q5] at h0U; rw [q3] at he₂; tauto
    exact ⟨e₂, ⟨he2_ne0, hu2.symm ▸ qi he₂⟩, hagree_e2⟩
  .
   refine ⟨e, ⟨fun h => hne0 (congrArg some (Subtype.ext h)), ?_⟩, hagree_int e hint⟩
   rw [q1] at hoe ⊢; rcases hoe with ha | hb; exact Or.inl (congrArg Subtype.val ha); exact Or.inr (congrArg Subtype.val hb)
lemma ju {G : MG V E}
  (hcubic : G.qv) (h2ec : G.q7)
  {e₀ : E} (hsimp : G.kl e₀)
  (hno_onCut : ∀ W : Finset V, W.Nonempty -> Wᶜ.Nonempty -> (G.q2 W).card = 2 -> e₀ ∉ G.q2 W)
  {U : Finset V} {e₁ e₂ : E} (hcut : G.q2 U = {e₁, e₂})
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisj : G.q8 U e₁ ≠ G.q8 U e₂)
  (h0U : e₀ ∈ G.q4 U) (hU_gt2 : 2 < U.card)
  (hmin : ∀ W : Finset V, Wᶜ.Nonempty -> (G.q2 W).card = 2 -> e₀ ∈ G.q4 W -> U.card ≤ W.card) :
  (G.ka U e₁ e₂ he₁ he₂ hdisj).kl (some ⟨e₀, h0U⟩) := by
 set xL := G.q8 U e₁
 set yL := G.q8 U e₂
 have hxL_U : xL ∈ U := k3 he₁
 have hyL_U : yL ∈ U := k3 he₂
 have he1_x : e₁ ∈ G.q0 xL := qi he₁
 have he2_y : e₂ ∈ G.q0 yL := qi he₂
 have hno_par : ∀ f : ↥(G.q4 U), f.1 ≠ e₀ ->
   s((G.ends f.1).1, (G.ends f.1).2) ≠ s(xL, yL) := by
  intro ⟨f, hfU⟩ hfne0 hsym
  have hf_x : f ∈ G.q0 xL := by
   rw [q1]; rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2
  have hf_y : f ∈ G.q0 yL := by
   rw [q1]; rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1
  have hfe1 : f ≠ e₁ := by rintro rfl; rw [q5] at hfU; rw [q3] at he₁; tauto
  have hfe2 : f ≠ e₂ := by rintro rfl; rw [q5] at hfU; rw [q3] at he₂; tauto
  set U' : Finset V := (U.erase xL).erase yL
  have hyL_er : yL ∈ U.erase xL := mem_erase.mpr ⟨hdisj.symm, hyL_U⟩
  have hU'_card : U'.card = U.card - 2 := by
   rw [card_erase_of_mem hyL_er, card_erase_of_mem hxL_U]; omega
  have hU'_ne : U'.Nonempty := Finset.card_pos.mp (by omega)
  have hU'c_ne : U'ᶜ.Nonempty := ⟨xL, mem_compl.mpr (fun m => notMem_erase xL U (Finset.mem_of_mem_erase m))⟩
  have hU'_sub : U' ⊆ U := (erase_subset yL _).trans (erase_subset xL U)
  have hcut'_sub : G.q2 U' ⊆
    (((G.q0 xL).erase e₁).erase f) ∪ (((G.q0 yL).erase e₂).erase f) := by
   intro e he
   have hne_e1 : e ≠ e₁ := by
    intro h; rw [h] at he
    have h12n : (G.ends e₁).1 ∉ U' /\ (G.ends e₁).2 ∉ U' := by
     rcases (q3 _ _ _).mp he₁ with ⟨h1U, h2nU⟩ | ⟨h1nU, h2U⟩
     .
      have h1x : (G.ends e₁).1 = xL := by unfold xL q8; rw [if_pos h1U]
      exact ⟨h1x ▸ fun m => notMem_erase xL U (Finset.mem_of_mem_erase m), fun m => h2nU (hU'_sub m)⟩
     .
      have h2x : (G.ends e₁).2 = xL := by unfold xL q8; rw [if_neg h1nU]
      exact ⟨fun m => h1nU (hU'_sub m), h2x ▸ fun m => notMem_erase xL U (Finset.mem_of_mem_erase m)⟩
    rcases (q3 _ _ _).mp he with ⟨ha, _⟩ | ⟨_, hb⟩; exact h12n.1 ha; exact h12n.2 hb
   have hne_e2 : e ≠ e₂ := by
    intro h; rw [h] at he
    have h12n : (G.ends e₂).1 ∉ U' /\ (G.ends e₂).2 ∉ U' := by
     rcases (q3 _ _ _).mp he₂ with ⟨h1U, h2nU⟩ | ⟨h1nU, h2U⟩
     .
      have h1y : (G.ends e₂).1 = yL := by unfold yL q8; rw [if_pos h1U]
      exact ⟨h1y ▸ notMem_erase yL _, fun m => h2nU (hU'_sub m)⟩
     .
      have h2y : (G.ends e₂).2 = yL := by unfold yL q8; rw [if_neg h1nU]
      exact ⟨fun m => h1nU (hU'_sub m), h2y ▸ notMem_erase yL _⟩
    rcases (q3 _ _ _).mp he with ⟨ha, _⟩ | ⟨_, hb⟩; exact h12n.1 ha; exact h12n.2 hb
   have hne_f : e ≠ f := by
    intro h; rw [h] at he
    have h12n : (G.ends f).1 ∉ U' /\ (G.ends f).2 ∉ U' := by
     rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . exact ⟨h1 ▸ fun m => notMem_erase xL U (Finset.mem_of_mem_erase m), h2 ▸ notMem_erase yL _⟩
     . exact ⟨h1 ▸ notMem_erase yL _, h2 ▸ fun m => notMem_erase xL U (Finset.mem_of_mem_erase m)⟩
    rcases (q3 _ _ _).mp he with ⟨ha, _⟩ | ⟨_, hb⟩; exact h12n.1 ha; exact h12n.2 hb
   have htouch : e ∈ G.q0 xL \/ e ∈ G.q0 yL := by
    have hnotU : e ∉ G.q2 U := by rw [hcut, mem_insert, mem_singleton]; rintro (h | h); exact hne_e1 h; exact hne_e2 h
    rw [q3] at he hnotU; rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    .
     have h2U : (G.ends e).2 ∈ U := by by_contra hn; exact hnotU (Or.inl ⟨hU'_sub h1, hn⟩)
     by_cases h2y : (G.ends e).2 = yL
     . exact Or.inr ((q1 _ _ _).mpr (Or.inr h2y))
     .
      by_cases h2x : (G.ends e).2 = xL
      . exact Or.inl ((q1 _ _ _).mpr (Or.inr h2x))
      . exact absurd (mem_erase.mpr ⟨h2y, mem_erase.mpr ⟨h2x, h2U⟩⟩) h2
    .
     have h1U : (G.ends e).1 ∈ U := by by_contra hn; exact hnotU (Or.inr ⟨hn, hU'_sub h2⟩)
     by_cases h1y : (G.ends e).1 = yL
     . exact Or.inr ((q1 _ _ _).mpr (Or.inl h1y))
     .
      by_cases h1x : (G.ends e).1 = xL
      . exact Or.inl ((q1 _ _ _).mpr (Or.inl h1x))
      . exact absurd (mem_erase.mpr ⟨h1y, mem_erase.mpr ⟨h1x, h1U⟩⟩) h1
   rw [mem_union]; rcases htouch with hx | hy
   . left; exact mem_erase.mpr ⟨hne_f, mem_erase.mpr ⟨hne_e1, hx⟩⟩
   . right; exact mem_erase.mpr ⟨hne_f, mem_erase.mpr ⟨hne_e2, hy⟩⟩
  have hc_x : (((G.q0 xL).erase e₁).erase f).card = 1 := by
   rw [card_erase_of_mem (mem_erase.mpr ⟨hfe1, hf_x⟩), card_erase_of_mem he1_x, hcubic xL]
  have hc_y : (((G.q0 yL).erase e₂).erase f).card = 1 := by
   rw [card_erase_of_mem (mem_erase.mpr ⟨hfe2, hf_y⟩), card_erase_of_mem he2_y, hcubic yL]
  have hle2 : (G.q2 U').card ≤ 2 :=
   (card_le_card hcut'_sub).trans ((card_union_le _ _).trans (by omega))
  have hge2 := h2ec U' hU'_ne hU'c_ne
  have hcard2 : (G.q2 U').card = 2 := by omega
  have h0_ncut : e₀ ∉ G.q2 U' := hno_onCut U' hU'_ne hU'c_ne hcard2
  have h0_inU' : e₀ ∈ G.q4 U' := by
   rw [q5] at h0U ⊢
   have hnot_both_xy : ¬((G.ends e₀).1 ∉ U' /\ (G.ends e₀).2 ∉ U') := by
    intro ⟨h1n, h2n⟩
    have h1xy : (G.ends e₀).1 = xL \/ (G.ends e₀).1 = yL := by
     by_contra h; push Not at h; exact h1n (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, h0U.1⟩⟩)
    have h2xy : (G.ends e₀).2 = xL \/ (G.ends e₀).2 = yL := by
     by_contra h; push Not at h; exact h2n (mem_erase.mpr ⟨h.2, mem_erase.mpr ⟨h.1, h0U.2⟩⟩)
    have h0_x : e₀ ∈ G.q0 xL := by
     rw [q1]; rcases h1xy with h1 | h1 <;> rcases h2xy with h2 | h2
     . exact Or.inl h1
     . exact Or.inl h1
     . exact Or.inr h2
     . exact absurd (h1.trans h2.symm) (G.loopless e₀)
    have h0_y : e₀ ∈ G.q0 yL := by
     rw [q1]; rcases h1xy with h1 | h1 <;> rcases h2xy with h2 | h2
     . exact absurd (h1.trans h2.symm) (G.loopless e₀)
     . exact Or.inr h2
     . exact Or.inl h1
     . exact Or.inl h1
    have h0e1 : e₀ ≠ e₁ := by rintro rfl; rw [q3] at he₁; tauto
    have h0e2 : e₀ ≠ e₂ := by rintro rfl; rw [q3] at he₂; tauto
    have hx_eq : ((G.q0 xL).erase e₁).erase f = {e₀} := by
     obtain ⟨a, ha⟩ := card_eq_one.mp hc_x
     have hmem : e₀ ∈ ((G.q0 xL).erase e₁).erase f :=
      mem_erase.mpr ⟨hfne0.symm, mem_erase.mpr ⟨h0e1, h0_x⟩⟩
     rw [ha, mem_singleton] at hmem; rw [ha, hmem]
    have hy_eq : ((G.q0 yL).erase e₂).erase f = {e₀} := by
     obtain ⟨a, ha⟩ := card_eq_one.mp hc_y
     have hmem : e₀ ∈ ((G.q0 yL).erase e₂).erase f :=
      mem_erase.mpr ⟨hfne0.symm, mem_erase.mpr ⟨h0e2, h0_y⟩⟩
     rw [ha, mem_singleton] at hmem; rw [ha, hmem]
    rw [hx_eq, hy_eq, Finset.union_idempotent] at hcut'_sub
    have hle1 : (G.q2 U').card ≤ 1 := (card_le_card hcut'_sub).trans (by simp)
    omega
   rw [q3] at h0_ncut
   by_cases h1 : (G.ends e₀).1 ∈ U'
   . exact ⟨h1, by by_contra h2; exact h0_ncut (Or.inl ⟨h1, h2⟩)⟩
   .
    by_cases h2 : (G.ends e₀).2 ∈ U'
    . exact False.elim (h0_ncut (Or.inr ⟨h1, h2⟩))
    . exact False.elim (hnot_both_xy ⟨h1, h2⟩)
  have hgeU := hmin U' hU'c_ne hcard2 h0_inU'
  omega
 intro a b ha hb hsym; rcases a with _ | ⟨ea, hea⟩ <;> rcases b with _ | ⟨eb, heb⟩
 . rfl
 .
  exfalso
  have hb0 : eb ≠ e₀ := fun h => hb (congrArg some (Subtype.ext h))
  apply hno_par ⟨eb, heb⟩ hb0
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . exact Sym2.eq_iff.mpr (Or.inl ⟨(congrArg Subtype.val h1).symm, (congrArg Subtype.val h2).symm⟩)
  . exact Sym2.eq_iff.mpr (Or.inr ⟨(congrArg Subtype.val h2).symm, (congrArg Subtype.val h1).symm⟩)
 .
  exfalso
  have ha0 : ea ≠ e₀ := fun h => ha (congrArg some (Subtype.ext h))
  apply hno_par ⟨ea, hea⟩ ha0
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
  . exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
 .
  apply congrArg some; apply Subtype.ext
  apply hsimp ea eb (fun h => ha (congrArg some (Subtype.ext h))) (fun h => hb (congrArg some (Subtype.ext h)))
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  . exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
  . exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
lemma zu {G : MG V E}
  (hcubic : G.qv)
  {U : Finset V} {e₁ e₂ e₀ : E} (hne12 : e₁ ≠ e₂)
  (hcut : G.q2 U = {e₁, e₂})
  (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U)
  (hdisjL : G.q8 U e₁ ≠ G.q8 U e₂)
  (he₁c : e₁ ∈ G.q2 Uᶜ) (he₂c : e₂ ∈ G.q2 Uᶜ)
  (hdisjR : G.q8 Uᶜ e₁ ≠ G.q8 Uᶜ e₂)
  (h0U : e₀ ∈ G.q4 U) (hU2 : U.card = 2)
  {colR : Option ↥(G.q4 Uᶜ) -> Fin 13} {c₁ c₂ : Fin 13}
  (hR : (G.ka Uᶜ e₁ e₂ he₁c he₂c hdisjR).qm none 0 colR c₁ c₂) :
  ∃ (col : E -> Fin 13) (a₁ a₂ : Fin 13), G.qm e₀ 0 col a₁ a₂ := by
 set xL := G.q8 U e₁
 set yL := G.q8 U e₂
 set xR := G.q8 Uᶜ e₁
 set yR := G.q8 Uᶜ e₂
 have hcutc : G.q2 Uᶜ = {e₁, e₂} := (G.qc U).trans hcut
 have hU_eq : U = {xL, yL} := by
  refine (eq_of_subset_of_card_le ?_ (by rw [card_pair hdisjL, hU2])).symm; intro w hw; rcases (by simpa using hw : w = xL \/ w = yL) with rfl | rfl; exact k3 he₁; exact k3 he₂
 have he1_xL : e₁ ∈ G.q0 xL := qi he₁
 have he2_yL : e₂ ∈ G.q0 yL := qi he₂
 have h0_ends : ((G.ends e₀).1 = xL /\ (G.ends e₀).2 = yL) \/ ((G.ends e₀).1 = yL /\ (G.ends e₀).2 = xL) := by
  rw [q5, hU_eq] at h0U; rcases (by simpa using h0U.1 : (G.ends e₀).1 = xL \/ (G.ends e₀).1 = yL) with h1 | h1 <;> rcases (by simpa using h0U.2 : (G.ends e₀).2 = xL \/ (G.ends e₀).2 = yL) with h2 | h2
  . exact absurd (h1.trans h2.symm) (G.loopless e₀)
  . exact Or.inl ⟨h1, h2⟩
  . exact Or.inr ⟨h1, h2⟩
  . exact absurd (h1.trans h2.symm) (G.loopless e₀)
 have h0_xL : e₀ ∈ G.q0 xL := (q1 _ _ _).mpr (by rcases h0_ends with ⟨h1, _⟩ | ⟨_, h2⟩; exact Or.inl h1; exact Or.inr h2)
 have h0_yL : e₀ ∈ G.q0 yL := (q1 _ _ _).mpr (by rcases h0_ends with ⟨_, h2⟩ | ⟨h1, _⟩; exact Or.inr h2; exact Or.inl h1)
 have h0e1 : e₀ ≠ e₁ := by rintro rfl; rw [q5] at h0U; rw [q3] at he₁; tauto
 have h0e2 : e₀ ≠ e₂ := by rintro rfl; rw [q5] at h0U; rw [q3] at he₂; tauto
 have hcf : (((G.q0 xL).erase e₁).erase e₀).card = 1 := by
  rw [card_erase_of_mem (mem_erase.mpr ⟨h0e1, h0_xL⟩), card_erase_of_mem he1_xL, hcubic xL]
 obtain ⟨f, hf_eq⟩ := card_eq_one.mp hcf
 have hf_mem : f ∈ ((G.q0 xL).erase e₁).erase e₀ := by rw [hf_eq]; simp
 have ⟨hf_ne0, hf_er⟩ := mem_erase.mp hf_mem
 have ⟨hf_ne1, hf_xL⟩ := mem_erase.mp hf_er
 have hf_ne2 : f ≠ e₂ := by
  rintro rfl; exact hdisjL ((q9 he₂ (k3 he₁)).mp hf_xL)
 have hf_int : f ∈ G.q4 U := by
  have hnc : f ∉ G.q2 U := by rw [hcut, mem_insert, mem_singleton]; tauto
  rw [q5]; rw [q3] at hnc; rw [q1] at hf_xL; rcases hf_xL with h1 | h2
  . exact ⟨h1.symm ▸ k3 he₁, by by_contra hn; exact hnc (Or.inl ⟨h1.symm ▸ k3 he₁, hn⟩)⟩
  . exact ⟨by by_contra hn; exact hnc (Or.inr ⟨hn, h2.symm ▸ k3 he₁⟩), h2.symm ▸ k3 he₁⟩
 have hf_yL : f ∈ G.q0 yL := by
  rw [q5, hU_eq] at hf_int; rw [q1] at hf_xL ⊢; rcases hf_xL with h1 | h2
  .
   rcases (by simpa using hf_int.2 : (G.ends f).2 = xL \/ (G.ends f).2 = yL) with h2 | h2
   . exact absurd (h1.trans h2.symm) (G.loopless f)
   . exact Or.inr h2
  .
   rcases (by simpa using hf_int.1 : (G.ends f).1 = xL \/ (G.ends f).1 = yL) with h1 | h1
   . exact absurd (h1.trans h2.symm) (G.loopless f)
   . exact Or.inl h1
 have hinc_xL_er : (G.q0 xL).erase e₀ = {e₁, f} := by
  ext e; simp only [mem_erase, mem_insert, mem_singleton]; constructor
  .
   rintro ⟨hne, he⟩
   by_cases h1 : e = e₁; . exact Or.inl h1
   right
   have : e ∈ ((G.q0 xL).erase e₁).erase e₀ := mem_erase.mpr ⟨hne, mem_erase.mpr ⟨h1, he⟩⟩
   rw [hf_eq] at this; exact mem_singleton.mp this
  . rintro (rfl | rfl); exact ⟨h0e1.symm, he1_xL⟩; exact ⟨hf_ne0, hf_xL⟩
 have hinc_yL_er : (G.q0 yL).erase e₀ = {e₂, f} := by
  have hcard : ((G.q0 yL).erase e₀).card = 2 := by rw [card_erase_of_mem h0_yL, hcubic yL]
  refine (eq_of_subset_of_card_le ?_ (by rw [card_pair hf_ne2.symm, hcard])).symm; intro e he; rcases (by simpa using he : e = e₂ \/ e = f) with rfl | rfl
  . exact mem_erase.mpr ⟨h0e2.symm, he2_yL⟩
  . exact mem_erase.mpr ⟨hf_ne0, hf_yL⟩
 let col : E -> Fin 13 := fun e =>
  if hR' : e ∈ G.q4 Uᶜ then colR (some ⟨e, hR'⟩)
  else if e = e₁ then c₁
  else if e = e₂ then c₂
  else 0
 have he1_nR : e₁ ∉ G.q4 Uᶜ := by intro m; rw [q5] at m; rw [q3] at he₁c; tauto
 have he2_nR : e₂ ∉ G.q4 Uᶜ := by intro m; rw [q5] at m; rw [q3] at he₂c; tauto
 have hf_nR : f ∉ G.q4 Uᶜ := by
  intro m; rw [q5] at m hf_int; exact (mem_compl.mp m.1) hf_int.1
 have hcol_e1 : col e₁ = c₁ := by dsimp only [col]; rw [dif_neg he1_nR, if_pos rfl]
 have hcol_e2 : col e₂ = c₂ := by dsimp only [col]; rw [dif_neg he2_nR, if_neg hne12.symm, if_pos rfl]
 have hcol_f : col f = 0 := by dsimp only [col]; rw [dif_neg hf_nR, if_neg hf_ne1, if_neg hf_ne2]
 have hagree_R : ∀ (e : E) (he : e ∈ G.q4 Uᶜ), col e = colR (some ⟨e, he⟩) := fun e he => by
  dsimp only [col]; rw [dif_pos he]
 obtain ⟨hR_oth, hR_x, hR_y, hR_blk⟩ := hR
 have hvalid_Uc : ∀ v ∈ Uᶜ, (G.q0 v).image col ∈ b13 := by
  intro v hv
  by_cases hvx : v = xR
  .
   have her := z4 hcutc he₁c he₂c hdisjR colR col hagree_R ⟨v, hv⟩ hvx
   have hins : G.q0 v = insert e₁ ((G.q0 v).erase e₁) :=
    (insert_erase (hvx.symm ▸ qi he₁c)).symm
   rw [hins, image_insert, hcol_e1, her]
   have hv_eq : (⟨v, hv⟩ : ↥Uᶜ) = ⟨xR, k3 he₁c⟩ := Subtype.ext hvx
   rw [hv_eq]; exact hR_x
  .
   by_cases hvy : v = yR
   .
    have her := ky hcutc he₁c he₂c hdisjR colR col hagree_R ⟨v, hv⟩ hvy
    have hins : G.q0 v = insert e₂ ((G.q0 v).erase e₂) :=
     (insert_erase (hvy.symm ▸ qi he₂c)).symm
    rw [hins, image_insert, hcol_e2, her]
    have hv_eq : (⟨v, hv⟩ : ↥Uᶜ) = ⟨yR, k3 he₂c⟩ := Subtype.ext hvy
    rw [hv_eq]; exact hR_y
   .
    have himg : (G.q0 v).image col =
      ((G.ka Uᶜ e₁ e₂ he₁c he₂c hdisjR).q0 ⟨v, hv⟩).image colR := by
     ext c; simp only [mem_image]; constructor
     .
      rintro ⟨e, he, rfl⟩
      have hnc : e ∉ G.q2 Uᶜ := by
       intro hc; rw [hcutc, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
       . exact hvx ((q9 he₁c hv).mp he)
       . exact hvy ((q9 he₂c hv).mp he)
      have hint : e ∈ G.q4 Uᶜ := by
       rw [q5]; rw [q3] at hnc; rw [q1] at he; rcases he with ha | hb
       . exact ⟨ha.symm ▸ hv, by by_contra hn; exact hnc (Or.inl ⟨ha.symm ▸ hv, hn⟩)⟩
       . exact ⟨by by_contra hn; exact hnc (Or.inr ⟨hn, hb.symm ▸ hv⟩), hb.symm ▸ hv⟩
      refine ⟨some ⟨e, hint⟩, ?_, (hagree_R e hint).symm⟩; rw [q1] at he ⊢; rcases he with ha | hb; exact Or.inl (Subtype.ext ha); exact Or.inr (Subtype.ext hb)
     .
      rintro ⟨oe, hoe, rfl⟩
      rcases oe with _ | ⟨e, hint⟩
      .
       rw [q1] at hoe
       rcases hoe with h1 | h2
       . exact absurd (congrArg Subtype.val h1).symm hvx
       . exact absurd (congrArg Subtype.val h2).symm hvy
      .
       refine ⟨e, ?_, hagree_R e hint⟩
       rw [q1] at hoe ⊢; rcases hoe with ha | hb; exact Or.inl (congrArg Subtype.val ha); exact Or.inr (congrArg Subtype.val hb)
    rw [himg]; exact hR_oth ⟨v, hv⟩ (fun h => hvx (congrArg Subtype.val h)) (fun h => hvy (congrArg Subtype.val h))
 have hsw : ({c₂, c₁, 0} : Finset (Fin 13)) = {c₁, c₂, 0} := insert_comm c₂ c₁ {0}
 have hxL_ok : insert c₂ (((G.q0 xL).erase e₀).image col) ∈ b13 := by
  rw [hinc_xL_er, image_insert, image_singleton, hcol_e1, hcol_f, hsw]; exact hR_blk
 have hyL_ok : insert c₁ (((G.q0 yL).erase e₀).image col) ∈ b13 := by
  rw [hinc_yL_er, image_insert, image_singleton, hcol_e2, hcol_f]; exact hR_blk
 rcases h0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
 .
  refine ⟨col, c₂, c₁, fun v hv1 hv2 => ?_, by rw [h1]; exact hxL_ok, by rw [h2]; exact hyL_ok, by rw [hsw]; exact hR_blk⟩
  refine hvalid_Uc v (mem_compl.mpr fun hvU => ?_); rw [hU_eq] at hvU; rcases (by simpa using hvU : v = xL \/ v = yL) with rfl | rfl; exact hv1 h1.symm; exact hv2 h2.symm
 .
  refine ⟨col, c₁, c₂, fun v hv1 hv2 => ?_, by rw [h1]; exact hyL_ok, by rw [h2]; exact hxL_ok, hR_blk⟩
  refine hvalid_Uc v (mem_compl.mpr fun hvU => ?_); rw [hU_eq] at hvU; rcases (by simpa using hvU : v = xL \/ v = yL) with rfl | rfl; exact hv2 h2.symm; exact hv1 h1.symm
theorem jw
  (hBase3EC : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G : MG W F) (e₀ : F), G.qv -> G.q7 -> G.ke ->
   G.kl e₀ -> ∃ (col : F -> Fin 13) (c₁ c₂ : Fin 13), G.qm e₀ 0 col c₁ c₂)
  (hThm8 : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   (G : MG W F), G.qv -> G.q7 -> ∀ e₀ : F,
   ∃ col : F -> Fin 13, G.qw col /\ col e₀ = 0)
  (hSideCub : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   {G : MG W F}, G.qv -> ∀ {U : Finset W} {e₁ e₂ : F}, G.q2 U = {e₁, e₂} ->
   ∀ (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U) (hd : G.q8 U e₁ ≠ G.q8 U e₂),
   (G.ka U e₁ e₂ he₁ he₂ hd).qv)
  (hSide2EC : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   {G : MG W F}, G.q7 -> ∀ {U : Finset W}, Uᶜ.Nonempty ->
   ∀ {e₁ e₂ : F}, G.q2 U = {e₁, e₂} ->
   ∀ (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U) (hd : G.q8 U e₁ ≠ G.q8 U e₂),
   (G.ka U e₁ e₂ he₁ he₂ hd).q7)
  (hSideImg : ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
   {G : MG W F} {U : Finset W} {e₁ e₂ : F}, G.q2 U = {e₁, e₂} ->
   ∀ (he₁ : e₁ ∈ G.q2 U) (he₂ : e₂ ∈ G.q2 U) (hd : G.q8 U e₁ ≠ G.q8 U e₂)
   (colL : Option ↥(G.q4 U) -> Fin 13) (col : F -> Fin 13),
   (∀ (e : F) (he : e ∈ G.q4 U), col e = colL (some ⟨e, he⟩)) ->
   col e₁ = colL none -> col e₂ = colL none -> ∀ u : ↥U,
   (G.q0 u.1).image col = ((G.ka U e₁ e₂ he₁ he₂ hd).q0 u).image colL) :
  ∀ (n : ℕ) {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
   (G : MG V E) (e₀ : E), Fintype.card V = n ->
   G.qv -> G.q7 -> G.kl e₀ ->
   ∃ (col : E -> Fin 13) (c₁ c₂ : Fin 13), G.qm e₀ 0 col c₁ c₂ := by
 intro n
 induction n using Nat.strong_induction_on with
 | h n ih =>
  intro V E _ _ _ _ G e₀ hcard hcubic h2ec hsimp
  classical
  by_cases h3ec : G.ke
  . exact hBase3EC G e₀ hcubic h2ec h3ec hsimp
  ·
   by_cases honCut : ∃ U : Finset V, U.Nonempty /\ Uᶜ.Nonempty /\ (G.q2 U).card = 2 /\ e₀ ∈ G.q2 U
   .
    obtain ⟨U, hU, hUc, hcard2, h0cut⟩ := honCut
    obtain ⟨ea, eb, hneab, hcut0⟩ := card_eq_two.mp hcard2
    have hex2 : ∃ e₂ : E, e₀ ≠ e₂ /\ G.q2 U = {e₀, e₂} := by
     rw [hcut0, mem_insert, mem_singleton] at h0cut; rcases h0cut with rfl | rfl
     . exact ⟨eb, hneab, hcut0⟩
     . exact ⟨ea, hneab.symm, by rw [hcut0, pair_comm]⟩
    obtain ⟨e₂, hne02, hcut⟩ := hex2
    have he₁ : e₀ ∈ G.q2 U := by rw [hcut]; simp
    have he₂ : e₂ ∈ G.q2 U := by rw [hcut]; simp
    have hcutc : G.q2 Uᶜ = {e₀, e₂} := (G.qc U).trans hcut
    have he₁c : e₀ ∈ G.q2 Uᶜ := (G.qc U).symm ▸ he₁
    have he₂c : e₂ ∈ G.q2 Uᶜ := (G.qc U).symm ▸ he₂
    obtain ⟨_, _, hdisjL, hdisjR⟩ := z6 hcubic h2ec hU hUc hne02 hcut
    let G_L := G.ka U e₀ e₂ he₁ he₂ hdisjL
    let G_R := G.ka Uᶜ e₀ e₂ he₁c he₂c hdisjR
    have hL_simp : G_L.kl none := by
     intro a b ha hb hsym
     rcases a with _ | ⟨eA, heA⟩
     . exact absurd rfl ha
     rcases b with _ | ⟨eB, heB⟩
     . exact absurd rfl hb
     apply congrArg some; apply Subtype.ext
     have hA0 : eA ≠ e₀ := by rintro rfl; rw [q5] at heA; rw [q3] at he₁; tauto
     have hB0 : eB ≠ e₀ := by rintro rfl; rw [q5] at heB; rw [q3] at he₁; tauto
     apply hsimp eA eB hA0 hB0
     rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
     . exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
     . exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
    obtain ⟨colL, c₁, c₂, hL_oth, hL_x, hL_y, hL_blk⟩ :=
     ih _ (hcard ▸ zb hUc) G_L none rfl
      (hSideCub hcubic hcut he₁ he₂ hdisjL) (hSide2EC h2ec hUc hcut he₁ he₂ hdisjL) hL_simp
    obtain ⟨colR0, hR0, hR0_none⟩ :=
     hThm8 G_R (hSideCub hcubic hcutc he₁c he₂c hdisjR) (hSide2EC h2ec (by rwa [compl_compl]) hcutc he₁c he₂c hdisjR) none
    let colR := fun oe => colR0 oe + c₂
    have hR_val : G_R.qw colR := hR0.translate c₂
    have hza : ∀ a : Fin 13, 0 + a = a := by decide
    have hR_none : colR none = c₂ := by dsimp only [colR]; rw [hR0_none, hza]
    let col : E -> Fin 13 := fun e =>
     if hL : e ∈ G.q4 U then colL (some ⟨e, hL⟩)
     else if hR : e ∈ G.q4 Uᶜ then colR (some ⟨e, hR⟩)
     else c₂
    have hdisj_LR : ∀ e : E, e ∈ G.q4 U -> e ∉ G.q4 Uᶜ := fun e h1 h2 =>
     (mem_compl.mp ((q5 _ _ _).mp h2).1) ((q5 _ _ _).mp h1).1
    have hnc_int : ∀ {S : Finset V} {e : E}, e ∈ G.q2 S -> e ∉ G.q4 S := fun hc hm => by
     rcases (q3 _ _ _).mp hc with ⟨_, hn⟩ | ⟨hn, _⟩
     . exact hn ((q5 _ _ _).mp hm).2
     . exact hn ((q5 _ _ _).mp hm).1
    have he0_nL : e₀ ∉ G.q4 U := hnc_int he₁
    have he0_nR : e₀ ∉ G.q4 Uᶜ := hnc_int he₁c
    have he2_nL : e₂ ∉ G.q4 U := hnc_int he₂
    have he2_nR : e₂ ∉ G.q4 Uᶜ := hnc_int he₂c
    have hcol_e2 : col e₂ = c₂ := by dsimp only [col]; rw [dif_neg he2_nL, dif_neg he2_nR]
    have hcol_e0 : col e₀ = c₂ := by dsimp only [col]; rw [dif_neg he0_nL, dif_neg he0_nR]
    have hagreeL : ∀ (e : E) (he : e ∈ G.q4 U), col e = colL (some ⟨e, he⟩) := fun e he => by
     dsimp only [col]; rw [dif_pos he]
    have hagreeR : ∀ (e : E) (he : e ∈ G.q4 Uᶜ), col e = colR (some ⟨e, he⟩) := fun e he => by
     dsimp only [col]; rw [dif_neg (fun h => hdisj_LR e h he), dif_pos he]
    set xL := G.q8 U e₀
    set yL := G.q8 U e₂
    set xR := G.q8 Uᶜ e₀
    have hxL_ok : insert c₁ (((G.q0 xL).erase e₀).image col) ∈ b13 := by
     rw [z4 hcut he₁ he₂ hdisjL colL col hagreeL ⟨xL, k3 he₁⟩ rfl]; exact hL_x
    have hxR_ok : insert c₂ (((G.q0 xR).erase e₀).image col) ∈ b13 := by
     have hins : G.q0 xR = insert e₀ ((G.q0 xR).erase e₀) :=
      (insert_erase (qi he₁c)).symm
     have himg := hSideImg hcutc he₁c he₂c hdisjR colR col hagreeR (hcol_e0.trans hR_none.symm)
      (hcol_e2.trans hR_none.symm) ⟨xR, k3 he₁c⟩
     rw [hins, image_insert, hcol_e0] at himg; rw [himg]; exact hR_val ⟨xR, k3 he₁c⟩
    have hoth_ok : ∀ v : V, v ≠ xL -> v ≠ xR -> (G.q0 v).image col ∈ b13 := by
     intro v hvL hvR
     by_cases hvU : v ∈ U
     .
      by_cases hvy : v = yL
      .
       have her := ky hcut he₁ he₂ hdisjL colL col hagreeL ⟨v, hvU⟩ hvy
       have hins : G.q0 v = insert e₂ ((G.q0 v).erase e₂) :=
        (insert_erase (hvy.symm ▸ qi he₂)).symm
       rw [hins, image_insert, hcol_e2, her]
       have hv_eq : (⟨v, hvU⟩ : ↥U) = ⟨yL, k3 he₂⟩ := Subtype.ext hvy
       rw [hv_eq]; exact hL_y
      .
       have himg : (G.q0 v).image col = (G_L.q0 ⟨v, hvU⟩).image colL := by
        ext c; simp only [mem_image]; constructor
        .
         rintro ⟨e, he, rfl⟩
         have hnc : e ∉ G.q2 U := by
          intro hc; rw [hcut, mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl
          . exact hvL ((q9 he₁ hvU).mp he)
          . exact hvy ((q9 he₂ hvU).mp he)
         have hint : e ∈ G.q4 U := by
          rw [q5]; rw [q3] at hnc; rw [q1] at he; rcases he with ha | hb
          . exact ⟨ha.symm ▸ hvU, by by_contra hn; exact hnc (Or.inl ⟨ha.symm ▸ hvU, hn⟩)⟩
          . exact ⟨by by_contra hn; exact hnc (Or.inr ⟨hn, hb.symm ▸ hvU⟩), hb.symm ▸ hvU⟩
         refine ⟨some ⟨e, hint⟩, ?_, (hagreeL e hint).symm⟩; rw [q1] at he ⊢; rcases he with ha | hb; exact Or.inl (Subtype.ext ha); exact Or.inr (Subtype.ext hb)
        .
         rintro ⟨oe, hoe, rfl⟩
         rcases oe with _ | ⟨e, hint⟩
         .
          rw [q1] at hoe
          rcases hoe with h1 | h2
          . exact absurd (congrArg Subtype.val h1).symm hvL
          . exact absurd (congrArg Subtype.val h2).symm hvy
         .
          refine ⟨e, ?_, hagreeL e hint⟩
          rw [q1] at hoe ⊢; rcases hoe with ha | hb; exact Or.inl (congrArg Subtype.val ha); exact Or.inr (congrArg Subtype.val hb)
       rw [himg]; exact hL_oth ⟨v, hvU⟩ (fun h => hvL (congrArg Subtype.val h)) (fun h => hvy (congrArg Subtype.val h))
     .
      have hvUc : v ∈ Uᶜ := mem_compl.mpr hvU
      rw [hSideImg hcutc he₁c he₂c hdisjR colR col hagreeR (hcol_e0.trans hR_none.symm)
       (hcol_e2.trans hR_none.symm) ⟨v, hvUc⟩]
      exact hR_val ⟨v, hvUc⟩
    have hsw : ({c₂, c₁, 0} : Finset (Fin 13)) = {c₁, c₂, 0} := insert_comm c₂ c₁ {0}
    by_cases h1U : (G.ends e₀).1 ∈ U
    .
     have h1_eq : (G.ends e₀).1 = xL := by unfold xL q8; rw [if_pos h1U]
     have h2_nU : (G.ends e₀).2 ∉ U := by rcases (q3 _ _ _).mp he₁ with ⟨_, hn⟩ | ⟨hn, _⟩; exact hn; exact absurd h1U hn
     have h2_eq : (G.ends e₀).2 = xR := by unfold xR q8; rw [if_neg (by simp [h1U])]
     exact ⟨col, c₁, c₂, fun v h1 h2 => hoth_ok v (h1_eq ▸ h1) (h2_eq ▸ h2),
      h1_eq.symm ▸ hxL_ok, h2_eq.symm ▸ hxR_ok, hL_blk⟩
    .
     have h1_eq : (G.ends e₀).1 = xR := by unfold xR q8; rw [if_pos (mem_compl.mpr h1U)]
     have h2_eq : (G.ends e₀).2 = xL := by unfold xL q8; rw [if_neg h1U]
     exact ⟨col, c₂, c₁, fun v h1 h2 => hoth_ok v (h2_eq ▸ h2) (h1_eq ▸ h1),
      h1_eq.symm ▸ hxR_ok, h2_eq.symm ▸ hxL_ok, hsw.symm ▸ hL_blk⟩
   ·
    push Not at honCut
    have hexU0 : ∃ U : Finset V, Uᶜ.Nonempty /\ (G.q2 U).card = 2 /\ e₀ ∈ G.q4 U := by
     unfold ke at h3ec; push Not at h3ec; obtain ⟨W, hW, hWne, hlt3⟩ := h3ec
     have hWc : Wᶜ.Nonempty := nonempty_iff_ne_empty.mpr
      (fun h => hWne (by rw [<- compl_compl W, h, compl_empty]))
     have hge2 := h2ec W hW hWc
     have hcard2 : (G.q2 W).card = 2 := by omega
     have h0nc : e₀ ∉ G.q2 W := honCut W hW hWc hcard2
     rw [q3] at h0nc
     by_cases h1W : (G.ends e₀).1 ∈ W
     . exact ⟨W, hWc, hcard2, (q5 _ _ _).mpr ⟨h1W, by by_contra h2; exact h0nc (Or.inl ⟨h1W, h2⟩)⟩⟩
     .
      refine ⟨Wᶜ, by rwa [compl_compl], by rwa [qc], (q5 _ _ _).mpr
       ⟨mem_compl.mpr h1W, mem_compl.mpr (fun h2 => h0nc (Or.inr ⟨h1W, h2⟩))⟩⟩
    let P : ℕ -> Prop := fun k => ∃ U : Finset V, U.card = k /\ Uᶜ.Nonempty /\ (G.q2 U).card = 2 /\ e₀ ∈ G.q4 U
    have hP_ex : ∃ k, P k := let ⟨U, h1, h2, h3⟩ := hexU0; ⟨U.card, U, rfl, h1, h2, h3⟩
    obtain ⟨U, hUcard, hUc, hcard2, h0U⟩ := Nat.find_spec hP_ex
    have hU : U.Nonempty := ⟨(G.ends e₀).1, ((q5 _ _ _).mp h0U).1⟩
    have hmin : ∀ W : Finset V, Wᶜ.Nonempty -> (G.q2 W).card = 2 -> e₀ ∈ G.q4 W -> U.card ≤ W.card :=
     fun W h1 h2 h3 => hUcard ▸ Nat.find_min' hP_ex ⟨W, rfl, h1, h2, h3⟩
    obtain ⟨e₁, e₂, hne12, hcut⟩ := card_eq_two.mp hcard2
    have he₁ : e₁ ∈ G.q2 U := by rw [hcut]; simp
    have he₂ : e₂ ∈ G.q2 U := by rw [hcut]; simp
    have hcutc : G.q2 Uᶜ = {e₁, e₂} := (G.qc U).trans hcut
    have he₁c : e₁ ∈ G.q2 Uᶜ := (G.qc U).symm ▸ he₁
    have he₂c : e₂ ∈ G.q2 Uᶜ := (G.qc U).symm ▸ he₂
    obtain ⟨hUge2, _, hdisjL, hdisjR⟩ := z6 hcubic h2ec hU hUc hne12 hcut
    let G_L := G.ka U e₁ e₂ he₁ he₂ hdisjL
    let G_R := G.ka Uᶜ e₁ e₂ he₁c he₂c hdisjR
    by_cases hU2 : U.card = 2
    ·
     have hR_simp : G_R.kl none := by
      intro a b ha hb hsym
      rcases a with _ | ⟨eA, heA⟩
      . exact absurd rfl ha
      rcases b with _ | ⟨eB, heB⟩
      . exact absurd rfl hb
      apply congrArg some; apply Subtype.ext
      have hA0 : eA ≠ e₀ := fun h => (mem_compl.mp ((q5 _ _ _).mp (h ▸ heA)).1) ((q5 _ _ _).mp h0U).1
      have hB0 : eB ≠ e₀ := fun h => (mem_compl.mp ((q5 _ _ _).mp (h ▸ heB)).1) ((q5 _ _ _).mp h0U).1
      apply hsimp eA eB hA0 hB0
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      . exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      . exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
     obtain ⟨colR, c₁, c₂, hR⟩ :=
      ih _ (hcard ▸ zb (by rwa [compl_compl])) G_R none rfl
       (hSideCub hcubic hcutc he₁c he₂c hdisjR)
       (hSide2EC h2ec (by rwa [compl_compl]) hcutc he₁c he₂c hdisjR) hR_simp
     exact zu hcubic hne12 hcut he₁ he₂ hdisjL he₁c he₂c hdisjR h0U hU2 hR
    ·
     have hL_simp : G_L.kl (some ⟨e₀, h0U⟩) :=
      ju hcubic h2ec hsimp honCut hcut he₁ he₂ hdisjL h0U (by omega) hmin
     obtain ⟨colL, c₁, c₂, hL_oth, hL_x, hL_y, hL_blk⟩ :=
      ih _ (hcard ▸ zb hUc) G_L (some ⟨e₀, h0U⟩) rfl
       (hSideCub hcubic hcut he₁ he₂ hdisjL) (hSide2EC h2ec hUc hcut he₁ he₂ hdisjL) hL_simp
     obtain ⟨colR0, hR0, hR0_none⟩ :=
      hThm8 G_R (hSideCub hcubic hcutc he₁c he₂c hdisjR)
       (hSide2EC h2ec (by rwa [compl_compl]) hcutc he₁c he₂c hdisjR) none
     let colR := fun oe => colR0 oe + colL none
     have hR_val : G_R.qw colR := hR0.translate (colL none)
     have hza : ∀ a : Fin 13, 0 + a = a := by decide
     have hR_none : colR none = colL none := by dsimp only [colR]; rw [hR0_none, hza]
     let col : E -> Fin 13 := fun e =>
      if hL : e ∈ G.q4 U then colL (some ⟨e, hL⟩)
      else if hR : e ∈ G.q4 Uᶜ then colR (some ⟨e, hR⟩)
      else colL none
     have hdisj_LR : ∀ e : E, e ∈ G.q4 U -> e ∉ G.q4 Uᶜ := fun e h1 h2 =>
      (mem_compl.mp ((q5 _ _ _).mp h2).1) ((q5 _ _ _).mp h1).1
     have hnc_int : ∀ {S : Finset V} {e : E}, e ∈ G.q2 S -> e ∉ G.q4 S := fun hc hm => by
      rcases (q3 _ _ _).mp hc with ⟨_, hn⟩ | ⟨hn, _⟩
      . exact hn ((q5 _ _ _).mp hm).2
      . exact hn ((q5 _ _ _).mp hm).1
     have he1_nL : e₁ ∉ G.q4 U := hnc_int he₁
     have he1_nR : e₁ ∉ G.q4 Uᶜ := hnc_int he₁c
     have he2_nL : e₂ ∉ G.q4 U := hnc_int he₂
     have he2_nR : e₂ ∉ G.q4 Uᶜ := hnc_int he₂c
     have hcol_e1 : col e₁ = colL none := by dsimp only [col]; rw [dif_neg he1_nL, dif_neg he1_nR]
     have hcol_e2 : col e₂ = colL none := by dsimp only [col]; rw [dif_neg he2_nL, dif_neg he2_nR]
     have hagreeL : ∀ (e : E) (he : e ∈ G.q4 U), col e = colL (some ⟨e, he⟩) := fun e he => by
      dsimp only [col]; rw [dif_pos he]
     have hagreeR : ∀ (e : E) (he : e ∈ G.q4 Uᶜ), col e = colR (some ⟨e, he⟩) := fun e he => by
      dsimp only [col]; rw [dif_neg (fun h => hdisj_LR e h he), dif_pos he]
     have h0_1U : (G.ends e₀).1 ∈ U := ((q5 _ _ _).mp h0U).1
     have h0_2U : (G.ends e₀).2 ∈ U := ((q5 _ _ _).mp h0U).2
     refine ⟨col, c₁, c₂, fun v hv1 hv2 => ?_, ?_, ?_, hL_blk⟩
     .
      by_cases hvU : v ∈ U
      .
       rw [hSideImg hcut he₁ he₂ hdisjL colL col hagreeL hcol_e1 hcol_e2 ⟨v, hvU⟩]
       exact hL_oth ⟨v, hvU⟩ (fun h => hv1 (congrArg Subtype.val h)) (fun h => hv2 (congrArg Subtype.val h))
      .
       have hvUc : v ∈ Uᶜ := mem_compl.mpr hvU
       rw [hSideImg hcutc he₁c he₂c hdisjR colR col hagreeR (hcol_e1.trans hR_none.symm)
        (hcol_e2.trans hR_none.symm) ⟨v, hvUc⟩]
       exact hR_val ⟨v, hvUc⟩
     .
      rw [z3 hcut he₁ he₂ hdisjL h0U colL col hagreeL hcol_e1 hcol_e2 ⟨(G.ends e₀).1, h0_1U⟩]
      exact hL_x
     .
      rw [z3 hcut he₁ he₂ hdisjL h0U colL col hagreeL hcol_e1 hcol_e2 ⟨(G.ends e₀).2, h0_2U⟩]
      exact hL_y
theorem jh {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (G : MG W F) (hcubic : G.qv) (h2ec : G.q7) :
  ∃ col : F -> Fin 13, G.qw col := by
 by_cases hne : Nonempty W
 .
  obtain ⟨v₀⟩ := hne
  have hpos : (G.q0 v₀).Nonempty := Finset.card_pos.mp (by rw [hcubic v₀]; omega)
  obtain ⟨e₀, _⟩ := hpos; obtain ⟨col, hcol, _⟩ := q14 hcubic h2ec e₀; exact ⟨col, hcol⟩
 . refine ⟨fun _ => 0, fun v => False.elim (hne ⟨v⟩)⟩
theorem jv {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
  (G₀ : MG W F) (e₀ : F)
  (hcubic : G₀.qv) (h2ec : G₀.q7) (hsimp : G₀.kl e₀) :
  ∃ (c_h : Fin 13) (col₀ : F -> Fin 13) (c₁ c₂ : Fin 13), G₀.qm e₀ c_h col₀ c₁ c₂ := by
 obtain ⟨col₀, c₁, c₂, hsub⟩ := jw
  (fun {W' F'} _ _ _ _ H e hc h2ecH h3ec hse => by
   by_cases h3c : H.j2
   . exact jj hc h3c e hse 0
   .
    obtain ⟨D⟩ := zn hc h3ec e
    have hodd := zz hc D.hM_pm h3c
    exact q0v hc h2ecH D hodd 0)
  (fun {W' F'} _ _ _ _ H hc h2 e => q14 hc h2 e)
  (fun {W' F'} _ _ _ _ _ hc _ _ _ hcut he₁ he₂ hd => q07 hc hcut he₁ he₂ hd)
  (fun {W' F'} _ _ _ _ _ h2 _ hUc _ _ hcut he₁ he₂ hd => zq h2 hUc hcut he₁ he₂ hd)
  (fun {W' F'} _ _ _ _ _ _ _ _ hcut he₁ he₂ hd colL col h1 h2 h3 u => zg hcut he₁ he₂ hd colL col h1 h2 h3 u)
  (Fintype.card W) G₀ e₀ rfl hcubic h2ec hsimp
 exact ⟨0, col₀, c₁, c₂, hsub⟩
theorem universal_sts13_exact : OMA.S_opg_universal_steiner_triple_systems.HasUniversalSystem 13 :=
 jk
  (fun G _ hc h2 => jh G hc h2)
  (fun B hs h2 hd => jq
   (fun H hc h2' => jh H hc h2')
   (fun G₀ e₀ hc h2' hse => jv G₀ e₀ hc h2' hse)
   B hd hs h2)
end MG
end OMA.STS13
theorem OMA.solution : OMA.R_opg_universal_steiner_triple_systems_R1.H1 :=
 OMA.STS13.MG.universal_sts13_exact
