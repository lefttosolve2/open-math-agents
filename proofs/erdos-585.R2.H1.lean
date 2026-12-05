import OMAReductions.R_erdos_585_R2
import Mathlib

open OMA.S_erdos_585 SimpleGraph Set
open scoped BigOperators

open Classical in
private lemma twin_degree {n : ℕ} {G : SimpleGraph (Fin n)} (h : HasTwinCycles G) :
    ∃ (U : Finset (Fin n)) (P : Fin n → Fin n → Prop), U.Nonempty ∧ Symmetric P ∧
      (∀ v w, P v w → G.Adj v w) ∧ (∀ v w, P v w → v ∈ U ∧ w ∈ U) ∧
      ∀ v ∈ U, (Finset.univ.filter (P v)).card = 4 := by
  obtain ⟨u,v,p,q,hp,hq,hS,hE⟩ := h
  let P (v w : Fin n) := p.toSubgraph.Adj v w ∨ q.toSubgraph.Adj v w
  have ht (x : Fin n) : x ∈ p.support ↔ x ∈ q.support := by
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp hS x
  have supp (x y : Fin n) (hxy : P x y) : x ∈ p.support := by
    obtain hh | hh := hxy
    · exact SimpleGraph.Walk.mem_support_of_adj_toSubgraph hh
    · exact (ht x).mpr (SimpleGraph.Walk.mem_support_of_adj_toSubgraph hh)
  have hs : Symmetric P := fun _ _ h => h.elim (fun he => Or.inl he.symm) (fun he => Or.inr he.symm)
  refine ⟨p.support.toFinset, P, ⟨u, by simp⟩, hs,
    fun x y h => h.elim p.toSubgraph.adj_sub q.toSubgraph.adj_sub,
    fun x y h => ⟨List.mem_toFinset.mpr (supp x y h), List.mem_toFinset.mpr (supp y x (hs h))⟩, ?_⟩
  intro x hx
  have hxp := List.mem_toFinset.mp hx
  have hxq := (ht x).mp hxp
  have hd : Disjoint (p.toSubgraph.neighborSet x) (q.toSubgraph.neighborSet x) := by
    refine Set.disjoint_left.mpr fun y hy hz => ?_
    exact hE ((p.mem_edges_toSubgraph (e := s(x,y))).mp (SimpleGraph.Subgraph.mem_edgeSet.mpr hy))
      ((q.mem_edges_toSubgraph (e := s(x,y))).mp (SimpleGraph.Subgraph.mem_edgeSet.mpr hz))
  have hpc := hp.ncard_neighborSet_toSubgraph_eq_two hxp
  have hqc := hq.ncard_neighborSet_toSubgraph_eq_two hxq
  let F := @Finset.filter (Fin n) (P x) (fun a => Classical.propDecidable (P x a)) Finset.univ
  change F.card = 4
  have heq : (↑F : Set (Fin n)) =
      p.toSubgraph.neighborSet x ∪ q.toSubgraph.neighborSet x := by
    ext y; simp [F, P]
  calc
    _ = (↑F : Set (Fin n)).ncard := (Set.ncard_coe_finset _).symm
    _ = _ := by rw [heq, Set.ncard_union_eq hd, hpc, hqc]

open Classical in
private lemma degree_lift {n k : ℕ} (emb : Fin k ↪ Fin n) (P : Fin n → Prop)
    (h : ∀ w, P w → ∃ z, emb z = w) :
    (Finset.univ.filter (fun z => P (emb z))).card = (Finset.univ.filter P).card := by
  have hh : (Finset.univ.filter (fun z => P (emb z))).map emb = Finset.univ.filter P := by
    ext w
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨z,hz,e⟩ => e ▸ hz, fun hw => by
      obtain ⟨z, rfl⟩ := h w hw
      exact ⟨z, hw, rfl⟩⟩
  rw [← hh, Finset.card_map]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 1900 in
open Classical in
theorem OMA.solution : OMA.R_erdos_585_R2.H1 := by
  intro n N M t u v huv f ℓ hℓ hc
  let S (x y : Fin n) : Prop := ∃ a b, u a = x ∧ v b = y ∧ f a (ℓ b) = b
  let G : SimpleGraph (Fin n) := SimpleGraph.fromRel S
  have cr (x y : Fin n) (h : G.Adj x y) : S x y ∨ S y x := (SimpleGraph.fromRel_adj S x y).mp h |>.2
  have allEdges (a : Fin N) (i : Fin t) : G.Adj (u a) (v (f a i)) :=
    (SimpleGraph.fromRel_adj S _ _).mpr ⟨huv _ _, Or.inl ⟨a,f a i,rfl,rfl,by rw [hℓ]⟩⟩
  have hb : ¬HasTwinCycles G := by
    intro hh
    obtain ⟨U,P,hU,hs,he,hmem,hdeg⟩ := twin_degree hh
    let A : Finset (Fin N) := Finset.univ.filter fun a => u a ∈ U
    let B : Finset (Fin M) := Finset.univ.filter fun b => v b ∈ U
    let X : Finset (Fin N × Fin M) := Finset.univ.filter fun p => P (u p.1) (v p.2)
    have LR (a : Fin N) (w : Fin n) (h : P (u a) w) : ∃ b, v b = w ∧ f a (ℓ b) = b := by
      obtain ⟨a', b, ha', hb, hf⟩ | ⟨a', b, _, hh, _⟩ := cr _ _ (he _ _ h)
      · exact ⟨b,hb,u.injective ha' ▸ hf⟩
      · exact (huv a b hh.symm).elim
    have RL (b : Fin M) (w : Fin n) (h : P (v b) w) : ∃ a, u a = w ∧ f a (ℓ b) = b := by
      obtain ⟨a, b', hh, _, _⟩ | ⟨a,b', ha, hb', hf⟩ := cr _ _ (he _ _ h)
      · exact (huv a b hh).elim
      · exact ⟨a,ha,v.injective hb' ▸ hf⟩
    have hA : A.Nonempty := by
      obtain ⟨w, hw⟩ := hU
      have hW : (Finset.univ.filter (P w)).Nonempty := Finset.card_pos.mp (by rw [hdeg w hw]; decide)
      obtain ⟨z,hz⟩ := hW
      have hp := (Finset.mem_filter.mp hz).2
      obtain ⟨a,b,ha,_,_⟩ | ⟨a,b,ha,_,_⟩ := cr _ _ (he _ _ hp)
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm ▸ hw⟩⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.symm ▸ (hmem w z hp).2⟩⟩
    have hleft (a : Fin N) (ha : a ∈ A) :
        (Finset.univ.filter fun b => P (u a) (v b)).card = 4 := by
      rw [degree_lift v (P (u a)) (fun w h => (LR a w h).elim fun b hb => ⟨b,hb.1⟩)]
      exact hdeg (u a) (Finset.mem_filter.mp ha).2
    have hright (b : Fin M) (hb : b ∈ B) :
        (A.filter fun a => P (u a) (v b)).card = 4 := by
      have hh : (A.filter fun a => P (u a) (v b)) = Finset.univ.filter (fun a => P (v b) (u a)) := by
        ext a
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hs h.2, fun h => ⟨(hmem _ _ h).2, hs h⟩⟩
      rw [hh, degree_lift u (P (v b)) (fun w h => (RL b w h).elim fun a ha => ⟨a,ha.1⟩)]
      exact hdeg (v b) (Finset.mem_filter.mp hb).2
    have hXl : X.card = A.card * 4 := by
      rw [Finset.card_eq_sum_card_fiberwise (s := X) (t := A) (f := Prod.fst) (by
        intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _ _ (Finset.mem_filter.mp hp).2).1⟩)]
      rw [show A.card * 4 = ∑ _i ∈ A, 4 by simp]
      apply Finset.sum_congr rfl
      intro a ha
      calc
        _ = ((Finset.univ.filter fun b => P (u a) (v b)).map ⟨fun b => (a,b), fun _ _ h => congrArg Prod.snd h⟩).card := by
          congr 1; ext p
          rcases p with ⟨x,y⟩
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rintro ⟨h,rfl⟩; exact ⟨y,h,rfl⟩
          · rintro ⟨b,h,e⟩
            change (a,b) = (x,y) at e
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
            exact ⟨h,rfl⟩
        _ = 4 := (Finset.card_map _).trans (hleft a ha)
    have hXr : X.card = B.card * 4 := by
      rw [Finset.card_eq_sum_card_fiberwise (s := X) (t := B) (f := Prod.snd) (by
        intro p hp; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _ _ (Finset.mem_filter.mp hp).2).2⟩)]
      rw [show B.card * 4 = ∑ _i ∈ B, 4 by simp]
      apply Finset.sum_congr rfl
      intro b hb
      calc
        _ = ((A.filter fun a => P (u a) (v b)).map ⟨fun a => (a,b), fun _ _ h => congrArg Prod.fst h⟩).card := by
          congr 1; ext p
          rcases p with ⟨x,y⟩
          simp only [X, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · rintro ⟨h,rfl⟩
            exact ⟨x,⟨(hmem _ _ h).1,h⟩,rfl⟩
          · rintro ⟨a,⟨_,h⟩,e⟩
            change (a,b) = (x,y) at e
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
            exact ⟨h,rfl⟩
        _ = 4 := (Finset.card_map _).trans (hright b hb)
    have bal : A.card = B.card := by omega
    obtain ⟨j, hlo, hhi⟩ := hc A hA
    let Blo := B.filter fun b => (ℓ b).val < j
    let Bmid := B.filter fun b => (ℓ b).val = j
    let Bhi := B.filter fun b => j < (ℓ b).val
    have hlow : 2 * Blo.card ≤ A.card := by
      refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) hlo
      intro b hb
      obtain ⟨hb,hlb⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlb, ?_⟩
      rw [← hright b hb]
      apply Finset.card_le_card
      intro a ha
      obtain ⟨haA,hp⟩ := Finset.mem_filter.mp ha
      obtain ⟨b', hbb, hf⟩ := LR a _ hp
      have heq : b' = b := v.injective hbb
      exact Finset.mem_filter.mpr ⟨haA, heq ▸ hf⟩
    have hhigh : 8 * Bhi.card ≤ A.card := by
      refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) hhi
      intro b hb; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    have hmid : Bmid.card * 4 ≤ A.card := by
      let Y := X.filter fun p => (ℓ p.2).val = j
      have hy (b : Fin M) (hb : b ∈ Bmid) :
          (Y.filter fun p => p.2 = b) = (X.filter fun p => p.2 = b) := by
        ext p
        simp only [Y, Finset.mem_filter]
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · rintro ⟨hp,hpb⟩
          exact ⟨⟨hp,hpb.symm ▸ (Finset.mem_filter.mp hb).2⟩,hpb⟩
      have hYR : Y.card = Bmid.card * 4 := by
        rw [Finset.card_eq_sum_card_fiberwise (s := Y) (t := Bmid) (f := Prod.snd) (by
          intro p hp
          obtain ⟨hx,hj⟩ := Finset.mem_filter.mp hp
          have hb := (hmem _ _ (Finset.mem_filter.mp hx).2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩,hj⟩)]
        rw [show Bmid.card * 4 = ∑ _i ∈ Bmid, 4 by simp]
        apply Finset.sum_congr rfl
        intro b hb
        rw [hy b hb, ← hright b (Finset.mem_filter.mp hb).1]
        -- The right fiber is the image of its set of left neighbors.
        let m : Fin N ↪ (Fin N × Fin M) := ⟨fun a => (a,b), fun _ _ h => congrArg Prod.fst h⟩
        rw [← Finset.card_map m]
        congr 1; ext p; rcases p with ⟨x,y⟩
        simp only [X, A, m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · rintro ⟨h,rfl⟩
          exact ⟨x,⟨(hmem _ _ h).1,h⟩,rfl⟩
        · rintro ⟨a,⟨_,h⟩,e⟩
          change (a,b) = (x,y) at e
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
          exact ⟨h,rfl⟩
      rw [← hYR]
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro p hp
        have hx := (Finset.mem_filter.mp hp).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _ _ (Finset.mem_filter.mp hx).2).1⟩
      · intro p hp q hq heq
        have hpj := (Finset.mem_filter.mp hp).2
        have hqj := (Finset.mem_filter.mp hq).2
        have hp' := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hq' := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        obtain ⟨b,hb,hpb⟩ := LR p.1 _ hp'
        obtain ⟨b',hb',hqb⟩ := LR q.1 _ hq'
        obtain rfl := v.injective hb
        obtain rfl := v.injective hb'
        have heqℓ : ℓ p.2 = ℓ q.2 := Fin.ext (hpj.trans hqj.symm)
        exact Prod.ext heq (hpb.symm.trans (by rw [heq, heqℓ, hqb]))
    have split : B = Blo ∪ Bmid ∪ Bhi := by
      ext b
      simp only [Blo,Bmid,Bhi,Finset.mem_union,Finset.mem_filter]
      constructor
      · intro hb
        rcases lt_trichotomy (ℓ b).val j with h | h | h
        · exact Or.inl (Or.inl ⟨hb,h⟩)
        · exact Or.inl (Or.inr ⟨hb,h⟩)
        · exact Or.inr ⟨hb,h⟩
      · rintro ((h | h) | h) <;> exact h.1
    have hsplit : B.card ≤ Blo.card + Bmid.card + Bhi.card := by
      nth_rw 1 [split]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hpos := Finset.card_pos.mpr hA
    omega
  let e (p : Fin N × Fin t) : Sym2 (Fin n) := s(u p.1, v (f p.1 p.2))
  have he : Function.Injective e := by
    intro a b he
    have h' : (u a.1, v (f a.1 a.2)) = (u b.1, v (f b.1 b.2)) ∨
        (u a.1, v (f a.1 a.2)) = (u b.1, v (f b.1 b.2)).swap :=
      (Sym2.mk_eq_mk_iff (p := (u a.1, v (f a.1 a.2)))
        (q := (u b.1, v (f b.1 b.2)))).mp he
    obtain hh | hh := h' 
    · have h₁ : a.1 = b.1 := u.injective (congrArg Prod.fst hh)
      have h₂ : f a.1 a.2 = f b.1 b.2 := v.injective (congrArg Prod.snd hh)
      exact Prod.ext h₁ (by rw [← hℓ a.1 a.2, ← hℓ b.1 b.2, h₂])
    · exact (huv a.1 (f b.1 b.2) (congrArg Prod.fst hh)).elim
  have he' (p : Fin N × Fin t) : e p ∈ G.edgeSet := (SimpleGraph.mem_edgeSet G).mpr (allEdges _ _)
  have hh : N * t ≤ G.edgeSet.ncard := by
    let T : Finset (Sym2 (Fin n)) := Finset.univ.map ⟨e,he⟩
    have hT : T.card = N * t := by simp [T, Fintype.card_prod]
    rw [← hT, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (by intro z hz; obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hz; exact he' p)
  refine hh.trans (le_csSup ?_ ⟨G,rfl,hb⟩)
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro m ⟨G',rfl,_⟩
  simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card G'.edgeSet
