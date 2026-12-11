import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R6

-- Problem: opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R6.H1
-- Credit: @zhongyuhaole

namespace OMA.R6H1Proof

open SimpleGraph Finset OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees

section Helpers

private lemma isTree_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsTree ↔ H.IsTree := by
  constructor
  · intro h
    haveI : Nonempty W := h.connected.nonempty.map e
    refine ⟨?_, ?_⟩
    · refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := h.connected (e.symm a) (e.symm b)
      have hw : H.Reachable (e (e.symm a)) (e (e.symm b)) := w.map e.toHom |>.reachable
      simpa using hw
    · intro a c hc
      let c' := c.map e.symm.toHom
      have hc' : c'.IsCycle := hc.map e.symm.injective
      exact h.isAcyclic c' hc'
  · intro h
    haveI : Nonempty V := h.connected.nonempty.map e.symm
    refine ⟨?_, ?_⟩
    · refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := h.connected (e a) (e b)
      have hw : G.Reachable (e.symm (e a)) (e.symm (e b)) := w.map e.symm.toHom |>.reachable
      simpa using hw
    · intro a c hc
      let c' := c.map e.toHom
      have hc' : c'.IsCycle := hc.map e.injective
      exact h.isAcyclic c' hc'

private lemma edgeSet_fromEdgeSet_of_not_isDiag {V : Type*} {S : Set (Sym2 V)}
    (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    (SimpleGraph.fromEdgeSet S).edgeSet = S := by
  ext e
  simp only [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
  exact ⟨fun h => h.1, fun h => ⟨h, hS e h⟩⟩

private lemma isAcyclic_of_inj_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (hH : H.IsAcyclic) : G.IsAcyclic := by
  intro a c hc
  exact hH (c.map f) (hc.map hf)

private lemma walk_map_reachable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b : V, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    {x y : V} (w : G.Walk x y) : H.Reachable (f x) (f y) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w' ih =>
    rcases hf a b hab with heq | hadj
    · rw [heq]; exact ih
    · exact hadj.reachable.trans ih

private lemma walk_preserves_reach_or {V : Type*} {T : Set (Sym2 V)} {u v a b : V}
    (w : (SimpleGraph.fromEdgeSet (insert s(u, v) T)).Walk a b) :
    ((SimpleGraph.fromEdgeSet T).Reachable u a ∨ (SimpleGraph.fromEdgeSet T).Reachable v a) →
    ((SimpleGraph.fromEdgeSet T).Reachable u b ∨ (SimpleGraph.fromEdgeSet T).Reachable v b) := by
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
    · have hadj : (SimpleGraph.fromEdgeSet T).Adj x y := by
        rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩
      exact hx.elim (fun h => Or.inl (h.trans hadj.reachable))
        (fun h => Or.inr (h.trans hadj.reachable))

private lemma numSpanningTrees_and_twoForest_transfer {V : Type*} [Fintype V]
    (C : SimpleGraph V) (u v : V) (huv : u ≠ v) (hnot : ¬ C.Adj u v) :
    ∃ (G' : SimpleGraph (Fin (Fintype.card V))) (u' v' : Fin (Fintype.card V)),
      u' ≠ v' ∧ ¬ G'.Adj u' v' ∧
      numSpanningTrees G' =
        {T : Set (Sym2 V) | T ⊆ C.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}.ncard ∧
      {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ G'.edgeSet ∧ s(u', v') ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u', v') F)).IsTree}.ncard =
        {F : Set (Sym2 V) | F ⊆ C.edgeSet ∧ s(u, v) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := C.comap e.symm
  refine ⟨G', e u, e v, e.injective.ne huv, ?_, ?_, ?_⟩
  · intro hadj
    apply hnot
    simpa [G'] using hadj
  · unfold numSpanningTrees
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hmem_map : ∀ T : Set (Sym2 V), T ⊆ C.edgeSet →
        Sym2.map e '' T ⊆ G'.edgeSet := by
      intro T hT x hx
      obtain ⟨y, hy, rfl⟩ := hx
      induction y using Sym2.ind with
      | _ a b =>
        have hab : C.Adj a b := hT hy
        show C.Adj (e.symm (e a)) (e.symm (e b))
        simpa using hab
    have hiso : ∀ T : Set (Sym2 V),
        SimpleGraph.fromEdgeSet T ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' T) := by
      intro T
      refine { toEquiv := e, map_rel_iff' := ?_ }
      intro a b
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image]
      constructor
      · rintro ⟨⟨y, hy, hy_eq⟩, hne⟩
        have hye : y = s(a, b) := Sym2.map.injective e.injective (by simpa [Sym2.map_mk] using hy_eq)
        subst hye
        exact ⟨hy, fun h => hne (congrArg e h)⟩
      · rintro ⟨hab, hne⟩
        exact ⟨⟨s(a, b), hab, by simp⟩, fun h => hne (e.injective h)⟩
    let toFun : {T : Set (Sym2 V) | T ⊆ C.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} →
        {T : Set (Sym2 (Fin (Fintype.card V))) | T ⊆ G'.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree} :=
      fun ⟨T, hT, hTr⟩ => ⟨Sym2.map e '' T, hmem_map T hT, (isTree_iso (hiso T)).mp hTr⟩
    refine (Fintype.card_of_bijective (f := toFun) ⟨?_, ?_⟩).symm
    · rintro ⟨T₁, _, _⟩ ⟨T₂, _, _⟩ h
      apply Subtype.ext
      exact (Set.image_injective.mpr (Sym2.map.injective e.injective)) (congrArg Subtype.val h)
    · rintro ⟨T', hT', hTr'⟩
      let T : Set (Sym2 V) := Sym2.map e.symm '' T'
      have hmap : Sym2.map e '' T = T' := by
        ext x
        simp only [T, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hy
        · intro hx; exact ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
      have hT_sub : T ⊆ C.edgeSet := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := hx
        induction y using Sym2.ind with
        | _ a b => exact (hT' hy : G'.Adj a b)
      exact ⟨⟨T, hT_sub, (isTree_iso (hiso T)).mpr (hmap ▸ hTr')⟩, Subtype.ext hmap⟩
  · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hmem_map : ∀ F : Set (Sym2 V), F ⊆ C.edgeSet →
        Sym2.map e '' F ⊆ G'.edgeSet := by
      intro F hF x hx
      obtain ⟨y, hy, rfl⟩ := hx
      induction y using Sym2.ind with
      | _ a b => exact show C.Adj (e.symm (e a)) (e.symm (e b)) by simpa using (hF hy)
    have hiso : ∀ S : Set (Sym2 V),
        SimpleGraph.fromEdgeSet S ≃g SimpleGraph.fromEdgeSet (Sym2.map e '' S) := by
      intro S
      refine { toEquiv := e, map_rel_iff' := ?_ }
      intro a b
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_image]
      constructor
      · rintro ⟨⟨y, hy, hy_eq⟩, hne⟩
        have hye : y = s(a, b) := Sym2.map.injective e.injective (by simpa [Sym2.map_mk] using hy_eq)
        subst hye
        exact ⟨hy, fun h => hne (congrArg e h)⟩
      · rintro ⟨hab, hne⟩
        exact ⟨⟨s(a, b), hab, by simp⟩, fun h => hne (e.injective h)⟩
    let toFun : {F : Set (Sym2 V) | F ⊆ C.edgeSet ∧ s(u, v) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree} →
        {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ G'.edgeSet ∧ s(e u, e v) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(e u, e v) F)).IsTree} := by
      rintro ⟨F, hF, hnotF, hTr⟩
      refine ⟨Sym2.map e '' F, hmem_map F hF, ?_, ?_⟩
      · intro hmem
        obtain ⟨y, hy, hy_eq⟩ := hmem
        have hye : y = s(u, v) := Sym2.map.injective e.injective (by simpa [Sym2.map_mk] using hy_eq)
        exact hnotF (hye ▸ hy)
      · have himg : Sym2.map e '' insert s(u, v) F = insert s(e u, e v) (Sym2.map e '' F) := by
          rw [Set.image_insert_eq, Sym2.map_mk]
        exact himg ▸ ((isTree_iso (hiso (insert s(u, v) F))).mp hTr)
    refine (Fintype.card_of_bijective (f := toFun) ⟨?_, ?_⟩).symm
    · rintro ⟨F₁, _, _, _⟩ ⟨F₂, _, _, _⟩ h
      apply Subtype.ext
      exact (Set.image_injective.mpr (Sym2.map.injective e.injective)) (congrArg Subtype.val h)
    · rintro ⟨F', hF', hnot', hTr'⟩
      let F : Set (Sym2 V) := Sym2.map e.symm '' F'
      have hmap : Sym2.map e '' F = F' := by
        ext x
        simp only [F, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hy
        · intro hx; exact ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
      have hF_sub : F ⊆ C.edgeSet := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := hx
        induction y using Sym2.ind with
        | _ a b => exact show C.Adj (e.symm a) (e.symm b) from hF' hy
      have hnotF : s(u, v) ∉ F := by
        intro hmem
        apply hnot'
        rw [← hmap]
        exact ⟨s(u, v), hmem, by simp [Sym2.map_mk]⟩
      have himg : Sym2.map e '' insert s(u, v) F = insert s(e u, e v) F' := by
        rw [Set.image_insert_eq, hmap, Sym2.map_mk]
      exact ⟨⟨F, hF_sub, hnotF, (isTree_iso (hiso (insert s(u, v) F))).mpr (himg ▸ hTr')⟩,
        Subtype.ext hmap⟩

end Helpers

section ParallelGlue

variable {k₁ k₂ : ℕ} (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
  (u₁ v₁ : Fin k₁) (u₂ v₂ : Fin k₂)

private abbrev ParV (k₁ k₂ : ℕ) (u₂ v₂ : Fin k₂) : Type :=
  Fin k₁ ⊕ {z : Fin k₂ // z ≠ u₂ ∧ z ≠ v₂}

private lemma card_parV (k₁ k₂ : ℕ) {u₂ v₂ : Fin k₂} (huv₂ : u₂ ≠ v₂) :
    Nat.card (ParV k₁ k₂ u₂ v₂) + 2 = k₁ + k₂ := by
  have hcard_eq : Fintype.card (ParV k₁ k₂ u₂ v₂) =
      Fintype.card (Fin k₁ ⊕ {z : Fin k₂ // z ≠ u₂ ∧ z ≠ v₂}) :=
    Fintype.card_congr (Equiv.refl _)
  have hk₂ : Fintype.card {z : Fin k₂ // z ≠ u₂ ∧ z ≠ v₂} + 2 = k₂ := by
    have hsub := Fintype.card_subtype_compl (fun z : Fin k₂ => z = u₂ ∨ z = v₂)
    have htwo : Fintype.card {z : Fin k₂ // z = u₂ ∨ z = v₂} = 2 := by
      have heq : {z : Fin k₂ // z = u₂ ∨ z = v₂} ≃ Fin 2 :=
        { toFun := fun ⟨z, hz⟩ => if z = u₂ then 0 else 1
          invFun := fun i => if i = 0 then ⟨u₂, Or.inl rfl⟩ else ⟨v₂, Or.inr rfl⟩
          left_inv := by
            rintro ⟨z, rfl | rfl⟩
            · simp
            · simp [huv₂.symm]
          right_inv := by
            intro i
            fin_cases i
            · simp
            · simp [huv₂.symm] }
      rw [Fintype.card_congr heq, Fintype.card_fin]
    rw [Fintype.card_fin, htwo] at hsub
    have hcompl : {z : Fin k₂ // z ≠ u₂ ∧ z ≠ v₂} ≃ {z : Fin k₂ // ¬(z = u₂ ∨ z = v₂)} :=
      Equiv.subtypeEquivRight (fun z => not_or.symm)
    rw [Fintype.card_congr hcompl, hsub]
    have hge2 : 2 ≤ k₂ := by
      let f : Fin 2 → Fin k₂ := fun i => if i = 0 then u₂ else v₂
      have hf : Function.Injective f := by
        intro a b h
        fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
        · exact absurd h huv₂
        · exact absurd h.symm huv₂
      simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hf
    omega
  rw [Nat.card_eq_fintype_card, hcard_eq, Fintype.card_sum, Fintype.card_fin]
  omega

private def pι₂ (u₁ v₁ : Fin k₁) (u₂ v₂ : Fin k₂) : Fin k₂ → ParV k₁ k₂ u₂ v₂ :=
  fun z => if hu : z = u₂ then Sum.inl u₁ else if hv : z = v₂ then Sum.inl v₁ else Sum.inr ⟨z, hu, hv⟩

private lemma pι₂_inj {u₁ v₁ : Fin k₁} (huv₁ : u₁ ≠ v₁) (u₂ v₂ : Fin k₂) :
    Function.Injective (pι₂ u₁ v₁ u₂ v₂) := by
  intro a b h
  unfold pι₂ at h
  by_cases ha1 : a = u₂ <;> by_cases hb1 : b = u₂
  · exact ha1.trans hb1.symm
  · simp only [ha1, hb1, ↓reduceDIte] at h
    by_cases hb2 : b = v₂
    · simp only [hb2, ↓reduceDIte, Sum.inl.injEq] at h
      exact (huv₁ h).elim
    · simp only [hb2, ↓reduceDIte] at h
      exact (Sum.inl_ne_inr h).elim
  · simp only [ha1, hb1, ↓reduceDIte] at h
    by_cases ha2 : a = v₂
    · simp only [ha2, ↓reduceDIte, Sum.inl.injEq] at h
      exact (huv₁ h.symm).elim
    · simp only [ha2, ↓reduceDIte] at h
      exact (Sum.inr_ne_inl h).elim
  · simp only [ha1, hb1, ↓reduceDIte] at h
    by_cases ha2 : a = v₂ <;> by_cases hb2 : b = v₂
    · exact ha2.trans hb2.symm
    · simp only [ha2, hb2, ↓reduceDIte] at h
      exact (Sum.inl_ne_inr h).elim
    · simp only [ha2, hb2, ↓reduceDIte] at h
      exact (Sum.inr_ne_inl h).elim
    · simp only [ha2, hb2, ↓reduceDIte] at h
      exact congrArg Subtype.val (Sum.inr.inj h)

private lemma pι₂_u₂ (u₁ v₁ : Fin k₁) (u₂ v₂ : Fin k₂) :
    pι₂ u₁ v₁ u₂ v₂ u₂ = Sum.inl u₁ := by
  simp [pι₂]

private lemma pι₂_v₂ (u₁ v₁ : Fin k₁) {u₂ v₂ : Fin k₂} (huv₂ : u₂ ≠ v₂) :
    pι₂ u₁ v₁ u₂ v₂ v₂ = Sum.inl v₁ := by
  simp [pι₂, huv₂.symm]

private lemma pι₂_mid (u₁ v₁ : Fin k₁) {u₂ v₂ z : Fin k₂} (hu : z ≠ u₂) (hv : z ≠ v₂) :
    pι₂ u₁ v₁ u₂ v₂ z = Sum.inr ⟨z, hu, hv⟩ := by
  simp [pι₂, hu, hv]

private lemma par_disj_edge {e₁ : Sym2 (Fin k₁)} {e₂ : Sym2 (Fin k₂)}
    (hnot₂ : ¬ G₂.Adj u₂ v₂) (he₂ : e₂ ∈ G₂.edgeSet) :
    Sym2.map Sum.inl e₁ ≠ Sym2.map (pι₂ u₁ v₁ u₂ v₂) e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hcd : G₂.Adj c d := he₂
      have hne_pair : ¬((c = u₂ ∧ d = v₂) ∨ (c = v₂ ∧ d = u₂)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnot₂ hcd
        · exact hnot₂ hcd.symm
      have hex : (c ≠ u₂ ∧ c ≠ v₂) ∨ (d ≠ u₂ ∧ d ≠ v₂) := by
        by_cases hc1 : c = u₂
        · subst c
          by_cases hd1 : d = u₂
          · exact False.elim (G₂.ne_of_adj hcd hd1.symm)
          · by_cases hd2 : d = v₂
            · exact False.elim (hne_pair (Or.inl ⟨rfl, hd2⟩))
            · exact Or.inr ⟨hd1, hd2⟩
        · by_cases hc2 : c = v₂
          · subst c
            by_cases hd1 : d = u₂
            · exact False.elim (hne_pair (Or.inr ⟨rfl, hd1⟩))
            · by_cases hd2 : d = v₂
              · exact False.elim (G₂.ne_of_adj hcd hd2.symm)
              · exact Or.inr ⟨hd1, hd2⟩
          · exact Or.inl ⟨hc1, hc2⟩
      intro h
      have h' : s((Sum.inl a : ParV k₁ k₂ u₂ v₂), (Sum.inl b : ParV k₁ k₂ u₂ v₂)) =
          s(pι₂ u₁ v₁ u₂ v₂ c, pι₂ u₁ v₁ u₂ v₂ d) := h
      rcases hex with ⟨hc1, hc2⟩ | ⟨hd1, hd2⟩
      · rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [pι₂_mid u₁ v₁ hc1 hc2] at h1; cases h1
        · rw [pι₂_mid u₁ v₁ hc1 hc2] at h2; cases h2
      · rcases Sym2.eq_iff.mp h' with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [pι₂_mid u₁ v₁ hd1 hd2] at h2; cases h2
        · rw [pι₂_mid u₁ v₁ hd1 hd2] at h1; cases h1

private noncomputable def parGraph : SimpleGraph (ParV k₁ k₂ u₂ v₂) :=
  SimpleGraph.fromEdgeSet
    ((Sym2.map Sum.inl '' G₁.edgeSet) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' G₂.edgeSet))

private lemma parGraph_not_adj (hnot₁ : ¬ G₁.Adj u₁ v₁) (hnot₂ : ¬ G₂.Adj u₂ v₂) :
    ¬ (parGraph G₁ G₂ u₁ v₁ u₂ v₂).Adj (Sum.inl u₁) (Sum.inl v₁) := by
  intro hadj
  rw [parGraph, SimpleGraph.fromEdgeSet_adj] at hadj
  rcases hadj.1 with ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩
  · have : e₁ = s(u₁, v₁) := Sym2.map.injective Sum.inl_injective (by simpa [Sym2.map_mk] using heq)
    subst this
    exact hnot₁ he₁
  · exact par_disj_edge (G₂ := G₂) (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂)
      (e₁ := s(u₁, v₁)) hnot₂ he₂ (by simpa [Sym2.map_mk] using heq.symm)

private lemma par_not_diag_left {S₁ : Set (Sym2 (Fin k₁))} (hS₁ : S₁ ⊆ G₁.edgeSet) :
    ∀ e ∈ S₁, ¬ e.IsDiag := by
  intro e he
  induction e using Sym2.ind with
  | _ a b => simpa [Sym2.mk_isDiag_iff] using G₁.ne_of_adj (hS₁ he)

private lemma par_not_diag_right {S₂ : Set (Sym2 (Fin k₂))} (hS₂ : S₂ ⊆ G₂.edgeSet) :
    ∀ e ∈ S₂, ¬ e.IsDiag := by
  intro e he
  induction e using Sym2.ind with
  | _ a b => simpa [Sym2.mk_isDiag_iff] using G₂.ne_of_adj (hS₂ he)

private lemma par_not_diag_union {S₁ : Set (Sym2 (Fin k₁))} {S₂ : Set (Sym2 (Fin k₂))}
    (huv₁ : u₁ ≠ v₁) (hS₁ : S₁ ⊆ G₁.edgeSet) (hS₂ : S₂ ⊆ G₂.edgeSet) :
    ∀ e ∈ (Sym2.map Sum.inl '' S₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂), ¬ e.IsDiag := by
  intro e he
  rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · induction x using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G₁.ne_of_adj (hS₁ hx)
      simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using fun h => hab (by cases h; rfl)
  · induction x using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G₂.ne_of_adj (hS₂ hx)
      simpa [Sym2.map_mk, Sym2.mk_isDiag_iff] using fun h => hab (pι₂_inj huv₁ u₂ v₂ h)

private lemma par_decomp {S : Set (Sym2 (ParV k₁ k₂ u₂ v₂))}
    (hS : S ⊆ (parGraph G₁ G₂ u₁ v₁ u₂ v₂).edgeSet) :
    ∃ (S₁ : Set (Sym2 (Fin k₁))) (S₂ : Set (Sym2 (Fin k₂))),
      S₁ ⊆ G₁.edgeSet ∧ S₂ ⊆ G₂.edgeSet ∧
      S = (Sym2.map Sum.inl '' S₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂) := by
  let S₁ : Set (Sym2 (Fin k₁)) := {e ∈ G₁.edgeSet | Sym2.map Sum.inl e ∈ S}
  let S₂ : Set (Sym2 (Fin k₂)) := {e ∈ G₂.edgeSet | Sym2.map (pι₂ u₁ v₁ u₂ v₂) e ∈ S}
  refine ⟨S₁, S₂, fun _ h => h.1, fun _ h => h.1, ?_⟩
  ext e
  constructor
  · intro he
    have he' := hS he
    rw [parGraph, SimpleGraph.edgeSet_fromEdgeSet] at he'
    rcases he'.1 with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, he⟩, rfl⟩
    · exact Or.inr ⟨x, ⟨hx, he⟩, rfl⟩
  · rintro (⟨x, ⟨_, hx⟩, rfl⟩ | ⟨x, ⟨_, hx⟩, rfl⟩) <;> exact hx

private lemma par_union_ncard {S₁ : Set (Sym2 (Fin k₁))} {S₂ : Set (Sym2 (Fin k₂))}
    (huv₁ : u₁ ≠ v₁) (hnot₂ : ¬ G₂.Adj u₂ v₂) (hS₁ : S₁ ⊆ G₁.edgeSet) (hS₂ : S₂ ⊆ G₂.edgeSet) :
    ((Sym2.map Sum.inl '' S₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂)).ncard =
      S₁.ncard + S₂.ncard := by
  have hdisj : Disjoint (Sym2.map Sum.inl '' S₁) (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, he₂, heq⟩
    exact par_disj_edge (G₂ := G₂) (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂)
      hnot₂ (hS₂ he₂) heq.symm
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective (pι₂_inj huv₁ u₂ v₂))]

private def parLeftEdges (G₁ : SimpleGraph (Fin k₁)) (u₂ v₂ : Fin k₂)
    (S : Set (Sym2 (ParV k₁ k₂ u₂ v₂))) : Set (Sym2 (Fin k₁)) :=
  {e ∈ G₁.edgeSet | Sym2.map Sum.inl e ∈ S}

private def parRightEdges (G₂ : SimpleGraph (Fin k₂)) (u₁ v₁ : Fin k₁) (u₂ v₂ : Fin k₂)
    (S : Set (Sym2 (ParV k₁ k₂ u₂ v₂))) : Set (Sym2 (Fin k₂)) :=
  {e ∈ G₂.edgeSet | Sym2.map (pι₂ u₁ v₁ u₂ v₂) e ∈ S}

private lemma parLeftEdges_union (hnot₂ : ¬ G₂.Adj u₂ v₂)
    {S₁ : Set (Sym2 (Fin k₁))} {S₂ : Set (Sym2 (Fin k₂))}
    (hS₁ : S₁ ⊆ G₁.edgeSet) (hS₂ : S₂ ⊆ G₂.edgeSet) :
    parLeftEdges G₁ u₂ v₂ ((Sym2.map Sum.inl '' S₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂)) = S₁ := by
  ext e
  simp only [parLeftEdges, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩⟩
    · exact (Sym2.map.injective Sum.inl_injective heq) ▸ he₁
    · exact False.elim (par_disj_edge (G₂ := G₂) (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂)
        hnot₂ (hS₂ he₂) heq.symm)
  · intro he
    exact ⟨hS₁ he, Or.inl ⟨e, he, rfl⟩⟩

private lemma parRightEdges_union (huv₁ : u₁ ≠ v₁) (hnot₂ : ¬ G₂.Adj u₂ v₂)
    {S₁ : Set (Sym2 (Fin k₁))} {S₂ : Set (Sym2 (Fin k₂))}
    (hS₂ : S₂ ⊆ G₂.edgeSet) :
    parRightEdges G₂ u₁ v₁ u₂ v₂ ((Sym2.map Sum.inl '' S₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂)) = S₂ := by
  ext e
  simp only [parRightEdges, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨heG₂, ⟨e₁, _, heq⟩ | ⟨e₂, he₂, heq⟩⟩
    · exact False.elim (par_disj_edge (G₂ := G₂) (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂)
        hnot₂ heG₂ heq)
    · exact (Sym2.map.injective (pι₂_inj huv₁ u₂ v₂) heq) ▸ he₂
  · intro he
    exact ⟨hS₂ he, Or.inr ⟨e, he, rfl⟩⟩

private lemma par_twoForest_iff (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hnot₁ : ¬ G₁.Adj u₁ v₁) (hnot₂ : ¬ G₂.Adj u₂ v₂)
    {S₁ : Set (Sym2 (Fin k₁))} {S₂ : Set (Sym2 (Fin k₂))}
    (hS₁ : S₁ ⊆ G₁.edgeSet) (hS₂ : S₂ ⊆ G₂.edgeSet) :
    let F := (Sym2.map Sum.inl '' S₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂)
    (s(Sum.inl u₁, Sum.inl v₁) ∉ F ∧ (SimpleGraph.fromEdgeSet (insert s(Sum.inl u₁, Sum.inl v₁) F)).IsTree) ↔
      (s(u₁, v₁) ∉ S₁ ∧ (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) S₁)).IsTree) ∧
      (s(u₂, v₂) ∉ S₂ ∧ (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) S₂)).IsTree) := by
  intro F
  let u' : ParV k₁ k₂ u₂ v₂ := Sum.inl u₁
  let v' : ParV k₁ k₂ u₂ v₂ := Sum.inl v₁
  have huv' : u' ≠ v' := fun h => huv₁ (Sum.inl.inj h)
  have hnot_F : s(u', v') ∉ F := by
    rintro (⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩)
    · have h1 : e₁ = s(u₁, v₁) := Sym2.map.injective Sum.inl_injective (by simpa [u', v', Sym2.map_mk] using heq)
      have hm1 : e₁ ∈ G₁.edgeSet := hS₁ he₁
      rw [h1] at hm1
      exact hnot₁ hm1
    · exact par_disj_edge (G₂ := G₂) (u₁ := u₁) (v₁ := v₁) (u₂ := u₂) (v₂ := v₂)
        (e₁ := s(u₁, v₁)) hnot₂ (hS₂ he₂) (by simpa [u', v', Sym2.map_mk] using heq.symm)
  have hnot_S₁ : s(u₁, v₁) ∉ S₁ := fun h => hnot₁ (hS₁ h)
  have hnot_S₂ : s(u₂, v₂) ∉ S₂ := fun h => hnot₂ (hS₂ h)
  let H' := SimpleGraph.fromEdgeSet (insert s(u', v') F)
  let H₁' := SimpleGraph.fromEdgeSet (insert s(u₁, v₁) S₁)
  let H₂' := SimpleGraph.fromEdgeSet (insert s(u₂, v₂) S₂)
  let hom₁ : H₁' →g H' :=
    { toFun := Sum.inl
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        refine ⟨?_, fun h => hab.2 (Sum.inl.inj h)⟩
        rcases hab.1 with heq | hmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Set.mem_insert _ _
          · rw [Sym2.eq_swap]; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨s(a, b), hmem, by simp [Sym2.map_mk]⟩) }
  let hom₂ : H₂' →g H' :=
    { toFun := pι₂ u₁ v₁ u₂ v₂
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        refine ⟨?_, fun h => hab.2 (pι₂_inj huv₁ u₂ v₂ h)⟩
        rcases hab.1 with heq | hmem
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [pι₂_u₂, pι₂_v₂ u₁ v₁ huv₂]; exact Set.mem_insert _ _
          · rw [pι₂_u₂, pι₂_v₂ u₁ v₁ huv₂, Sym2.eq_swap]; exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inr ⟨s(a, b), hmem, by simp [Sym2.map_mk]⟩) }
  let π₁ : ParV k₁ k₂ u₂ v₂ → Fin k₁ := Sum.elim id (fun _ => u₁)
  let π₂ : ParV k₁ k₂ u₂ v₂ → Fin k₂ := fun x =>
    match x with
    | Sum.inl a => if a = v₁ then v₂ else u₂
    | Sum.inr z => z.1
  have hπ₂_pι₂ : ∀ z : Fin k₂, π₂ (pι₂ u₁ v₁ u₂ v₂ z) = z := by
    intro z
    by_cases hz1 : z = u₂
    · simp [π₂, pι₂, hz1, huv₁]
    · by_cases hz2 : z = v₂
      · simp [π₂, pι₂, hz2, huv₂.symm]
      · simp [π₂, pι₂, hz1, hz2]
  have hproj₁ : ∀ a b : ParV k₁ k₂ u₂ v₂, H'.Adj a b → π₁ a = π₁ b ∨ H₁'.Adj (π₁ a) (π₁ b) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with heq | ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; rw [SimpleGraph.fromEdgeSet_adj]
        have hpi : π₁ u' = u₁ ∧ π₁ v' = v₁ := by simp [π₁, u', v']
        rw [hpi.1, hpi.2]; exact ⟨Set.mem_insert _ _, huv₁⟩
      · right; rw [SimpleGraph.fromEdgeSet_adj]
        have hpi : π₁ u' = u₁ ∧ π₁ v' = v₁ := by simp [π₁, u', v']
        rw [hpi.1, hpi.2, Sym2.eq_swap]; exact ⟨Set.mem_insert _ _, huv₁.symm⟩
    · induction e₁ using Sym2.ind with
      | _ x y =>
        have heq' : s((Sum.inl x : ParV k₁ k₂ u₂ v₂), (Sum.inl y : ParV k₁ k₂ u₂ v₂)) = s(a, b) := heq
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert_of_mem _ he₁, fun h => hab.2 (congrArg Sum.inl h)⟩
        · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert_of_mem _ (Sym2.eq_swap ▸ he₁), fun h => hab.2 (congrArg Sum.inl h)⟩
    · induction e₂ using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        have hmem_uv : ∀ z : Fin k₂, π₁ (pι₂ u₁ v₁ u₂ v₂ z) = u₁ ∨ π₁ (pι₂ u₁ v₁ u₂ v₂ z) = v₁ := by
          intro z
          by_cases hz1 : z = u₂
          · simp [π₁, pι₂, hz1]
          · by_cases hz2 : z = v₂ <;> simp [π₁, pι₂, hz1, hz2, huv₂.symm]
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hmem_uv x with hx | hx <;> rcases hmem_uv y with hy | hy <;>
            rw [hx, hy]
          · left; rfl
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₁⟩
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv₁.symm⟩
          · left; rfl
        · rcases hmem_uv y with hy | hy <;> rcases hmem_uv x with hx | hx <;>
            rw [hx, hy]
          · left; rfl
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₁⟩
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv₁.symm⟩
          · left; rfl
  have hproj₂ : ∀ a b : ParV k₁ k₂ u₂ v₂, H'.Adj a b → π₂ a = π₂ b ∨ H₂'.Adj (π₂ a) (π₂ b) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with heq | ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · right; rw [SimpleGraph.fromEdgeSet_adj]
        have hpi : π₂ u' = u₂ ∧ π₂ v' = v₂ := by simp [π₂, u', v', huv₁]
        rw [hpi.1, hpi.2]; exact ⟨Set.mem_insert _ _, huv₂⟩
      · right; rw [SimpleGraph.fromEdgeSet_adj]
        have hpi : π₂ u' = u₂ ∧ π₂ v' = v₂ := by simp [π₂, u', v', huv₁]
        rw [hpi.1, hpi.2, Sym2.eq_swap]; exact ⟨Set.mem_insert _ _, huv₂.symm⟩
    · induction e₁ using Sym2.ind with
      | _ x y =>
        have heq' : s((Sum.inl x : ParV k₁ k₂ u₂ v₂), (Sum.inl y : ParV k₁ k₂ u₂ v₂)) = s(a, b) := heq
        have hmem_uv : ∀ z : Fin k₁, π₂ (Sum.inl z) = u₂ ∨ π₂ (Sum.inl z) = v₂ := by
          intro z; by_cases hz : z = v₁ <;> simp [π₂, hz]
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hmem_uv x with hx | hx <;> rcases hmem_uv y with hy | hy <;> rw [hx, hy]
          · left; rfl
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₂⟩
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv₂.symm⟩
          · left; rfl
        · rcases hmem_uv y with hy | hy <;> rcases hmem_uv x with hx | hx <;> rw [hx, hy]
          · left; rfl
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₂⟩
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv₂.symm⟩
          · left; rfl
    · induction e₂ using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [hπ₂_pι₂, hπ₂_pι₂, SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert_of_mem _ he₂, G₂.ne_of_adj (hS₂ he₂)⟩
        · right; rw [hπ₂_pι₂, hπ₂_pι₂, SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert_of_mem _ (Sym2.eq_swap ▸ he₂), (G₂.ne_of_adj (hS₂ he₂)).symm⟩
  constructor
  · rintro ⟨_, htr⟩
    refine ⟨⟨hnot_S₁, ⟨?_, isAcyclic_of_inj_hom hom₁ Sum.inl_injective htr.isAcyclic⟩⟩,
            ⟨hnot_S₂, ⟨?_, isAcyclic_of_inj_hom hom₂ (pι₂_inj huv₁ u₂ v₂) htr.isAcyclic⟩⟩⟩
    · have : Nonempty (Fin k₁) := ⟨u₁⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := htr.connected (Sum.inl a) (Sum.inl b)
      exact walk_map_reachable π₁ hproj₁ w
    · have : Nonempty (Fin k₂) := ⟨u₂⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := htr.connected (pι₂ u₁ v₁ u₂ v₂ a) (pι₂ u₁ v₁ u₂ v₂ b)
      have hr := walk_map_reachable π₂ hproj₂ w
      rwa [hπ₂_pι₂, hπ₂_pι₂] at hr
  · rintro ⟨⟨_, htr₁⟩, ⟨_, htr₂⟩⟩
    refine ⟨hnot_F, ?_⟩
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have : Nonempty (ParV k₁ k₂ u₂ v₂) := ⟨u'⟩
      have hreach_u : ∀ x : ParV k₁ k₂ u₂ v₂, H'.Reachable u' x := by
        intro x
        cases x with
        | inl a => exact (htr₁.connected u₁ a).some.map hom₁ |>.reachable
        | inr z =>
          have hr : H'.Reachable (pι₂ u₁ v₁ u₂ v₂ u₂) (pι₂ u₁ v₁ u₂ v₂ z.1) :=
            (htr₂.connected u₂ z.1).some.map hom₂ |>.reachable
          rwa [pι₂_u₂, pι₂_mid u₁ v₁ z.2.1 z.2.2] at hr
      exact ⟨fun a b => (hreach_u a).symm.trans (hreach_u b)⟩
    · have hnd_union := par_not_diag_union G₁ G₂ u₁ v₁ u₂ v₂ huv₁ hS₁ hS₂
      have hnd_F : ∀ e ∈ insert s(u', v') F, ¬ e.IsDiag := by
        intro e he
        rcases he with rfl | he'
        · simpa [Sym2.mk_isDiag_iff] using huv'
        · exact hnd_union e he'
      have hnd_1 : ∀ e ∈ insert s(u₁, v₁) S₁, ¬ e.IsDiag := by
        intro e he; rcases he with rfl | he'
        · simpa [Sym2.mk_isDiag_iff] using huv₁
        · exact par_not_diag_left G₁ hS₁ e he'
      have hnd_2 : ∀ e ∈ insert s(u₂, v₂) S₂, ¬ e.IsDiag := by
        intro e he; rcases he with rfl | he'
        · simpa [Sym2.mk_isDiag_iff] using huv₂
        · exact par_not_diag_right G₂ hS₂ e he'
      have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp htr₁).2
      have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp htr₂).2
      rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_1, Nat.card_coe_set_eq,
        Set.ncard_insert_of_notMem hnot_S₁ (Set.toFinite _), Nat.card_eq_fintype_card, Fintype.card_fin] at hc1
      rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_2, Nat.card_coe_set_eq,
        Set.ncard_insert_of_notMem hnot_S₂ (Set.toFinite _), Nat.card_eq_fintype_card, Fintype.card_fin] at hc2
      have hcardV := card_parV k₁ k₂ huv₂
      change H'.edgeSet.ncard + 1 = Nat.card (ParV k₁ k₂ u₂ v₂)
      rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_F,
        Set.ncard_insert_of_notMem hnot_F (Set.toFinite _),
        par_union_ncard G₁ G₂ u₁ v₁ u₂ v₂ huv₁ hnot₂ hS₁ hS₂]
      omega

private lemma par_twoForests_card (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hnot₁ : ¬ G₁.Adj u₁ v₁) (hnot₂ : ¬ G₂.Adj u₂ v₂) :
    {F : Set (Sym2 (ParV k₁ k₂ u₂ v₂)) | F ⊆ (parGraph G₁ G₂ u₁ v₁ u₂ v₂).edgeSet ∧
      s(Sum.inl u₁, Sum.inl v₁) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(Sum.inl u₁, Sum.inl v₁) F)).IsTree}.ncard =
    {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}.ncard *
    {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(u₂, v₂) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}.ncard := by
  classical
  let TF_par := {F : Set (Sym2 (ParV k₁ k₂ u₂ v₂)) | F ⊆ (parGraph G₁ G₂ u₁ v₁ u₂ v₂).edgeSet ∧
    s(Sum.inl u₁, Sum.inl v₁) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(Sum.inl u₁, Sum.inl v₁) F)).IsTree}
  let TF₁ := {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}
  let TF₂ := {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(u₂, v₂) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hsub_par : ∀ F₁ ⊆ G₁.edgeSet, ∀ F₂ ⊆ G₂.edgeSet,
      (Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' F₂) ⊆
        (parGraph G₁ G₂ u₁ v₁ u₂ v₂).edgeSet := by
    intro F₁ hF₁ F₂ hF₂ e he
    rw [parGraph, SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨?_, ?_⟩
    · rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, hF₁ hx, rfl⟩
      · exact Or.inr ⟨x, hF₂ hx, rfl⟩
    · exact par_not_diag_union G₁ G₂ u₁ v₁ u₂ v₂ huv₁ hF₁ hF₂ e he
  let toFun : TF₁ × TF₂ → TF_par := fun ⟨⟨F₁, hF₁, hnot₁', hTr₁⟩, ⟨F₂, hF₂, hnot₂', hTr₂⟩⟩ =>
    ⟨(Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' F₂),
      hsub_par F₁ hF₁ F₂ hF₂,
      ((par_twoForest_iff G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂ hF₁ hF₂).mpr
        ⟨⟨hnot₁', hTr₁⟩, ⟨hnot₂', hTr₂⟩⟩).1,
      ((par_twoForest_iff G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂ hF₁ hF₂).mpr
        ⟨⟨hnot₁', hTr₁⟩, ⟨hnot₂', hTr₂⟩⟩).2⟩
  have hbij : Function.Bijective toFun := by
    constructor
    · rintro ⟨⟨F₁, hF₁, _, _⟩, ⟨F₂, hF₂, _, _⟩⟩ ⟨⟨F₁', hF₁', _, _⟩, ⟨F₂', hF₂', _, _⟩⟩ h
      have hval := congrArg Subtype.val h
      have hL : F₁ = F₁' := by
        have h' := congrArg (parLeftEdges G₁ u₂ v₂) hval
        exact ((parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hF₁ hF₂).symm.trans h').trans
          (parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hF₁' hF₂')
      have hR : F₂ = F₂' := by
        have h' := congrArg (parRightEdges G₂ u₁ v₁ u₂ v₂) hval
        exact ((parRightEdges_union G₂ u₁ v₁ u₂ v₂ huv₁ hnot₂ hF₂).symm.trans h').trans
          (parRightEdges_union G₂ u₁ v₁ u₂ v₂ huv₁ hnot₂ hF₂')
      subst hL; subst hR; rfl
    · rintro ⟨F, hF, hnotF, hTr⟩
      obtain ⟨F₁, F₂, hF₁, hF₂, hFeq⟩ := par_decomp G₁ G₂ u₁ v₁ u₂ v₂ hF
      have hcases := (par_twoForest_iff G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂ hF₁ hF₂).mp
        ⟨hFeq ▸ hnotF, hFeq ▸ hTr⟩
      exact ⟨(⟨F₁, hF₁, hcases.1.1, hcases.1.2⟩, ⟨F₂, hF₂, hcases.2.1, hcases.2.2⟩),
        Subtype.ext hFeq.symm⟩
  rw [← Fintype.card_prod]
  exact (Fintype.card_of_bijective hbij).symm

private lemma par_tree_iff (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hnot₁ : ¬ G₁.Adj u₁ v₁) (hnot₂ : ¬ G₂.Adj u₂ v₂)
    {S₁ : Set (Sym2 (Fin k₁))} {S₂ : Set (Sym2 (Fin k₂))}
    (hS₁ : S₁ ⊆ G₁.edgeSet) (hS₂ : S₂ ⊆ G₂.edgeSet) :
    let T := (Sym2.map Sum.inl '' S₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂)
    (SimpleGraph.fromEdgeSet T).IsTree ↔
      ((SimpleGraph.fromEdgeSet S₁).IsTree ∧
        (s(u₂, v₂) ∉ S₂ ∧ (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) S₂)).IsTree)) ∨
      ((s(u₁, v₁) ∉ S₁ ∧ (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) S₁)).IsTree) ∧
        (SimpleGraph.fromEdgeSet S₂).IsTree) := by
  intro T
  let u' : ParV k₁ k₂ u₂ v₂ := Sum.inl u₁
  let v' : ParV k₁ k₂ u₂ v₂ := Sum.inl v₁
  let H := SimpleGraph.fromEdgeSet T
  let H₁ := SimpleGraph.fromEdgeSet S₁
  let H₂ := SimpleGraph.fromEdgeSet S₂
  let H₁' := SimpleGraph.fromEdgeSet (insert s(u₁, v₁) S₁)
  let H₂' := SimpleGraph.fromEdgeSet (insert s(u₂, v₂) S₂)
  have hnot_S₁ : s(u₁, v₁) ∉ S₁ := fun h => hnot₁ (hS₁ h)
  have hnot_S₂ : s(u₂, v₂) ∉ S₂ := fun h => hnot₂ (hS₂ h)
  let hom₁ : H₁ →g H :=
    { toFun := Sum.inl
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        exact ⟨Or.inl ⟨s(a, b), hab.1, by simp [Sym2.map_mk]⟩, fun h => hab.2 (Sum.inl.inj h)⟩ }
  let hom₂ : H₂ →g H :=
    { toFun := pι₂ u₁ v₁ u₂ v₂
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        exact ⟨Or.inr ⟨s(a, b), hab.1, by simp [Sym2.map_mk]⟩, fun h => hab.2 (pι₂_inj huv₁ u₂ v₂ h)⟩ }
  let π₁ : ParV k₁ k₂ u₂ v₂ → Fin k₁ := Sum.elim id (fun _ => u₁)
  let π₂ : ParV k₁ k₂ u₂ v₂ → Fin k₂ := fun x =>
    match x with
    | Sum.inl a => if a = v₁ then v₂ else u₂
    | Sum.inr z => z.1
  have hπ₂_pι₂ : ∀ z : Fin k₂, π₂ (pι₂ u₁ v₁ u₂ v₂ z) = z := by
    intro z
    by_cases hz1 : z = u₂
    · simp [π₂, pι₂, hz1, huv₁]
    · by_cases hz2 : z = v₂ <;> simp [π₂, pι₂, hz1, hz2, huv₂.symm]
  have hproj₁' : ∀ a b : ParV k₁ k₂ u₂ v₂, H.Adj a b → π₁ a = π₁ b ∨ H₁'.Adj (π₁ a) (π₁ b) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩
    · induction e₁ using Sym2.ind with
      | _ x y =>
        have heq' : s((Sum.inl x : ParV k₁ k₂ u₂ v₂), (Sum.inl y : ParV k₁ k₂ u₂ v₂)) = s(a, b) := heq
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert_of_mem _ he₁, fun h => hab.2 (congrArg Sum.inl h)⟩
        · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert_of_mem _ (Sym2.eq_swap ▸ he₁), fun h => hab.2 (congrArg Sum.inl h)⟩
    · induction e₂ using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        have hmem_uv : ∀ z : Fin k₂, π₁ (pι₂ u₁ v₁ u₂ v₂ z) = u₁ ∨ π₁ (pι₂ u₁ v₁ u₂ v₂ z) = v₁ := by
          intro z
          by_cases hz1 : z = u₂
          · simp [π₁, pι₂, hz1]
          · by_cases hz2 : z = v₂ <;> simp [π₁, pι₂, hz1, hz2, huv₂.symm]
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hmem_uv x with hx | hx <;> rcases hmem_uv y with hy | hy <;> rw [hx, hy]
          · left; rfl
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₁⟩
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv₁.symm⟩
          · left; rfl
        · rcases hmem_uv y with hy | hy <;> rcases hmem_uv x with hx | hx <;> rw [hx, hy]
          · left; rfl
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₁⟩
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv₁.symm⟩
          · left; rfl
  have hproj₂' : ∀ a b : ParV k₁ k₂ u₂ v₂, H.Adj a b → π₂ a = π₂ b ∨ H₂'.Adj (π₂ a) (π₂ b) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩
    · induction e₁ using Sym2.ind with
      | _ x y =>
        have heq' : s((Sum.inl x : ParV k₁ k₂ u₂ v₂), (Sum.inl y : ParV k₁ k₂ u₂ v₂)) = s(a, b) := heq
        have hmem_uv : ∀ z : Fin k₁, π₂ (Sum.inl z) = u₂ ∨ π₂ (Sum.inl z) = v₂ := by
          intro z; by_cases hz : z = v₁ <;> simp [π₂, hz]
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases hmem_uv x with hx | hx <;> rcases hmem_uv y with hy | hy <;> rw [hx, hy]
          · left; rfl
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₂⟩
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv₂.symm⟩
          · left; rfl
        · rcases hmem_uv y with hy | hy <;> rcases hmem_uv x with hx | hx <;> rw [hx, hy]
          · left; rfl
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₂⟩
          · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv₂.symm⟩
          · left; rfl
    · induction e₂ using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [hπ₂_pι₂, hπ₂_pι₂, SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert_of_mem _ he₂, G₂.ne_of_adj (hS₂ he₂)⟩
        · right; rw [hπ₂_pι₂, hπ₂_pι₂, SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert_of_mem _ (Sym2.eq_swap ▸ he₂), (G₂.ne_of_adj (hS₂ he₂)).symm⟩
  have hcard_H : H.edgeSet.ncard = S₁.ncard + S₂.ncard := by
    rw [edgeSet_fromEdgeSet_of_not_isDiag (par_not_diag_union G₁ G₂ u₁ v₁ u₂ v₂ huv₁ hS₁ hS₂),
      par_union_ncard G₁ G₂ u₁ v₁ u₂ v₂ huv₁ hnot₂ hS₁ hS₂]
  have hnd_1 : ∀ e ∈ S₁, ¬ e.IsDiag := par_not_diag_left G₁ hS₁
  have hnd_2 : ∀ e ∈ S₂, ¬ e.IsDiag := par_not_diag_right G₂ hS₂
  have hnd_1' : ∀ e ∈ insert s(u₁, v₁) S₁, ¬ e.IsDiag := by
    intro e he; rcases he with rfl | he'
    · simpa [Sym2.mk_isDiag_iff] using huv₁
    · exact hnd_1 e he'
  have hnd_2' : ∀ e ∈ insert s(u₂, v₂) S₂, ¬ e.IsDiag := by
    intro e he; rcases he with rfl | he'
    · simpa [Sym2.mk_isDiag_iff] using huv₂
    · exact hnd_2 e he'
  constructor
  · intro htr
    have hacyc₁ : H₁.IsAcyclic := isAcyclic_of_inj_hom hom₁ Sum.inl_injective htr.isAcyclic
    have hacyc₂ : H₂.IsAcyclic := isAcyclic_of_inj_hom hom₂ (pι₂_inj huv₁ u₂ v₂) htr.isAcyclic
    have hconn1' : H₁'.Connected := by
      have : Nonempty (Fin k₁) := ⟨u₁⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := htr.connected (Sum.inl a) (Sum.inl b)
      exact walk_map_reachable π₁ hproj₁' w
    have hconn2' : H₂'.Connected := by
      have : Nonempty (Fin k₂) := ⟨u₂⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := htr.connected (pι₂ u₁ v₁ u₂ v₂ a) (pι₂ u₁ v₁ u₂ v₂ b)
      have hr := walk_map_reachable π₂ hproj₂' w
      rwa [hπ₂_pι₂, hπ₂_pι₂] at hr
    have hnot_both : ¬ (H₁.Reachable u₁ v₁ ∧ H₂.Reachable u₂ v₂) := by
      rintro ⟨hr₁, hr₂⟩
      obtain ⟨p₁, hp₁⟩ := hr₁.exists_isPath
      obtain ⟨p₂, hp₂⟩ := hr₂.exists_isPath
      let q₁ := p₁.map hom₁
      let q₂ := p₂.map hom₂
      have hq₁ : q₁.IsPath := hp₁.map Sum.inl_injective
      have hq₂ : q₂.IsPath := hp₂.map (pι₂_inj huv₁ u₂ v₂)
      have hq₂' : (q₂.copy (pι₂_u₂ u₁ v₁ u₂ v₂) (pι₂_v₂ u₁ v₁ huv₂)).IsPath := by
        simpa using hq₂
      have heq_path : q₁ = q₂.copy (pι₂_u₂ u₁ v₁ u₂ v₂) (pι₂_v₂ u₁ v₁ huv₂) :=
        (htr.existsUnique_path u' v').unique hq₁ hq₂'
      -- p₂ has length ≥ 2 because u₂ ≠ v₂ and ¬ G₂.Adj u₂ v₂
      cases p₂ with
      | nil => exact huv₂ rfl
      | @cons a₂ z b₂ ha₂z p₂' =>
        have hz_ne_u₂ : z ≠ u₂ := ha₂z.ne.symm
        have hz_ne_v₂ : z ≠ v₂ := by
          intro hzv
          subst hzv
          rw [SimpleGraph.fromEdgeSet_adj] at ha₂z
          exact hnot_S₂ ha₂z.1
        have hmem_z : Sum.inr ⟨z, hz_ne_u₂, hz_ne_v₂⟩ ∈
            (q₂.copy (pι₂_u₂ u₁ v₁ u₂ v₂) (pι₂_v₂ u₁ v₁ huv₂)).support := by
          have hz_eq : pι₂ u₁ v₁ u₂ v₂ z = Sum.inr ⟨z, hz_ne_u₂, hz_ne_v₂⟩ :=
            pι₂_mid u₁ v₁ hz_ne_u₂ hz_ne_v₂
          rw [← hz_eq]
          simp only [q₂, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map,
            SimpleGraph.Walk.support_cons, List.mem_map, List.mem_cons]
          exact ⟨z, Or.inr (SimpleGraph.Walk.start_mem_support p₂'), rfl⟩
        rw [← heq_path] at hmem_z
        simp only [q₁, SimpleGraph.Walk.support_map, List.mem_map] at hmem_z
        obtain ⟨_, _, hcon⟩ := hmem_z
        exact Sum.inl_ne_inr hcon
    have hor_reach : H₁.Reachable u₁ v₁ ∨ H₂.Reachable u₂ v₂ := by
      by_contra hneither
      rw [not_or] at hneither
      let inCompU : ParV k₁ k₂ u₂ v₂ → Prop := fun x =>
        match x with
        | Sum.inl a => H₁.Reachable u₁ a
        | Sum.inr z => H₂.Reachable u₂ z.1
      have h_pι₂ : ∀ z : Fin k₂, inCompU (pι₂ u₁ v₁ u₂ v₂ z) ↔ H₂.Reachable u₂ z := by
        intro z
        by_cases hz1 : z = u₂
        · subst hz1; simp [inCompU, pι₂_u₂]
        · by_cases hz2 : z = v₂
          · subst hz2
            simp only [inCompU, pι₂_v₂ u₁ v₁ huv₂]
            exact ⟨fun h => False.elim (hneither.1 h), fun h => False.elim (hneither.2 h)⟩
          · simp [inCompU, pι₂_mid u₁ v₁ hz1 hz2]
      have hstep : ∀ a b : ParV k₁ k₂ u₂ v₂, H.Adj a b → (inCompU a ↔ inCompU b) := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        rcases hab.1 with ⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩
        · induction e₁ using Sym2.ind with
          | _ x y =>
            have hxy : H₁.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he₁, G₁.ne_of_adj (hS₁ he₁)⟩
            have heq' : s((Sum.inl x : ParV k₁ k₂ u₂ v₂), (Sum.inl y : ParV k₁ k₂ u₂ v₂)) = s(a, b) := heq
            rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.symm.reachable⟩
            · exact ⟨fun h => h.trans hxy.symm.reachable, fun h => h.trans hxy.reachable⟩
        · induction e₂ using Sym2.ind with
          | _ x y =>
            have hxy : H₂.Adj x y := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he₂, G₂.ne_of_adj (hS₂ he₂)⟩
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [h_pι₂ x, h_pι₂ y]
              exact ⟨fun h => h.trans hxy.reachable, fun h => h.trans hxy.symm.reachable⟩
            · rw [h_pι₂ y, h_pι₂ x]
              exact ⟨fun h => h.trans hxy.symm.reachable, fun h => h.trans hxy.reachable⟩
      have hwalk : ∀ {a b : ParV k₁ k₂ u₂ v₂}, H.Walk a b → (inCompU a → inCompU b) := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons x y z hxy _ ih => intro hx; exact ih ((hstep x y hxy).mp hx)
      obtain ⟨wuv⟩ := htr.connected u' v'
      have hv_in : inCompU v' := hwalk wuv (SimpleGraph.Reachable.refl u₁)
      exact hneither.1 hv_in
    have hcard_eq : S₁.ncard + S₂.ncard + 3 = k₁ + k₂ := by
      have hc := (SimpleGraph.isTree_iff_connected_and_card.mp htr).2
      change H.edgeSet.ncard + 1 = Nat.card (ParV k₁ k₂ u₂ v₂) at hc
      rw [hcard_H] at hc
      have hcv := card_parV k₁ k₂ huv₂
      omega
    rcases hor_reach with hr₁ | hr₂
    · left
      have hnot_r₂ : ¬ H₂.Reachable u₂ v₂ := fun h => hnot_both ⟨hr₁, h⟩
      have hconn₁ : H₁.Connected := by
        have : Nonempty (Fin k₁) := ⟨u₁⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨w⟩ := htr.connected (Sum.inl a) (Sum.inl b)
        have hstep₁ : ∀ x y : ParV k₁ k₂ u₂ v₂, H.Adj x y → H₁.Reachable (π₁ x) (π₁ y) := by
          intro x y hxy
          rcases hproj₁' x y hxy with heq | hadj'
          · rw [heq]
          · rw [SimpleGraph.fromEdgeSet_adj] at hadj'
            rcases hadj'.1 with heq | hmem
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
              · rw [hx1, hy1]; exact hr₁
              · rw [hx1, hy1]; exact hr₁.symm
            · exact (show H₁.Adj (π₁ x) (π₁ y) by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hadj'.2⟩).reachable
        have hw : ∀ {x y : ParV k₁ k₂ u₂ v₂}, H.Walk x y → H₁.Reachable (π₁ x) (π₁ y) := by
          intro x y w'
          induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p q r hpq _ ih => exact (hstep₁ p q hpq).trans ih
        simpa [π₁] using hw w
      have htr₁ : H₁.IsTree := ⟨hconn₁, hacyc₁⟩
      have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp htr₁).2
      rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_1, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hc1
      have htr₂' : H₂'.IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hconn2', ?_⟩
        rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_2', Nat.card_coe_set_eq,
          Set.ncard_insert_of_notMem hnot_S₂ (Set.toFinite _), Nat.card_eq_fintype_card, Fintype.card_fin]
        omega
      exact ⟨htr₁, hnot_S₂, htr₂'⟩
    · right
      have hconn₂ : H₂.Connected := by
        have : Nonempty (Fin k₂) := ⟨u₂⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨w⟩ := htr.connected (pι₂ u₁ v₁ u₂ v₂ a) (pι₂ u₁ v₁ u₂ v₂ b)
        have hstep₂ : ∀ x y : ParV k₁ k₂ u₂ v₂, H.Adj x y → H₂.Reachable (π₂ x) (π₂ y) := by
          intro x y hxy
          rcases hproj₂' x y hxy with heq | hadj'
          · rw [heq]
          · rw [SimpleGraph.fromEdgeSet_adj] at hadj'
            rcases hadj'.1 with heq | hmem
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
              · rw [hx2, hy2]; exact hr₂
              · rw [hx2, hy2]; exact hr₂.symm
            · exact (show H₂.Adj (π₂ x) (π₂ y) by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hadj'.2⟩).reachable
        have hw : ∀ {x y : ParV k₁ k₂ u₂ v₂}, H.Walk x y → H₂.Reachable (π₂ x) (π₂ y) := by
          intro x y w'
          induction w' with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons p q r hpq _ ih => exact (hstep₂ p q hpq).trans ih
        have hr := hw w
        rwa [hπ₂_pι₂, hπ₂_pι₂] at hr
      have htr₂ : H₂.IsTree := ⟨hconn₂, hacyc₂⟩
      have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp htr₂).2
      rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_2, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hc2
      have htr₁' : H₁'.IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hconn1', ?_⟩
        rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_1', Nat.card_coe_set_eq,
          Set.ncard_insert_of_notMem hnot_S₁ (Set.toFinite _), Nat.card_eq_fintype_card, Fintype.card_fin]
        omega
      exact ⟨⟨hnot_S₁, htr₁'⟩, htr₂⟩
  · rintro (⟨htr₁, _, htr₂'⟩ | ⟨⟨_, htr₁'⟩, htr₂⟩)
    · rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · have hreach_inl : ∀ a : Fin k₁, H.Reachable u' (Sum.inl a) := fun a =>
          (htr₁.connected u₁ a).some.map hom₁ |>.reachable
        have huv'_reach : H.Reachable u' v' := hreach_inl v₁
        have hreach_z : ∀ z : Fin k₂, H.Reachable u' (pι₂ u₁ v₁ u₂ v₂ z) := by
          intro z
          obtain ⟨w⟩ := htr₂'.connected u₂ z
          have hor := walk_preserves_reach_or w (Or.inl (SimpleGraph.Reachable.refl u₂))
          rcases hor with huz | hvz
          · have h : H.Reachable (pι₂ u₁ v₁ u₂ v₂ u₂) (pι₂ u₁ v₁ u₂ v₂ z) :=
              huz.some.map hom₂ |>.reachable
            rwa [pι₂_u₂] at h
          · have h : H.Reachable (pι₂ u₁ v₁ u₂ v₂ v₂) (pι₂ u₁ v₁ u₂ v₂ z) :=
              hvz.some.map hom₂ |>.reachable
            rw [pι₂_v₂ u₁ v₁ huv₂] at h
            exact huv'_reach.trans h
        have hreach_all : ∀ x : ParV k₁ k₂ u₂ v₂, H.Reachable u' x := by
          intro x; cases x with
          | inl a => exact hreach_inl a
          | inr z => simpa [pι₂_mid u₁ v₁ z.2.1 z.2.2] using hreach_z z.1
        exact { preconnected := fun a b => (hreach_all a).symm.trans (hreach_all b), nonempty := ⟨u'⟩ }
      · have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp htr₁).2
        have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp htr₂').2
        rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_1, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hc1
        rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_2', Nat.card_coe_set_eq,
          Set.ncard_insert_of_notMem hnot_S₂ (Set.toFinite _), Nat.card_eq_fintype_card, Fintype.card_fin] at hc2
        have hcv := card_parV k₁ k₂ huv₂
        change H.edgeSet.ncard + 1 = Nat.card (ParV k₁ k₂ u₂ v₂)
        rw [hcard_H]
        omega
    · rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · have hreach_inr : ∀ z : Fin k₂, H.Reachable u' (pι₂ u₁ v₁ u₂ v₂ z) := by
          intro z
          have h : H.Reachable (pι₂ u₁ v₁ u₂ v₂ u₂) (pι₂ u₁ v₁ u₂ v₂ z) :=
            (htr₂.connected u₂ z).some.map hom₂ |>.reachable
          rwa [pι₂_u₂] at h
        have huv'_reach : H.Reachable u' v' := by
          have h := hreach_inr v₂
          rwa [pι₂_v₂ u₁ v₁ huv₂] at h
        have hreach_inl : ∀ a : Fin k₁, H.Reachable u' (Sum.inl a) := by
          intro a
          obtain ⟨w⟩ := htr₁'.connected u₁ a
          have hor := walk_preserves_reach_or w (Or.inl (SimpleGraph.Reachable.refl u₁))
          rcases hor with hua | hva
          · exact hua.some.map hom₁ |>.reachable
          · exact huv'_reach.trans (hva.some.map hom₁ |>.reachable)
        have hreach_all : ∀ x : ParV k₁ k₂ u₂ v₂, H.Reachable u' x := by
          intro x; cases x with
          | inl a => exact hreach_inl a
          | inr z => simpa [pι₂_mid u₁ v₁ z.2.1 z.2.2] using hreach_inr z.1
        exact { preconnected := fun a b => (hreach_all a).symm.trans (hreach_all b), nonempty := ⟨u'⟩ }
      · have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp htr₁').2
        have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp htr₂).2
        rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_1', Nat.card_coe_set_eq,
          Set.ncard_insert_of_notMem hnot_S₁ (Set.toFinite _), Nat.card_eq_fintype_card, Fintype.card_fin] at hc1
        rw [edgeSet_fromEdgeSet_of_not_isDiag hnd_2, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hc2
        have hcv := card_parV k₁ k₂ huv₂
        change H.edgeSet.ncard + 1 = Nat.card (ParV k₁ k₂ u₂ v₂)
        rw [hcard_H]
        omega

private lemma par_numSpanningTrees (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hnot₁ : ¬ G₁.Adj u₁ v₁) (hnot₂ : ¬ G₂.Adj u₂ v₂) :
    {T : Set (Sym2 (ParV k₁ k₂ u₂ v₂)) | T ⊆ (parGraph G₁ G₂ u₁ v₁ u₂ v₂).edgeSet ∧
      (SimpleGraph.fromEdgeSet T).IsTree}.ncard =
    numSpanningTrees G₁ *
      {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(u₂, v₂) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}.ncard +
    {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}.ncard *
    numSpanningTrees G₂ := by
  classical
  let T_par := {T : Set (Sym2 (ParV k₁ k₂ u₂ v₂)) | T ⊆ (parGraph G₁ G₂ u₁ v₁ u₂ v₂).edgeSet ∧
    (SimpleGraph.fromEdgeSet T).IsTree}
  let Trees₁ := {T : Set (Sym2 (Fin k₁)) | T ⊆ G₁.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let Trees₂ := {T : Set (Sym2 (Fin k₂)) | T ⊆ G₂.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let TF₁ := {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}
  let TF₂ := {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(u₂, v₂) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  unfold numSpanningTrees
  simp only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hsub_par : ∀ S₁ ⊆ G₁.edgeSet, ∀ S₂ ⊆ G₂.edgeSet,
      (Sym2.map Sum.inl '' S₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' S₂) ⊆
        (parGraph G₁ G₂ u₁ v₁ u₂ v₂).edgeSet := by
    intro S₁ hS₁ S₂ hS₂ e he
    rw [parGraph, SimpleGraph.edgeSet_fromEdgeSet]
    refine ⟨?_, ?_⟩
    · rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact Or.inl ⟨x, hS₁ hx, rfl⟩
      · exact Or.inr ⟨x, hS₂ hx, rfl⟩
    · exact par_not_diag_union G₁ G₂ u₁ v₁ u₂ v₂ huv₁ hS₁ hS₂ e he
  let fromSum : (Trees₁ × TF₂) ⊕ (TF₁ × Trees₂) → T_par := fun s =>
    match s with
    | Sum.inl (⟨T₁, hT₁, hTr₁⟩, ⟨F₂, hF₂, hnot₂', hTr₂⟩) =>
      ⟨(Sym2.map Sum.inl '' T₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' F₂),
        hsub_par T₁ hT₁ F₂ hF₂,
        (par_tree_iff G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂ hT₁ hF₂).mpr
          (Or.inl ⟨hTr₁, hnot₂', hTr₂⟩)⟩
    | Sum.inr (⟨F₁, hF₁, hnot₁', hTr₁⟩, ⟨T₂, hT₂, hTr₂⟩) =>
      ⟨(Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (pι₂ u₁ v₁ u₂ v₂) '' T₂),
        hsub_par F₁ hF₁ T₂ hT₂,
        (par_tree_iff G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂ hF₁ hT₂).mpr
          (Or.inr ⟨⟨hnot₁', hTr₁⟩, hTr₂⟩)⟩
  have hbij : Function.Bijective fromSum := by
    constructor
    · intro s₁ s₂ h
      have hval := congrArg Subtype.val h
      cases s₁ with
      | inl p₁ =>
        rcases p₁ with ⟨⟨T₁, hT₁, hTr₁⟩, ⟨F₂, hF₂, hnot₂', hTr₂⟩⟩
        cases s₂ with
        | inl p₂ =>
          rcases p₂ with ⟨⟨T₁', hT₁', hTr₁'⟩, ⟨F₂', hF₂', hnot₂'', hTr₂'⟩⟩
          have hL : T₁ = T₁' := by
            have h' := congrArg (parLeftEdges G₁ u₂ v₂) hval
            exact ((parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hT₁ hF₂).symm.trans h').trans
              (parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hT₁' hF₂')
          have hR : F₂ = F₂' := by
            have h' := congrArg (parRightEdges G₂ u₁ v₁ u₂ v₂) hval
            exact ((parRightEdges_union G₂ u₁ v₁ u₂ v₂ huv₁ hnot₂ hF₂).symm.trans h').trans
              (parRightEdges_union G₂ u₁ v₁ u₂ v₂ huv₁ hnot₂ hF₂')
          subst hL; subst hR; rfl
        | inr q₂ =>
          rcases q₂ with ⟨⟨F₁', hF₁', hnot₁', hTr₁'⟩, ⟨T₂', hT₂', hTr₂'⟩⟩
          have hL : T₁ = F₁' := by
            have h' := congrArg (parLeftEdges G₁ u₂ v₂) hval
            exact ((parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hT₁ hF₂).symm.trans h').trans
              (parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hF₁' hT₂')
          exfalso
          have hnd1' : ∀ e ∈ insert s(u₁, v₁) F₁', ¬ e.IsDiag := by
            intro e he; rcases he with rfl | he'
            · simpa [Sym2.mk_isDiag_iff] using huv₁
            · exact par_not_diag_left G₁ hF₁' e he'
          have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
          have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁').2
          rw [edgeSet_fromEdgeSet_of_not_isDiag (par_not_diag_left G₁ hT₁),
            Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hc1
          rw [edgeSet_fromEdgeSet_of_not_isDiag hnd1', Nat.card_coe_set_eq,
            Set.ncard_insert_of_notMem hnot₁' (Set.toFinite _),
            Nat.card_eq_fintype_card, Fintype.card_fin] at hc2
          rw [hL] at hc1; omega
      | inr q₁ =>
        rcases q₁ with ⟨⟨F₁, hF₁, hnot₁', hTr₁⟩, ⟨T₂, hT₂, hTr₂⟩⟩
        cases s₂ with
        | inl p₂ =>
          rcases p₂ with ⟨⟨T₁', hT₁', hTr₁'⟩, ⟨F₂', hF₂', hnot₂'', hTr₂'⟩⟩
          have hL : F₁ = T₁' := by
            have h' := congrArg (parLeftEdges G₁ u₂ v₂) hval
            exact ((parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hF₁ hT₂).symm.trans h').trans
              (parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hT₁' hF₂')
          exfalso
          have hnd1 : ∀ e ∈ insert s(u₁, v₁) F₁, ¬ e.IsDiag := by
            intro e he; rcases he with rfl | he'
            · simpa [Sym2.mk_isDiag_iff] using huv₁
            · exact par_not_diag_left G₁ hF₁ e he'
          have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
          have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁').2
          rw [edgeSet_fromEdgeSet_of_not_isDiag hnd1, Nat.card_coe_set_eq,
            Set.ncard_insert_of_notMem hnot₁' (Set.toFinite _),
            Nat.card_eq_fintype_card, Fintype.card_fin] at hc1
          rw [edgeSet_fromEdgeSet_of_not_isDiag (par_not_diag_left G₁ hT₁'),
            Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hc2
          rw [hL] at hc1; omega
        | inr q₂ =>
          rcases q₂ with ⟨⟨F₁', hF₁', hnot₁'', hTr₁'⟩, ⟨T₂', hT₂', hTr₂'⟩⟩
          have hL : F₁ = F₁' := by
            have h' := congrArg (parLeftEdges G₁ u₂ v₂) hval
            exact ((parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hF₁ hT₂).symm.trans h').trans
              (parLeftEdges_union G₁ G₂ u₁ v₁ u₂ v₂ hnot₂ hF₁' hT₂')
          have hR : T₂ = T₂' := by
            have h' := congrArg (parRightEdges G₂ u₁ v₁ u₂ v₂) hval
            exact ((parRightEdges_union G₂ u₁ v₁ u₂ v₂ huv₁ hnot₂ hT₂).symm.trans h').trans
              (parRightEdges_union G₂ u₁ v₁ u₂ v₂ huv₁ hnot₂ hT₂')
          subst hL; subst hR; rfl
    · rintro ⟨T, hT, hTr⟩
      obtain ⟨T₁, T₂, hT₁, hT₂, hTeq⟩ := par_decomp G₁ G₂ u₁ v₁ u₂ v₂ hT
      have hcases := (par_tree_iff G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂ hT₁ hT₂).mp (hTeq ▸ hTr)
      rcases hcases with ⟨hTr₁, hnot₂', hTr₂⟩ | ⟨⟨hnot₁', hTr₁⟩, hTr₂⟩
      · exact ⟨Sum.inl (⟨T₁, hT₁, hTr₁⟩, ⟨T₂, hT₂, hnot₂', hTr₂⟩), Subtype.ext hTeq.symm⟩
      · exact ⟨Sum.inr (⟨T₁, hT₁, hnot₁', hTr₁⟩, ⟨T₂, hT₂, hTr₂⟩), Subtype.ext hTeq.symm⟩
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_sum, Fintype.card_prod] at hcard
  exact hcard.symm

end ParallelGlue

section MultiParallel

private noncomputable def twoF {k : ℕ} (G : SimpleGraph (Fin k)) (u v : Fin k) : ℕ :=
  {F : Set (Sym2 (Fin k)) | F ⊆ G.edgeSet ∧ s(u, v) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u, v) F)).IsTree}.ncard

private lemma par_two_blocks
    (k₁ k₂ : ℕ) (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
    (u₁ v₁ : Fin k₁) (u₂ v₂ : Fin k₂)
    (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂) (hnot₁ : ¬ G₁.Adj u₁ v₁) (hnot₂ : ¬ G₂.Adj u₂ v₂) :
    ∃ (k₃ : ℕ) (G₃ : SimpleGraph (Fin k₃)) (u₃ v₃ : Fin k₃),
      u₃ ≠ v₃ ∧ ¬ G₃.Adj u₃ v₃ ∧ k₃ ≤ k₁ + k₂ ∧
      numSpanningTrees G₃ = numSpanningTrees G₁ * twoF G₂ u₂ v₂ + twoF G₁ u₁ v₁ * numSpanningTrees G₂ ∧
      twoF G₃ u₃ v₃ = twoF G₁ u₁ v₁ * twoF G₂ u₂ v₂ := by
  let G := parGraph G₁ G₂ u₁ v₁ u₂ v₂
  let u₃ : ParV k₁ k₂ u₂ v₂ := Sum.inl u₁
  let v₃ : ParV k₁ k₂ u₂ v₂ := Sum.inl v₁
  have huv₃ : u₃ ≠ v₃ := fun h => huv₁ (Sum.inl.inj h)
  have hnot₃ : ¬ G.Adj u₃ v₃ := parGraph_not_adj G₁ G₂ u₁ v₁ u₂ v₂ hnot₁ hnot₂
  obtain ⟨G', u', v', huv', hnot', htau', htwo'⟩ :=
    numSpanningTrees_and_twoForest_transfer G u₃ v₃ huv₃ hnot₃
  have hcardV : Fintype.card (ParV k₁ k₂ u₂ v₂) ≤ k₁ + k₂ := by
    have hcard_eq : Fintype.card (ParV k₁ k₂ u₂ v₂) =
        Fintype.card (Fin k₁ ⊕ {z : Fin k₂ // z ≠ u₂ ∧ z ≠ v₂}) :=
      Fintype.card_congr (Equiv.refl _)
    have hle : Fintype.card {z : Fin k₂ // z ≠ u₂ ∧ z ≠ v₂} ≤ k₂ :=
      (Fintype.card_subtype_le (fun z : Fin k₂ => z ≠ u₂ ∧ z ≠ v₂)).trans_eq (Fintype.card_fin k₂)
    rw [hcard_eq, Fintype.card_sum, Fintype.card_fin]
    exact Nat.add_le_add_left (by convert hle) k₁
  refine ⟨Fintype.card (ParV k₁ k₂ u₂ v₂), G', u', v', huv', hnot', hcardV, ?_, ?_⟩
  · rw [htau']
    exact par_numSpanningTrees G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂
  · rw [twoF, htwo']
    exact par_twoForests_card G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂

private lemma prod_erase_castSucc {m : ℕ} (f : Fin (m + 2) → ℕ) (i : Fin (m + 1)) :
    (∏ j ∈ Finset.univ.erase i, f j.castSucc) * f (Fin.last (m + 1)) =
      ∏ j ∈ Finset.univ.erase i.castSucc, f j := by
  have hlast_mem : Fin.last (m + 1) ∈ (Finset.univ : Finset (Fin (m + 2))).erase i.castSucc :=
    Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ f hlast_mem, Nat.mul_comm]
  congr 1
  refine Finset.prod_nbij (fun j : Fin (m + 1) => j.castSucc) ?_ ?_ ?_ ?_
  · intro j hj
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    refine Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, ?_⟩
    exact Finset.mem_erase.mpr ⟨fun h => hne (Fin.castSucc_inj.mp h), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h
    exact Fin.castSucc_inj.mp h
  · intro y hy
    have hy1 := Finset.mem_erase.mp hy
    have hy2 := Finset.mem_erase.mp hy1.2
    have hlt : y.val < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) (fun h => hy1.1 (Fin.ext h))
    let j : Fin (m + 1) := ⟨y.val, hlt⟩
    refine ⟨j, Finset.mem_erase.mpr ⟨fun h => hy2.1 (by simpa [j] using congrArg Fin.castSucc h), Finset.mem_univ _⟩, ?_⟩
    exact Fin.ext rfl
  · intro _ _; rfl

private lemma prod_erase_last {m : ℕ} (f : Fin (m + 2) → ℕ) :
    ∏ i : Fin (m + 1), f i.castSucc =
      ∏ j ∈ (Finset.univ : Finset (Fin (m + 2))).erase (Fin.last (m + 1)), f j := by
  refine Finset.prod_nbij (fun i : Fin (m + 1) => i.castSucc) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩
  · intro i₁ _ i₂ _ h
    exact Fin.castSucc_inj.mp h
  · intro y hy
    have hne : y ≠ Fin.last (m + 1) := (Finset.mem_erase.mp hy).1
    have hlt : y.val < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) (fun h => hne (Fin.ext h))
    exact ⟨⟨y.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro _ _; rfl

private lemma par_many_blocks :
    ∀ (m : ℕ) (k : Fin (m + 1) → ℕ) (G : ∀ i : Fin (m + 1), SimpleGraph (Fin (k i)))
      (u v : ∀ i : Fin (m + 1), Fin (k i)),
      (∀ i : Fin (m + 1), u i ≠ v i ∧ ¬ (G i).Adj (u i) (v i)) →
      ∃ (K : ℕ) (H : SimpleGraph (Fin K)) (uH vH : Fin K),
        uH ≠ vH ∧ ¬ H.Adj uH vH ∧ K ≤ ∑ i : Fin (m + 1), k i ∧
        numSpanningTrees H =
          ∑ i : Fin (m + 1), numSpanningTrees (G i) *
            ∏ j ∈ Finset.univ.erase i, twoF (G j) (u j) (v j) ∧
        twoF H uH vH = ∏ i : Fin (m + 1), twoF (G i) (u i) (v i) := by
  intro m
  induction m with
  | zero =>
    intro k G u v hvalid
    refine ⟨k 0, G 0, u 0, v 0, (hvalid 0).1, (hvalid 0).2, by simp, ?_, by simp⟩
    have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    simp [herase]
  | succ m ih =>
    intro k G u v hvalid
    obtain ⟨K₁, H₁, u₁, v₁, huv₁, hnot₁, hK₁, htau₁, htwo₁⟩ :=
      ih (fun i => k i.castSucc) (fun i => G i.castSucc) (fun i => u i.castSucc) (fun i => v i.castSucc)
        (fun i => hvalid i.castSucc)
    let lst : Fin (m + 2) := Fin.last (m + 1)
    obtain ⟨K, H, uH, vH, huvH, hnotH, hK, htau, htwo⟩ :=
      par_two_blocks K₁ (k lst) H₁ (G lst) u₁ v₁ (u lst) (v lst)
        huv₁ (hvalid lst).1 hnot₁ (hvalid lst).2
    refine ⟨K, H, uH, vH, huvH, hnotH, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc]
      exact le_trans hK (Nat.add_le_add_right hK₁ _)
    · rw [htau, htau₁, htwo₁, Finset.sum_mul]
      symm
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.mul_assoc]
        congr 1
        exact (prod_erase_castSucc (fun j => twoF (G j) (u j) (v j)) i).symm
      · rw [Nat.mul_comm]
        congr 1
        exact (prod_erase_last (fun j => twoF (G j) (u j) (v j))).symm
    · rw [htwo, htwo₁]
      exact (Fin.prod_univ_castSucc (fun i => twoF (G i) (u i) (v i))).symm

end MultiParallel

end OMA.R6H1Proof

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R6.H1 := by
  intro r k G u v hr hvalid
  cases r with
  | zero => exact absurd hr (Nat.lt_irrefl 0)
  | succ m =>
    obtain ⟨K, H, _, _, _, _, hK, htau, _⟩ :=
      OMA.R6H1Proof.par_many_blocks m k G u v hvalid
    exact ⟨K, H, hK, htau⟩
