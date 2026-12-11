import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R5

-- Problem: opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R5.H1
-- Credit: @zhongyuhaole

namespace OMA.R5H1Proof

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

section SeriesGlue

variable {k₁ k₂ : ℕ} (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
  (u₁ w₁ : Fin k₁) (w₂ v₂ : Fin k₂)

private def GlueV (k₁ k₂ : ℕ) (w₂ : Fin k₂) : Type :=
  Fin k₁ ⊕ {z : Fin k₂ // z ≠ w₂}

private instance instFintypeGlueV (k₁ k₂ : ℕ) (w₂ : Fin k₂) : Fintype (GlueV k₁ k₂ w₂) :=
  inferInstanceAs (Fintype (Fin k₁ ⊕ {z : Fin k₂ // z ≠ w₂}))

private lemma card_glueV (k₁ k₂ : ℕ) (w₂ : Fin k₂) :
    Nat.card (GlueV k₁ k₂ w₂) + 1 = k₁ + k₂ := by
  have hcard_eq : Fintype.card (GlueV k₁ k₂ w₂) =
      Fintype.card (Fin k₁ ⊕ {z : Fin k₂ // z ≠ w₂}) :=
    Fintype.card_congr (Equiv.refl _)
  have hk₂ : Fintype.card {z : Fin k₂ // z ≠ w₂} + 1 = k₂ := by
    have hsub := Fintype.card_subtype_compl (fun z : Fin k₂ => z = w₂)
    have hone : Fintype.card {z : Fin k₂ // z = w₂} = 1 := Fintype.card_unique
    have hkpos : 0 < k₂ := Nat.zero_lt_of_lt w₂.isLt
    rw [Fintype.card_fin, hone] at hsub
    rw [show Fintype.card {z : Fin k₂ // z ≠ w₂} = Fintype.card {z : Fin k₂ // ¬z = w₂} from
      Fintype.card_congr (Equiv.refl _), hsub]
    omega
  rw [Nat.card_eq_fintype_card, hcard_eq, Fintype.card_sum, Fintype.card_fin]
  omega

private def ι₂ (w₁ : Fin k₁) (w₂ : Fin k₂) : Fin k₂ → GlueV k₁ k₂ w₂ :=
  fun z => if hz : z = w₂ then Sum.inl w₁ else Sum.inr ⟨z, hz⟩

private lemma ι₂_inj (w₁ : Fin k₁) (w₂ : Fin k₂) :
    Function.Injective (ι₂ (k₁ := k₁) w₁ w₂) := by
  intro a b h
  by_cases ha : a = w₂ <;> by_cases hb : b = w₂
  · exact ha.trans hb.symm
  · simp [ι₂, ha, hb] at h
  · simp [ι₂, ha, hb] at h
  · simp [ι₂, ha, hb] at h
    exact congrArg Subtype.val (Sum.inr.inj h)

private lemma ι₂_w₂ (w₁ : Fin k₁) (w₂ : Fin k₂) : ι₂ (k₁ := k₁) w₁ w₂ w₂ = Sum.inl w₁ := by
  simp [ι₂]; rfl

private lemma ι₂_ne_w₂ {w₁ : Fin k₁} {w₂ z : Fin k₂} (hz : z ≠ w₂) :
    ι₂ (k₁ := k₁) w₁ w₂ z = Sum.inr ⟨z, hz⟩ := by
  simp [ι₂, hz]; rfl

private noncomputable def gluedGraph : SimpleGraph (GlueV k₁ k₂ w₂) :=
  SimpleGraph.fromEdgeSet
    ((Sym2.map Sum.inl '' G₁.edgeSet) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' G₂.edgeSet))

private lemma glued_disj_edge {e₁ : Sym2 (Fin k₁)} {e₂ : Sym2 (Fin k₂)}
    (he₂ : e₂ ∈ G₂.edgeSet) :
    Sym2.map Sum.inl e₁ ≠ Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hcd : c ≠ d := G₂.ne_of_adj he₂
      by_cases hc : c = w₂
      · have hd : d ≠ w₂ := fun h => hcd (hc.trans h.symm)
        intro h
        have h' : s((Sum.inl a : GlueV k₁ k₂ w₂), (Sum.inl b : GlueV k₁ k₂ w₂)) =
            s(ι₂ (k₁ := k₁) w₁ w₂ c, ι₂ (k₁ := k₁) w₁ w₂ d) := h
        rcases Sym2.eq_iff.mp h' with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [ι₂_ne_w₂ (w₁ := w₁) hd] at h2; cases h2
        · rw [ι₂_ne_w₂ (w₁ := w₁) hd] at h1; cases h1
      · intro h
        have h' : s((Sum.inl a : GlueV k₁ k₂ w₂), (Sum.inl b : GlueV k₁ k₂ w₂)) =
            s(ι₂ (k₁ := k₁) w₁ w₂ c, ι₂ (k₁ := k₁) w₁ w₂ d) := h
        rcases Sym2.eq_iff.mp h' with ⟨h1, _⟩ | ⟨_, h2⟩
        · rw [ι₂_ne_w₂ (w₁ := w₁) hc] at h1; cases h1
        · rw [ι₂_ne_w₂ (w₁ := w₁) hc] at h2; cases h2

private lemma gluedGraph_edgeSet :
    (gluedGraph G₁ G₂ w₁ w₂).edgeSet =
      (Sym2.map Sum.inl '' G₁.edgeSet) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' G₂.edgeSet) := by
  unfold gluedGraph
  apply edgeSet_fromEdgeSet_of_not_isDiag
  intro e he
  rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
  · induction e' using Sym2.ind with
    | _ a b =>
      exact fun h => G₁.ne_of_adj he'
        (Sum.inl.inj (Sym2.mk_isDiag_iff.mp (h : (s((Sum.inl a : GlueV k₁ k₂ w₂), Sum.inl b)).IsDiag)))
  · induction e' using Sym2.ind with
    | _ a b =>
      exact fun h => G₂.ne_of_adj he'
        (ι₂_inj w₁ w₂ (Sym2.mk_isDiag_iff.mp (h : (s(ι₂ (k₁ := k₁) w₁ w₂ a, ι₂ (k₁ := k₁) w₁ w₂ b)).IsDiag)))

private lemma glued_term_not_mem (hu₁ : u₁ ≠ w₁) (hv₂ : v₂ ≠ w₂)
    {F : Set (Sym2 (GlueV k₁ k₂ w₂))} (hF : F ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet) :
    s(Sum.inl u₁, Sum.inr ⟨v₂, hv₂⟩) ∉ F := by
  intro hmem
  have h := hF hmem
  rw [gluedGraph_edgeSet] at h
  rcases h with ⟨e₁, _, heq⟩ | ⟨e₂, _, heq⟩
  · induction e₁ using Sym2.ind with
    | _ a b =>
      have heq' : s((Sum.inl a : GlueV k₁ k₂ w₂), (Sum.inl b : GlueV k₁ k₂ w₂)) =
          s((Sum.inl u₁ : GlueV k₁ k₂ w₂), Sum.inr ⟨v₂, hv₂⟩) := heq
      rcases Sym2.eq_iff.mp heq' with ⟨_, h2⟩ | ⟨h1, _⟩
      · cases h2
      · cases h1
  · induction e₂ using Sym2.ind with
    | _ a b =>
      have heq' : s(ι₂ (k₁ := k₁) w₁ w₂ a, ι₂ (k₁ := k₁) w₁ w₂ b) =
          s((Sum.inl u₁ : GlueV k₁ k₂ w₂), Sum.inr ⟨v₂, hv₂⟩) := heq
      rcases Sym2.eq_iff.mp heq' with ⟨h1, _⟩ | ⟨_, h2⟩
      · by_cases ha : a = w₂
        · simp [ι₂, ha] at h1; exact hu₁ (Sum.inl.inj h1).symm
        · simp [ι₂, ha] at h1
      · by_cases hb : b = w₂
        · simp [ι₂, hb] at h2; exact hu₁ (Sum.inl.inj h2).symm
        · simp [ι₂, hb] at h2

private lemma gluedGraph_not_adj (hu₁ : u₁ ≠ w₁) (hv₂ : v₂ ≠ w₂) :
    ¬ (gluedGraph G₁ G₂ w₁ w₂).Adj (Sum.inl u₁) (Sum.inr ⟨v₂, hv₂⟩) := by
  intro hadj
  exact glued_term_not_mem G₁ G₂ u₁ w₁ w₂ v₂ hu₁ hv₂ Set.Subset.rfl hadj

private lemma glued_not_diag_left {S : Set (Sym2 (Fin k₁))} (hS : S ⊆ G₁.edgeSet) :
    ∀ e ∈ S, ¬ e.IsDiag := fun e he => by simpa using G₁.not_isDiag_of_mem_edgeSet (hS he)

private lemma glued_not_diag_right {S : Set (Sym2 (Fin k₂))} (hS : S ⊆ G₂.edgeSet) :
    ∀ e ∈ S, ¬ e.IsDiag := fun e he => by simpa using G₂.not_isDiag_of_mem_edgeSet (hS he)

private lemma glued_not_diag_union {T₁ : Set (Sym2 (Fin k₁))} {T₂ : Set (Sym2 (Fin k₂))}
    (hT₁ : T₁ ⊆ G₁.edgeSet) (hT₂ : T₂ ⊆ G₂.edgeSet) :
    ∀ e ∈ (Sym2.map Sum.inl '' T₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂), ¬ e.IsDiag := by
  intro e he
  rcases he with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
  · induction e' using Sym2.ind with
    | _ a b =>
      exact fun h => G₁.ne_of_adj (hT₁ he')
        (Sum.inl.inj (Sym2.mk_isDiag_iff.mp (h : (s((Sum.inl a : GlueV k₁ k₂ w₂), Sum.inl b)).IsDiag)))
  · induction e' using Sym2.ind with
    | _ a b =>
      exact fun h => G₂.ne_of_adj (hT₂ he')
        (ι₂_inj w₁ w₂ (Sym2.mk_isDiag_iff.mp (h : (s(ι₂ (k₁ := k₁) w₁ w₂ a, ι₂ (k₁ := k₁) w₁ w₂ b)).IsDiag)))

private lemma glued_isTree_iff {T₁ : Set (Sym2 (Fin k₁))} {T₂ : Set (Sym2 (Fin k₂))}
    (hT₁ : T₁ ⊆ G₁.edgeSet) (hT₂ : T₂ ⊆ G₂.edgeSet) :
    (SimpleGraph.fromEdgeSet
      ((Sym2.map Sum.inl '' T₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂))).IsTree ↔
    (SimpleGraph.fromEdgeSet T₁).IsTree ∧ (SimpleGraph.fromEdgeSet T₂).IsTree := by
  classical
  let H : SimpleGraph (GlueV k₁ k₂ w₂) := SimpleGraph.fromEdgeSet
    ((Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' T₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂))
  let H₁ := SimpleGraph.fromEdgeSet T₁
  let H₂ := SimpleGraph.fromEdgeSet T₂
  let hhom₁ : H₁ →g H :=
    { toFun := (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂)
      map_rel' := fun {a b} hab => by
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        exact Iff.mpr (SimpleGraph.fromEdgeSet_adj _)
          ⟨Or.inl ⟨s(a, b), hab.1, rfl⟩, fun h => hab.2 (Sum.inl.inj h)⟩ }
  let hhom₂ : H₂ →g H :=
    { toFun := ι₂ w₁ w₂
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        refine ⟨Or.inr ⟨s(a, b), hab.1, rfl⟩, fun h => hab.2 (ι₂_inj w₁ w₂ h)⟩ }
  have hproj₁ : ∀ {a b : GlueV k₁ k₂ w₂}, H.Adj a b →
      (match a with | Sum.inl x => x | Sum.inr _ => w₁) =
        (match b with | Sum.inl x => x | Sum.inr _ => w₁) ∨
      H₁.Adj (match a with | Sum.inl x => x | Sum.inr _ => w₁)
        (match b with | Sum.inl x => x | Sum.inr _ => w₁) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with ⟨e', he', heq⟩ | ⟨e', he', heq⟩
    · induction e' using Sym2.ind with
      | _ x y =>
        have heq' : s((Sum.inl x : GlueV k₁ k₂ w₂), (Sum.inl y : GlueV k₁ k₂ w₂)) = s(a, b) := heq
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he', fun h => hab.2 (congrArg Sum.inl h)⟩
        · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Sym2.eq_swap ▸ he', fun h => hab.2 (congrArg Sum.inl h)⟩
    · induction e' using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (left; by_cases hx : x = w₂ <;> by_cases hy : y = w₂ <;> simp [ι₂, hx, hy])
  have hproj₂ : ∀ {a b : GlueV k₁ k₂ w₂}, H.Adj a b →
      (match a with | Sum.inl _ => w₂ | Sum.inr z => z.1) =
        (match b with | Sum.inl _ => w₂ | Sum.inr z => z.1) ∨
      H₂.Adj (match a with | Sum.inl _ => w₂ | Sum.inr z => z.1)
        (match b with | Sum.inl _ => w₂ | Sum.inr z => z.1) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with ⟨e', he', heq⟩ | ⟨e', he', heq⟩
    · induction e' using Sym2.ind with
      | _ x y =>
        have heq' : s((Sum.inl x : GlueV k₁ k₂ w₂), (Sum.inl y : GlueV k₁ k₂ w₂)) = s(a, b) := heq
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl
    · induction e' using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        have hf : ∀ z : Fin k₂,
            (match ι₂ (k₁ := k₁) w₁ w₂ z with | Sum.inl _ => w₂ | Sum.inr s => s.1) = z := by
          intro z; by_cases hzw : z = w₂ <;> simp [ι₂, hzw]
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [hf, hf, SimpleGraph.fromEdgeSet_adj]; exact ⟨he', G₂.ne_of_adj (hT₂ he')⟩
        · right; rw [hf, hf, SimpleGraph.fromEdgeSet_adj]; exact ⟨Sym2.eq_swap ▸ he', (G₂.ne_of_adj (hT₂ he')).symm⟩
  constructor
  · intro htr
    have htrH : H.IsTree := htr
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have : Nonempty (Fin k₁) := ⟨w₁⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := htrH.connected (Sum.inl a) (Sum.inl b)
      exact walk_map_reachable (H := H₁) (fun v => match v with | Sum.inl x => x | Sum.inr _ => w₁)
        (fun _ _ h => hproj₁ h) w
    · exact isAcyclic_of_inj_hom hhom₁ (fun _ _ h => Sum.inl.inj h) htrH.isAcyclic
    · have : Nonempty (Fin k₂) := ⟨w₂⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := htrH.connected (ι₂ w₁ w₂ a) (ι₂ w₁ w₂ b)
      have hreach := walk_map_reachable (H := H₂)
        (fun v => match v with | Sum.inl _ => w₂ | Sum.inr s => s.1) (fun _ _ h => hproj₂ h) w
      have hf : ∀ z : Fin k₂,
          (match ι₂ (k₁ := k₁) w₁ w₂ z with | Sum.inl _ => w₂ | Sum.inr s => s.1) = z := by
        intro z; by_cases hzw : z = w₂ <;> simp [ι₂, hzw]
      rwa [hf, hf] at hreach
    · exact isAcyclic_of_inj_hom hhom₂ (ι₂_inj w₁ w₂) htrH.isAcyclic
  · rintro ⟨htr₁, htr₂⟩
    change H.IsTree
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · have hreach : ∀ v : GlueV k₁ k₂ w₂, H.Reachable (Sum.inl w₁) v := by
        intro v
        cases v with
        | inl x =>
          obtain ⟨w⟩ := htr₁.connected w₁ x
          exact (w.map hhom₁).reachable
        | inr z =>
          obtain ⟨w⟩ := htr₂.connected w₂ z.1
          have hw : H.Reachable (ι₂ w₁ w₂ w₂) (ι₂ w₁ w₂ z.1) := (w.map hhom₂).reachable
          rwa [ι₂_w₂, ι₂_ne_w₂ z.2] at hw
      exact { preconnected := fun a b => (hreach a).symm.trans (hreach b), nonempty := ⟨Sum.inl w₁⟩ }
    · have hcard₁ := (SimpleGraph.isTree_iff_connected_and_card.mp htr₁).2
      have hcard₂ := (SimpleGraph.isTree_iff_connected_and_card.mp htr₂).2
      have he₁ : H₁.edgeSet = T₁ := edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_left G₁ hT₁)
      have he₂ : H₂.edgeSet = T₂ := edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_right G₂ hT₂)
      have heH : H.edgeSet =
          (Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' T₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂) :=
        edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_union G₁ G₂ w₁ w₂ hT₁ hT₂)
      have hdisj : Disjoint (Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' T₁)
          (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂) := by
        rw [Set.disjoint_left]
        rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, he₂', heq⟩
        exact glued_disj_edge G₂ w₁ w₂ (e₁ := e₁) (hT₂ he₂') heq.symm
      have hcard_H : H.edgeSet.ncard = T₁.ncard + T₂.ncard := by
        have hunion : ((Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' T₁) ∪
            (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂)).ncard =
            (Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' T₁).ncard +
              (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂).ncard :=
          Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        have hinj₁ : (Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' T₁).ncard = T₁.ncard :=
          Set.ncard_image_of_injective T₁ (Sym2.map.injective (fun _ _ h => Sum.inl.inj h))
        have hinj₂ : (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂).ncard = T₂.ncard :=
          Set.ncard_image_of_injective T₂ (Sym2.map.injective (ι₂_inj w₁ w₂))
        exact (congrArg Set.ncard heH).trans (hunion.trans (congrArg₂ (· + ·) hinj₁ hinj₂))
      have hcardV := card_glueV k₁ k₂ w₂
      rw [Nat.card_coe_set_eq, he₁, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₁
      rw [Nat.card_coe_set_eq, he₂, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₂
      rw [Nat.card_coe_set_eq]
      change H.edgeSet.ncard + 1 = Nat.card (GlueV k₁ k₂ w₂)
      rw [hcard_H]
      omega

private def leftEdges (S : Set (Sym2 (GlueV k₁ k₂ w₂))) : Set (Sym2 (Fin k₁)) :=
  {e ∈ G₁.edgeSet | Sym2.map Sum.inl e ∈ S}

private def rightEdges (S : Set (Sym2 (GlueV k₁ k₂ w₂))) : Set (Sym2 (Fin k₂)) :=
  {e ∈ G₂.edgeSet | Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) e ∈ S}

private lemma decomp_sub_glued {S : Set (Sym2 (GlueV k₁ k₂ w₂))}
    (hS : S ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet) :
    S = (Sym2.map Sum.inl '' leftEdges G₁ w₂ S) ∪
      (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' rightEdges G₂ w₁ w₂ S) := by
  ext e
  simp only [leftEdges, rightEdges]
  constructor
  · intro he
    have hmem := hS he
    rw [gluedGraph_edgeSet] at hmem
    rcases hmem with ⟨e', he', rfl⟩ | ⟨e', he', rfl⟩
    · exact Or.inl ⟨e', ⟨he', he⟩, rfl⟩
    · exact Or.inr ⟨e', ⟨he', he⟩, rfl⟩
  · rintro (⟨e', ⟨_, he'⟩, rfl⟩ | ⟨e', ⟨_, he'⟩, rfl⟩) <;> exact he'

private lemma leftEdges_union {F₁ : Set (Sym2 (Fin k₁))} {F₂ : Set (Sym2 (Fin k₂))}
    (hF₁ : F₁ ⊆ G₁.edgeSet) (hF₂ : F₂ ⊆ G₂.edgeSet) :
    leftEdges G₁ w₂ ((Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂)) = F₁ := by
  ext e
  simp only [leftEdges, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨e', he', heq⟩ | ⟨e', he', heq⟩⟩
    · exact (Sym2.map.injective Sum.inl_injective heq) ▸ he'
    · exact (glued_disj_edge G₂ w₁ w₂ (e₁ := e) (hF₂ he') heq.symm).elim
  · intro he
    exact ⟨hF₁ he, Or.inl ⟨e, he, rfl⟩⟩

private lemma rightEdges_union {F₁ : Set (Sym2 (Fin k₁))} {F₂ : Set (Sym2 (Fin k₂))}
    (_hF₁ : F₁ ⊆ G₁.edgeSet) (hF₂ : F₂ ⊆ G₂.edgeSet) :
    rightEdges G₂ w₁ w₂ ((Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂)) = F₂ := by
  ext e
  simp only [rightEdges, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨e', he', heq⟩ | ⟨e', he', heq⟩⟩
    · exact (glued_disj_edge G₂ w₁ w₂ (e₁ := e') ‹_› heq).elim
    · exact (Sym2.map.injective (ι₂_inj w₁ w₂) heq) ▸ he'
  · intro he
    exact ⟨hF₂ he, Or.inr ⟨e, he, rfl⟩⟩

open Classical in
private lemma glued_numSpanningTrees :
    {T : Set (Sym2 (GlueV k₁ k₂ w₂)) |
      T ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}.ncard =
    numSpanningTrees G₁ * numSpanningTrees G₂ := by
  unfold numSpanningTrees
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let Trees₁ := {T : Set (Sym2 (Fin k₁)) | T ⊆ G₁.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let Trees₂ := {T : Set (Sym2 (Fin k₂)) | T ⊆ G₂.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let Trees₃ := {T : Set (Sym2 (GlueV k₁ k₂ w₂)) |
    T ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let toFun : Trees₁ × Trees₂ → Trees₃ := fun ⟨⟨T₁, hT₁, hTr₁⟩, ⟨T₂, hT₂, hTr₂⟩⟩ =>
    ⟨(Sym2.map Sum.inl '' T₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂),
      by
        rw [gluedGraph_edgeSet]
        exact Set.union_subset
          (Set.Subset.trans (Set.image_mono hT₁) Set.subset_union_left)
          (Set.Subset.trans (Set.image_mono hT₂) Set.subset_union_right),
      (glued_isTree_iff G₁ G₂ w₁ w₂ hT₁ hT₂).mpr ⟨hTr₁, hTr₂⟩⟩
  refine (Fintype.card_of_bijective (f := toFun) ⟨?_, ?_⟩).symm.trans (Fintype.card_prod _ _)
  · rintro ⟨⟨T₁, hT₁, _⟩, ⟨T₂, hT₂, _⟩⟩ ⟨⟨T₁', hT₁', _⟩, ⟨T₂', hT₂', _⟩⟩ h
    have hval := congrArg Subtype.val h
    have hL : T₁ = T₁' := by
      have := congrArg (leftEdges G₁ w₂) hval
      simpa [toFun, leftEdges_union G₁ G₂ w₁ w₂ hT₁ hT₂, leftEdges_union G₁ G₂ w₁ w₂ hT₁' hT₂'] using this
    have hR : T₂ = T₂' := by
      have := congrArg (rightEdges G₂ w₁ w₂) hval
      simpa [toFun, rightEdges_union G₁ G₂ w₁ w₂ hT₁ hT₂, rightEdges_union G₁ G₂ w₁ w₂ hT₁' hT₂'] using this
    subst hL; subst hR; rfl
  · rintro ⟨T, hT, hTr⟩
    let T₁ := leftEdges G₁ w₂ T
    let T₂ := rightEdges G₂ w₁ w₂ T
    have hT₁ : T₁ ⊆ G₁.edgeSet := fun _ h => h.1
    have hT₂ : T₂ ⊆ G₂.edgeSet := fun _ h => h.1
    have hTeq : T = (Sym2.map Sum.inl '' T₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂) :=
      decomp_sub_glued G₁ G₂ w₁ w₂ hT
    have hboth := (glued_isTree_iff G₁ G₂ w₁ w₂ hT₁ hT₂).mp (hTeq ▸ hTr)
    exact ⟨⟨⟨T₁, hT₁, hboth.1⟩, ⟨T₂, hT₂, hboth.2⟩⟩, Subtype.ext hTeq.symm⟩

private lemma walk_inl_to_inr_hits_w1 {F₁ : Set (Sym2 (Fin k₁))} {F₂ : Set (Sym2 (Fin k₂))}
    (_hF₁ : F₁ ⊆ G₁.edgeSet) (_hF₂ : F₂ ⊆ G₂.edgeSet)
    {x : Fin k₁} {z : {s : Fin k₂ // s ≠ w₂}}
    (w : (SimpleGraph.fromEdgeSet
      ((Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂))).Walk (Sum.inl x) (Sum.inr z)) :
    (SimpleGraph.fromEdgeSet
      ((Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂))).Reachable
      (Sum.inl x) (Sum.inl w₁) := by
  let H₀ : SimpleGraph (GlueV k₁ k₂ w₂) := SimpleGraph.fromEdgeSet
    ((Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂))
  have hcross : ∀ a : Fin k₁, ∀ b : {s : Fin k₂ // s ≠ w₂},
      H₀.Adj (Sum.inl a : GlueV k₁ k₂ w₂) (Sum.inr b) → a = w₁ := by
    intro a b hab
    have hab' := (SimpleGraph.fromEdgeSet_adj
      ((Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂))).mp hab
    rcases hab'.1 with ⟨e', _, heq⟩ | ⟨e', _, heq⟩
    · induction e' using Sym2.ind with
      | _ p q =>
        have heq' : s((Sum.inl p : GlueV k₁ k₂ w₂), (Sum.inl q : GlueV k₁ k₂ w₂)) =
            s((Sum.inl a : GlueV k₁ k₂ w₂), Sum.inr b) := heq
        rcases Sym2.eq_iff.mp heq' with ⟨_, h2⟩ | ⟨h1, _⟩
        · cases h2
        · cases h1
    · induction e' using Sym2.ind with
      | _ p q =>
        have heq' : s(ι₂ (k₁ := k₁) w₁ w₂ p, ι₂ (k₁ := k₁) w₁ w₂ q) =
            s((Sum.inl a : GlueV k₁ k₂ w₂), Sum.inr b) := heq
        rcases Sym2.eq_iff.mp heq' with ⟨h1, _⟩ | ⟨_, h2⟩
        · by_cases hp : p = w₂
          · simp [ι₂, hp] at h1; exact (Sum.inl.inj h1).symm
          · simp [ι₂, hp] at h1
        · by_cases hq : q = w₂
          · simp [ι₂, hq] at h2; exact (Sum.inl.inj h2).symm
          · simp [ι₂, hq] at h2
  have hgen : ∀ {u v : GlueV k₁ k₂ w₂} (q : H₀.Walk u v),
      (∃ a, u = Sum.inl a) → (∃ b, v = Sum.inr b) → H₀.Reachable u (Sum.inl w₁) := by
    intro u v q
    induction q with
    | nil => rintro ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
    | @cons u' v' w' huv' q' ih =>
      rintro ⟨a, rfl⟩ ⟨b, rfl⟩
      cases v' with
      | inl a' => exact huv'.reachable.trans (ih ⟨a', rfl⟩ ⟨b, rfl⟩)
      | inr b' =>
        have ha : a = w₁ := hcross a b' huv'
        subst ha
        exact SimpleGraph.Reachable.refl _
  exact hgen w ⟨x, rfl⟩ ⟨z, rfl⟩

private lemma glued_insert_twoForest_iff (hu₁ : u₁ ≠ w₁) (hv₂ : v₂ ≠ w₂)
    {F₁ : Set (Sym2 (Fin k₁))} {F₂ : Set (Sym2 (Fin k₂))}
    (hF₁ : F₁ ⊆ G₁.edgeSet) (hF₂ : F₂ ⊆ G₂.edgeSet) :
    (SimpleGraph.fromEdgeSet (insert s(Sum.inl u₁, Sum.inr ⟨v₂, hv₂⟩)
      ((Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂)))).IsTree ↔
    ((s(u₁, w₁) ∉ F₁ ∧ (SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F₁)).IsTree) ∧
      (SimpleGraph.fromEdgeSet F₂).IsTree) ∨
    ((SimpleGraph.fromEdgeSet F₁).IsTree ∧
      (s(w₂, v₂) ∉ F₂ ∧ (SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F₂)).IsTree)) := by
  classical
  let u₃ : GlueV k₁ k₂ w₂ := Sum.inl u₁
  let v₃ : GlueV k₁ k₂ w₂ := Sum.inr ⟨v₂, hv₂⟩
  let F : Set (Sym2 (GlueV k₁ k₂ w₂)) :=
    (Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂)
  let H : SimpleGraph (GlueV k₁ k₂ w₂) := SimpleGraph.fromEdgeSet (insert s(u₃, v₃) F)
  let H₀ : SimpleGraph (GlueV k₁ k₂ w₂) := SimpleGraph.fromEdgeSet F
  let H₁ := SimpleGraph.fromEdgeSet F₁
  let H₂ := SimpleGraph.fromEdgeSet F₂
  have huv₃ : u₃ ≠ v₃ := fun h => by dsimp [u₃, v₃] at h; cases h
  have hF_sub : F ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet := by
    rw [gluedGraph_edgeSet]
    rintro e (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
    · exact Or.inl ⟨e₁, hF₁ he₁, rfl⟩
    · exact Or.inr ⟨e₂, hF₂ he₂, rfl⟩
  have hnot_uv₃ : s(u₃, v₃) ∉ F := glued_term_not_mem G₁ G₂ u₁ w₁ w₂ v₂ hu₁ hv₂ hF_sub
  have hdisj : Disjoint (Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' F₁)
      (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, he₂', heq⟩
    exact glued_disj_edge G₂ w₁ w₂ (e₁ := e₁) (hF₂ he₂') heq.symm
  have hnot_diag_F : ∀ e ∈ F, ¬ e.IsDiag := glued_not_diag_union G₁ G₂ w₁ w₂ hF₁ hF₂
  have hnot_diag_ins : ∀ e ∈ insert s(u₃, v₃) F, ¬ e.IsDiag := by
    intro e he; rcases he with rfl | he'
    · rw [Sym2.mk_isDiag_iff]; exact huv₃
    · exact hnot_diag_F e he'
  have heH : H.edgeSet = insert s(u₃, v₃) F := edgeSet_fromEdgeSet_of_not_isDiag hnot_diag_ins
  have hcard_H : H.edgeSet.ncard = F₁.ncard + F₂.ncard + 1 := by
    have hunion : F.ncard =
        (Sym2.map (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂) '' F₁).ncard +
          (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂).ncard :=
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [heH, Set.ncard_insert_of_notMem hnot_uv₃ (Set.toFinite _), hunion,
      Set.ncard_image_of_injective F₁ (Sym2.map.injective (fun _ _ h => Sum.inl.inj h)),
      Set.ncard_image_of_injective F₂ (Sym2.map.injective (ι₂_inj w₁ w₂))]
  have hcardV : Nat.card (GlueV k₁ k₂ w₂) + 1 = k₁ + k₂ := card_glueV k₁ k₂ w₂
  have hle_H : H₀ ≤ H := fun a b hab => by
    rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
    exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
  let hhom₁ : H₁ →g H :=
    { toFun := (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂)
      map_rel' := fun {a b} hab => by
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        exact Iff.mpr (SimpleGraph.fromEdgeSet_adj (insert s(u₃, v₃) F))
          ⟨Set.mem_insert_of_mem _ (Or.inl ⟨s(a, b), hab.1, rfl⟩), fun h => hab.2 (Sum.inl.inj h)⟩ }
  let hhom₂ : H₂ →g H :=
    { toFun := ι₂ w₁ w₂
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        exact ⟨Set.mem_insert_of_mem _ (Or.inr ⟨s(a, b), hab.1, rfl⟩), fun h => hab.2 (ι₂_inj w₁ w₂ h)⟩ }
  let hhom₁₀ : H₁ →g H₀ :=
    { toFun := (Sum.inl : Fin k₁ → GlueV k₁ k₂ w₂)
      map_rel' := fun {a b} hab => by
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        exact Iff.mpr (SimpleGraph.fromEdgeSet_adj F)
          ⟨Or.inl ⟨s(a, b), hab.1, rfl⟩, fun h => hab.2 (Sum.inl.inj h)⟩ }
  let hhom₂₀ : H₂ →g H₀ :=
    { toFun := ι₂ w₁ w₂
      map_rel' := by
        intro a b hab
        rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
        exact ⟨Or.inr ⟨s(a, b), hab.1, rfl⟩, fun h => hab.2 (ι₂_inj w₁ w₂ h)⟩ }
  have hadj_uv₃ : H.Adj u₃ v₃ := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, huv₃⟩
  have hproj₁ : ∀ {a b : GlueV k₁ k₂ w₂}, H₀.Adj a b →
      (match a with | Sum.inl x => x | Sum.inr _ => w₁) =
        (match b with | Sum.inl x => x | Sum.inr _ => w₁) ∨
      H₁.Adj (match a with | Sum.inl x => x | Sum.inr _ => w₁)
        (match b with | Sum.inl x => x | Sum.inr _ => w₁) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with ⟨e', he', heq⟩ | ⟨e', he', heq⟩
    · induction e' using Sym2.ind with
      | _ x y =>
        have heq' : s((Sum.inl x : GlueV k₁ k₂ w₂), (Sum.inl y : GlueV k₁ k₂ w₂)) = s(a, b) := heq
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he', fun h => hab.2 (congrArg Sum.inl h)⟩
        · right; rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Sym2.eq_swap ▸ he', fun h => hab.2 (congrArg Sum.inl h)⟩
    · induction e' using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (left; by_cases hx : x = w₂ <;> by_cases hy : y = w₂ <;> simp [ι₂, hx, hy])
  have hproj₂ : ∀ {a b : GlueV k₁ k₂ w₂}, H₀.Adj a b →
      (match a with | Sum.inl _ => w₂ | Sum.inr s => s.1) =
        (match b with | Sum.inl _ => w₂ | Sum.inr s => s.1) ∨
      H₂.Adj (match a with | Sum.inl _ => w₂ | Sum.inr s => s.1)
        (match b with | Sum.inl _ => w₂ | Sum.inr s => s.1) := by
    intro a b hab
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with ⟨e', he', heq⟩ | ⟨e', he', heq⟩
    · induction e' using Sym2.ind with
      | _ x y =>
        have heq' : s((Sum.inl x : GlueV k₁ k₂ w₂), (Sum.inl y : GlueV k₁ k₂ w₂)) = s(a, b) := heq
        rcases Sym2.eq_iff.mp heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl rfl
    · induction e' using Sym2.ind with
      | _ x y =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        have hf : ∀ z : Fin k₂,
            (match ι₂ (k₁ := k₁) w₁ w₂ z with | Sum.inl _ => w₂ | Sum.inr s => s.1) = z := by
          intro z; by_cases hzw : z = w₂ <;> simp [ι₂, hzw]
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; rw [hf, hf, SimpleGraph.fromEdgeSet_adj]; exact ⟨he', G₂.ne_of_adj (hF₂ he')⟩
        · right; rw [hf, hf, SimpleGraph.fromEdgeSet_adj]; exact ⟨Sym2.eq_swap ▸ he', (G₂.ne_of_adj (hF₂ he')).symm⟩
  constructor
  · intro htr
    have hacyc₁ : H₁.IsAcyclic := isAcyclic_of_inj_hom hhom₁ Sum.inl_injective htr.isAcyclic
    have hacyc₂ : H₂.IsAcyclic := isAcyclic_of_inj_hom hhom₂ (ι₂_inj w₁ w₂) htr.isAcyclic
    have hnot_reach_uv₃ : ¬ H₀.Reachable u₃ v₃ := by
      intro hreach
      obtain ⟨p, hp⟩ := hreach.exists_isPath
      have hp1 : (p.mapLe hle_H).IsPath := hp.map (f := SimpleGraph.Hom.ofLE hle_H) (fun _ _ h => h)
      have hp2 : (SimpleGraph.Walk.cons hadj_uv₃ SimpleGraph.Walk.nil).IsPath :=
        SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp)
      have heq := (htr.existsUnique_path u₃ v₃).unique hp1 hp2
      have hmem : s(u₃, v₃) ∈ (p.mapLe hle_H).edges := by rw [heq]; simp
      have hmem' : s(u₃, v₃) ∈ p.edges := by simpa [SimpleGraph.Walk.edges_map] using hmem
      exact hnot_uv₃ ((SimpleGraph.edgeSet_fromEdgeSet F ▸ p.edges_subset_edgeSet hmem').1)
    have hcov : ∀ z : GlueV k₁ k₂ w₂, H₀.Reachable u₃ z ∨ H₀.Reachable v₃ z := by
      intro z
      obtain ⟨w⟩ := htr.connected u₃ z
      exact walk_preserves_reach_or w (Or.inl (SimpleGraph.Reachable.refl u₃))
    have htrH : H.IsTree := htr
    have hcard_H' := (SimpleGraph.isTree_iff_connected_and_card.mp htrH).2
    rw [Nat.card_coe_set_eq, hcard_H] at hcard_H'
    have he₁ : H₁.edgeSet = F₁ := edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_left G₁ hF₁)
    have he₂ : H₂.edgeSet = F₂ := edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_right G₂ hF₂)
    rcases hcov (Sum.inl w₁) with huw | hvw
    · right
      have hnot_vw : ¬ H₀.Reachable v₃ (Sum.inl w₁) := fun h => hnot_reach_uv₃ (huw.trans h.symm)
      have hconn₁ : H₁.Connected := by
        have : Nonempty (Fin k₁) := ⟨u₁⟩
        refine ⟨fun a b => ?_⟩
        have hreach : ∀ x : Fin k₁, H₁.Reachable u₁ x := by
          intro x
          rcases hcov (Sum.inl x) with hux | hvx
          · obtain ⟨w⟩ := hux
            exact walk_map_reachable (H := H₁) (fun v => match v with | Sum.inl y => y | Sum.inr _ => w₁) (fun _ _ h => hproj₁ h) w
          · exfalso
            obtain ⟨w⟩ := hvx
            have hw' : H₀.Reachable (Sum.inl x) (Sum.inl w₁) :=
              walk_inl_to_inr_hits_w1 G₁ G₂ w₁ w₂ hF₁ hF₂ w.reverse
            exact hnot_vw (w.reachable.trans hw')
        exact (hreach a).symm.trans (hreach b)
      have htr₁ : H₁.IsTree := ⟨hconn₁, hacyc₁⟩
      have hcard₁ := (SimpleGraph.isTree_iff_connected_and_card.mp htr₁).2
      rw [Nat.card_coe_set_eq, he₁, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₁
      have hnot_wv₂ : s(w₂, v₂) ∉ F₂ := by
        intro hmem
        have hadj : H₂.Adj w₂ v₂ := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hv₂.symm⟩
        have hreach : H₀.Reachable (ι₂ w₁ w₂ w₂) (ι₂ w₁ w₂ v₂) := hadj.reachable.map hhom₂₀
        rw [ι₂_w₂, ι₂_ne_w₂ hv₂] at hreach
        exact hnot_vw hreach.symm
      have hnot_diag₂ : ∀ e ∈ insert s(w₂, v₂) F₂, ¬ e.IsDiag := by
        intro e he; rcases he with rfl | he'
        · simpa [Sym2.mk_isDiag_iff] using hv₂.symm
        · exact glued_not_diag_right G₂ hF₂ e he'
      have hconn₂' : (SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F₂)).Connected := by
        have : Nonempty (Fin k₂) := ⟨w₂⟩
        let H₂' := SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F₂)
        have hle₂ : H₂ ≤ H₂' := fun a b hab => by
          rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢; exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
        have hadj_wv₂ : H₂'.Adj w₂ v₂ := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, hv₂.symm⟩
        have hreach : ∀ z : Fin k₂, H₂'.Reachable w₂ z := by
          intro z
          rcases hcov (ι₂ w₁ w₂ z) with huz | hvz
          · obtain ⟨w⟩ := huz
            have hw2 : H₂.Reachable w₂ z := by
              have hraw := walk_map_reachable (H := H₂)
                (fun v => match v with | Sum.inl _ => w₂ | Sum.inr s => s.1) (fun _ _ h => hproj₂ h) w
              have hf : (match ι₂ (k₁ := k₁) w₁ w₂ z with | Sum.inl _ => w₂ | Sum.inr s => s.1) = z := by
                by_cases hzw : z = w₂ <;> simp [ι₂, hzw]
              rwa [hf] at hraw
            exact hw2.map (SimpleGraph.Hom.ofLE hle₂)
          · obtain ⟨w⟩ := hvz
            have hw2 : H₂.Reachable v₂ z := by
              have hraw := walk_map_reachable (H := H₂)
                (fun v => match v with | Sum.inl _ => w₂ | Sum.inr s => s.1) (fun _ _ h => hproj₂ h) w
              have hf : (match ι₂ (k₁ := k₁) w₁ w₂ z with | Sum.inl _ => w₂ | Sum.inr s => s.1) = z := by
                by_cases hzw : z = w₂ <;> simp [ι₂, hzw]
              rwa [hf] at hraw
            exact hadj_wv₂.reachable.trans (hw2.map (SimpleGraph.Hom.ofLE hle₂))
        exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
      have htr₂' : (SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F₂)).IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hconn₂', ?_⟩
        have he₂' : (SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F₂)).edgeSet = insert s(w₂, v₂) F₂ :=
          edgeSet_fromEdgeSet_of_not_isDiag hnot_diag₂
        rw [Nat.card_coe_set_eq, he₂', Set.ncard_insert_of_notMem hnot_wv₂ (Set.toFinite _),
          Nat.card_eq_fintype_card, Fintype.card_fin]
        omega
      exact ⟨htr₁, hnot_wv₂, htr₂'⟩
    · left
      have hnot_uw : ¬ H₀.Reachable u₃ (Sum.inl w₁) := fun h => hnot_reach_uv₃ (h.trans hvw.symm)
      have hconn₂ : H₂.Connected := by
        have : Nonempty (Fin k₂) := ⟨v₂⟩
        refine ⟨fun a b => ?_⟩
        have hreach : ∀ z : Fin k₂, H₂.Reachable v₂ z := by
          intro z
          by_cases hz : z = w₂
          · rw [hz]; obtain ⟨w⟩ := hvw
            exact walk_map_reachable (fun v => match v with | Sum.inl _ => w₂ | Sum.inr s => s.1)
              (fun _ _ h => hproj₂ h) w
          · rcases hcov (ι₂ w₁ w₂ z) with huz | hvz
            · exfalso
              rw [ι₂_ne_w₂ hz] at huz
              obtain ⟨w⟩ := huz
              exact hnot_uw (walk_inl_to_inr_hits_w1 G₁ G₂ w₁ w₂ hF₁ hF₂ w)
            · obtain ⟨w⟩ := hvz
              have hraw : H₂.Reachable v₂
                  (match ι₂ (k₁ := k₁) w₁ w₂ z with | Sum.inl _ => w₂ | Sum.inr s => s.1) :=
                walk_map_reachable (fun v => match v with | Sum.inl _ => w₂ | Sum.inr s => s.1)
                  (fun _ _ h => hproj₂ h) w
              rwa [ι₂_ne_w₂ hz] at hraw
        exact (hreach a).symm.trans (hreach b)
      have htr₂ : H₂.IsTree := ⟨hconn₂, hacyc₂⟩
      have hcard₂ := (SimpleGraph.isTree_iff_connected_and_card.mp htr₂).2
      rw [Nat.card_coe_set_eq, he₂, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₂
      have hnot_uw₁ : s(u₁, w₁) ∉ F₁ := by
        intro hmem
        have hadj : H₁.Adj u₁ w₁ := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hu₁⟩
        exact hnot_uw (hadj.reachable.map hhom₁₀)
      have hnot_diag₁ : ∀ e ∈ insert s(u₁, w₁) F₁, ¬ e.IsDiag := by
        intro e he; rcases he with rfl | he'
        · simpa [Sym2.mk_isDiag_iff] using hu₁
        · exact glued_not_diag_left G₁ hF₁ e he'
      have hconn₁' : (SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F₁)).Connected := by
        have : Nonempty (Fin k₁) := ⟨u₁⟩
        let H₁' := SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F₁)
        have hle₁ : H₁ ≤ H₁' := fun a b hab => by
          rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢; exact ⟨Set.mem_insert_of_mem _ hab.1, hab.2⟩
        have hadj_uw₁ : H₁'.Adj u₁ w₁ := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, hu₁⟩
        have hreach : ∀ x : Fin k₁, H₁'.Reachable u₁ x := by
          intro x
          rcases hcov (Sum.inl x) with hux | hvx
          · obtain ⟨w⟩ := hux
            have hw1 : H₁.Reachable u₁ x := walk_map_reachable (fun v => match v with | Sum.inl y => y | Sum.inr _ => w₁) (fun _ _ h => hproj₁ h) w
            exact hw1.map (SimpleGraph.Hom.ofLE hle₁)
          · obtain ⟨w⟩ := hvx
            have hw1 : H₁.Reachable w₁ x := walk_map_reachable (fun v => match v with | Sum.inl y => y | Sum.inr _ => w₁) (fun _ _ h => hproj₁ h) w
            exact hadj_uw₁.reachable.trans (hw1.map (SimpleGraph.Hom.ofLE hle₁))
        exact ⟨fun a b => (hreach a).symm.trans (hreach b)⟩
      have htr₁' : (SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F₁)).IsTree := by
        rw [SimpleGraph.isTree_iff_connected_and_card]
        refine ⟨hconn₁', ?_⟩
        have he₁' : (SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F₁)).edgeSet = insert s(u₁, w₁) F₁ :=
          edgeSet_fromEdgeSet_of_not_isDiag hnot_diag₁
        rw [Nat.card_coe_set_eq, he₁', Set.ncard_insert_of_notMem hnot_uw₁ (Set.toFinite _),
          Nat.card_eq_fintype_card, Fintype.card_fin]
        omega
      exact ⟨⟨hnot_uw₁, htr₁'⟩, htr₂⟩
  · rintro (⟨⟨hnot_uw₁, htr₁'⟩, htr₂⟩ | ⟨htr₁, ⟨hnot_wv₂, htr₂'⟩⟩)
    · change H.IsTree
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · have : Nonempty (GlueV k₁ k₂ w₂) := ⟨u₃⟩
        have hvw : H.Reachable v₃ (Sum.inl w₁) := by
          obtain ⟨w⟩ := htr₂.connected v₂ w₂
          have hw : H.Reachable (ι₂ w₁ w₂ v₂) (ι₂ w₁ w₂ w₂) := (w.map hhom₂).reachable
          rwa [ι₂_ne_w₂ hv₂, ι₂_w₂] at hw
        have huw : H.Reachable u₃ (Sum.inl w₁) := hadj_uv₃.reachable.trans hvw
        have hwalk₁ : ∀ {a b : Fin k₁},
            (SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F₁)).Walk a b →
            H.Reachable (Sum.inl a) (Sum.inl b) := by
          intro a b p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy _ ih =>
            have hstep : H.Reachable (Sum.inl x) (Sum.inl y) := by
              rw [SimpleGraph.fromEdgeSet_adj] at hxy
              rcases hxy.1 with heq | hmem
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huw
                · exact huw.symm
              · exact (hhom₁.map_adj (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩)).reachable
            exact hstep.trans ih
        have hreach_all : ∀ a : GlueV k₁ k₂ w₂, H.Reachable u₃ a := by
          intro a
          cases a with
          | inl x => obtain ⟨p⟩ := htr₁'.connected u₁ x; exact hwalk₁ p
          | inr z =>
            obtain ⟨p⟩ := htr₂.connected w₂ z.1
            have hw : H.Reachable (ι₂ w₁ w₂ w₂) (ι₂ w₁ w₂ z.1) := (p.map hhom₂).reachable
            rw [ι₂_w₂, ι₂_ne_w₂ z.2] at hw
            exact huw.trans hw
        exact ⟨fun a b => (hreach_all a).symm.trans (hreach_all b)⟩
      · have hcard₁' := (SimpleGraph.isTree_iff_connected_and_card.mp htr₁').2
        have hcard₂ := (SimpleGraph.isTree_iff_connected_and_card.mp htr₂).2
        have hnot_diag₁ : ∀ e ∈ insert s(u₁, w₁) F₁, ¬ e.IsDiag := by
          intro e he; rcases he with rfl | he'
          · simpa [Sym2.mk_isDiag_iff] using hu₁
          · exact glued_not_diag_left G₁ hF₁ e he'
        have he₁' : (SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F₁)).edgeSet = insert s(u₁, w₁) F₁ :=
          edgeSet_fromEdgeSet_of_not_isDiag hnot_diag₁
        have he₂ : H₂.edgeSet = F₂ := edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_right G₂ hF₂)
        rw [Nat.card_coe_set_eq, he₁', Set.ncard_insert_of_notMem hnot_uw₁ (Set.toFinite _),
          Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₁'
        rw [Nat.card_coe_set_eq, he₂, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₂
        rw [Nat.card_coe_set_eq, hcard_H]
        omega
    · change H.IsTree
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · have : Nonempty (GlueV k₁ k₂ w₂) := ⟨u₃⟩
        have huw : H.Reachable u₃ (Sum.inl w₁) := by
          obtain ⟨w⟩ := htr₁.connected u₁ w₁; exact (w.map hhom₁).reachable
        have hwv : H.Reachable (Sum.inl w₁) v₃ := huw.symm.trans hadj_uv₃.reachable
        have hwalk₂ : ∀ {a b : Fin k₂},
            (SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F₂)).Walk a b →
            H.Reachable (ι₂ w₁ w₂ a) (ι₂ w₁ w₂ b) := by
          intro a b p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy _ ih =>
            have hstep : H.Reachable (ι₂ w₁ w₂ x) (ι₂ w₁ w₂ y) := by
              rw [SimpleGraph.fromEdgeSet_adj] at hxy
              rcases hxy.1 with heq | hmem
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [ι₂_w₂, ι₂_ne_w₂ hv₂]; exact hwv
                · rw [ι₂_w₂, ι₂_ne_w₂ hv₂]; exact hwv.symm
              · exact (hhom₂.map_adj (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩)).reachable
            exact hstep.trans ih
        have hreach_all : ∀ a : GlueV k₁ k₂ w₂, H.Reachable (Sum.inl w₁) a := by
          intro a
          cases a with
          | inl x => obtain ⟨p⟩ := htr₁.connected w₁ x; exact (p.map hhom₁).reachable
          | inr z =>
            obtain ⟨p⟩ := htr₂'.connected w₂ z.1
            have hw := hwalk₂ p
            rwa [ι₂_w₂, ι₂_ne_w₂ z.2] at hw
        exact ⟨fun a b => (hreach_all a).symm.trans (hreach_all b)⟩
      · have hcard₁ := (SimpleGraph.isTree_iff_connected_and_card.mp htr₁).2
        have hcard₂' := (SimpleGraph.isTree_iff_connected_and_card.mp htr₂').2
        have he₁ : H₁.edgeSet = F₁ := edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_left G₁ hF₁)
        have hnot_diag₂ : ∀ e ∈ insert s(w₂, v₂) F₂, ¬ e.IsDiag := by
          intro e he; rcases he with rfl | he'
          · simpa [Sym2.mk_isDiag_iff] using hv₂.symm
          · exact glued_not_diag_right G₂ hF₂ e he'
        have he₂' : (SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F₂)).edgeSet = insert s(w₂, v₂) F₂ :=
          edgeSet_fromEdgeSet_of_not_isDiag hnot_diag₂
        rw [Nat.card_coe_set_eq, he₁, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₁
        rw [Nat.card_coe_set_eq, he₂', Set.ncard_insert_of_notMem hnot_wv₂ (Set.toFinite _),
          Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₂'
        rw [Nat.card_coe_set_eq]
        change H.edgeSet.ncard + 1 = Nat.card (GlueV k₁ k₂ w₂)
        rw [hcard_H]
        omega

open Classical in
private lemma glued_twoForests_card (hu₁ : u₁ ≠ w₁) (hv₂ : v₂ ≠ w₂) :
    {F : Set (Sym2 (GlueV k₁ k₂ w₂)) | F ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet ∧
      s(Sum.inl u₁, Sum.inr ⟨v₂, hv₂⟩) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(Sum.inl u₁, Sum.inr ⟨v₂, hv₂⟩) F)).IsTree}.ncard =
    {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, w₁) ∉ F ∧
      (SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F)).IsTree}.ncard * numSpanningTrees G₂ +
    numSpanningTrees G₁ *
      {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₂, v₂) ∉ F ∧
        (SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F)).IsTree}.ncard := by
  unfold numSpanningTrees
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let u₃ : GlueV k₁ k₂ w₂ := Sum.inl u₁
  let v₃ : GlueV k₁ k₂ w₂ := Sum.inr ⟨v₂, hv₂⟩
  let Trees₁ := {T : Set (Sym2 (Fin k₁)) | T ⊆ G₁.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let Trees₂ := {T : Set (Sym2 (Fin k₂)) | T ⊆ G₂.edgeSet ∧ (SimpleGraph.fromEdgeSet T).IsTree}
  let TwoF₁ := {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, w₁) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(u₁, w₁) F)).IsTree}
  let TwoF₂ := {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₂, v₂) ∉ F ∧
    (SimpleGraph.fromEdgeSet (insert s(w₂, v₂) F)).IsTree}
  let TwoF₃ := {F : Set (Sym2 (GlueV k₁ k₂ w₂)) | F ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet ∧
    s(u₃, v₃) ∉ F ∧ (SimpleGraph.fromEdgeSet (insert s(u₃, v₃) F)).IsTree}
  let fromSum : (TwoF₁ × Trees₂) ⊕ (Trees₁ × TwoF₂) → TwoF₃ := fun s =>
    match s with
    | Sum.inl (⟨F₁, hF₁, hnot₁, hTr₁⟩, ⟨T₂, hT₂, hTr₂⟩) =>
      let F := (Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' T₂)
      have hF : F ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet := by
        rw [gluedGraph_edgeSet]
        exact Set.union_subset
          (Set.Subset.trans (Set.image_mono hF₁) Set.subset_union_left)
          (Set.Subset.trans (Set.image_mono hT₂) Set.subset_union_right)
      ⟨F, hF, glued_term_not_mem G₁ G₂ u₁ w₁ w₂ v₂ hu₁ hv₂ hF,
        (glued_insert_twoForest_iff G₁ G₂ u₁ w₁ w₂ v₂ hu₁ hv₂ hF₁ hT₂).mpr (Or.inl ⟨⟨hnot₁, hTr₁⟩, hTr₂⟩)⟩
    | Sum.inr (⟨T₁, hT₁, hTr₁⟩, ⟨F₂, hF₂, hnot₂, hTr₂⟩) =>
      let F := (Sym2.map Sum.inl '' T₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂)
      have hF : F ⊆ (gluedGraph G₁ G₂ w₁ w₂).edgeSet := by
        rw [gluedGraph_edgeSet]
        exact Set.union_subset
          (Set.Subset.trans (Set.image_mono hT₁) Set.subset_union_left)
          (Set.Subset.trans (Set.image_mono hF₂) Set.subset_union_right)
      ⟨F, hF, glued_term_not_mem G₁ G₂ u₁ w₁ w₂ v₂ hu₁ hv₂ hF,
        (glued_insert_twoForest_iff G₁ G₂ u₁ w₁ w₂ v₂ hu₁ hv₂ hT₁ hF₂).mpr (Or.inr ⟨hTr₁, ⟨hnot₂, hTr₂⟩⟩)⟩
  have hbij : Function.Bijective fromSum := by
    constructor
    · intro s₁ s₂ h
      have hval := congrArg Subtype.val h
      cases s₁ with
      | inl p₁ =>
        rcases p₁ with ⟨⟨F₁, hF₁, hnot₁, hTr₁⟩, ⟨T₂, hT₂, _⟩⟩
        cases s₂ with
        | inl p₂ =>
          rcases p₂ with ⟨⟨F₁', hF₁', hnot₁', _⟩, ⟨T₂', hT₂', _⟩⟩
          have hL : F₁ = F₁' := by
            have h' := congrArg (leftEdges G₁ w₂) hval
            dsimp only [fromSum] at h'
            exact ((leftEdges_union G₁ G₂ w₁ w₂ hF₁ hT₂).symm.trans h').trans
              (leftEdges_union G₁ G₂ w₁ w₂ hF₁' hT₂')
          have hR : T₂ = T₂' := by
            have h' := congrArg (rightEdges G₂ w₁ w₂) hval
            dsimp only [fromSum] at h'
            exact ((rightEdges_union G₁ G₂ w₁ w₂ hF₁ hT₂).symm.trans h').trans
              (rightEdges_union G₁ G₂ w₁ w₂ hF₁' hT₂')
          subst hL; subst hR; rfl
        | inr q₂ =>
          rcases q₂ with ⟨⟨T₁', hT₁', hTr₁'⟩, ⟨F₂', hF₂', hnot₂', _⟩⟩
          have hL : F₁ = T₁' := by
            have h' := congrArg (leftEdges G₁ w₂) hval
            dsimp only [fromSum] at h'
            exact ((leftEdges_union G₁ G₂ w₁ w₂ hF₁ hT₂).symm.trans h').trans
              (leftEdges_union G₁ G₂ w₁ w₂ hT₁' hF₂')
          exfalso
          have hnot_diag₁ : ∀ e ∈ insert s(u₁, w₁) F₁, ¬ e.IsDiag := by
            intro e he; rcases he with rfl | he'
            · simpa [Sym2.mk_isDiag_iff] using hu₁
            · exact glued_not_diag_left G₁ hF₁ e he'
          have hcard1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
          rw [edgeSet_fromEdgeSet_of_not_isDiag hnot_diag₁, Nat.card_coe_set_eq,
            Set.ncard_insert_of_notMem hnot₁ (Set.toFinite _),
            Nat.card_eq_fintype_card, Fintype.card_fin] at hcard1
          have hcard2 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁').2
          rw [edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_left G₁ hT₁'),
            Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard2
          rw [hL] at hcard1; omega
      | inr q₁ =>
        rcases q₁ with ⟨⟨T₁, hT₁, hTr₁⟩, ⟨F₂, hF₂, hnot₂, _⟩⟩
        cases s₂ with
        | inl p₂ =>
          rcases p₂ with ⟨⟨F₁', hF₁', hnot₁', hTr₁'⟩, ⟨T₂', hT₂', _⟩⟩
          have hL : T₁ = F₁' := by
            have h' := congrArg (leftEdges G₁ w₂) hval
            dsimp only [fromSum] at h'
            exact ((leftEdges_union G₁ G₂ w₁ w₂ hT₁ hF₂).symm.trans h').trans
              (leftEdges_union G₁ G₂ w₁ w₂ hF₁' hT₂')
          exfalso
          have hnot_diag₁' : ∀ e ∈ insert s(u₁, w₁) F₁', ¬ e.IsDiag := by
            intro e he; rcases he with rfl | he'
            · simpa [Sym2.mk_isDiag_iff] using hu₁
            · exact glued_not_diag_left G₁ hF₁' e he'
          have hcard1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
          rw [edgeSet_fromEdgeSet_of_not_isDiag (glued_not_diag_left G₁ hT₁),
            Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard1
          have hcard2 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁').2
          rw [edgeSet_fromEdgeSet_of_not_isDiag hnot_diag₁', Nat.card_coe_set_eq,
            Set.ncard_insert_of_notMem hnot₁' (Set.toFinite _),
            Nat.card_eq_fintype_card, Fintype.card_fin] at hcard2
          rw [← hL] at hcard2; omega
        | inr q₂ =>
          rcases q₂ with ⟨⟨T₁', hT₁', _⟩, ⟨F₂', hF₂', hnot₂', _⟩⟩
          have hL : T₁ = T₁' := by
            have h' := congrArg (leftEdges G₁ w₂) hval
            dsimp only [fromSum] at h'
            exact ((leftEdges_union G₁ G₂ w₁ w₂ hT₁ hF₂).symm.trans h').trans
              (leftEdges_union G₁ G₂ w₁ w₂ hT₁' hF₂')
          have hR : F₂ = F₂' := by
            have h' := congrArg (rightEdges G₂ w₁ w₂) hval
            dsimp only [fromSum] at h'
            exact ((rightEdges_union G₁ G₂ w₁ w₂ hT₁ hF₂).symm.trans h').trans
              (rightEdges_union G₁ G₂ w₁ w₂ hT₁' hF₂')
          subst hL; subst hR; rfl
    · rintro ⟨F, hF, _, hTr⟩
      let F₁ := leftEdges G₁ w₂ F
      let F₂ := rightEdges G₂ w₁ w₂ F
      have hF₁ : F₁ ⊆ G₁.edgeSet := fun _ h => h.1
      have hF₂ : F₂ ⊆ G₂.edgeSet := fun _ h => h.1
      have hFeq : F = (Sym2.map Sum.inl '' F₁) ∪ (Sym2.map (ι₂ (k₁ := k₁) w₁ w₂) '' F₂) :=
        decomp_sub_glued G₁ G₂ w₁ w₂ hF
      have hcases := (glued_insert_twoForest_iff G₁ G₂ u₁ w₁ w₂ v₂ hu₁ hv₂ hF₁ hF₂).mp (hFeq ▸ hTr)
      rcases hcases with ⟨⟨hnot₁, hTr₁'⟩, hTr₂⟩ | ⟨hTr₁, ⟨hnot₂, hTr₂'⟩⟩
      · exact ⟨Sum.inl (⟨F₁, hF₁, hnot₁, hTr₁'⟩, ⟨F₂, hF₂, hTr₂⟩), Subtype.ext hFeq.symm⟩
      · exact ⟨Sum.inr (⟨F₁, hF₁, hTr₁⟩, ⟨F₂, hF₂, hnot₂, hTr₂'⟩), Subtype.ext hFeq.symm⟩
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_sum, Fintype.card_prod] at hcard
  simp only [← Nat.card_eq_fintype_card] at hcard
  exact hcard.symm

end SeriesGlue

end OMA.R5H1Proof

theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R5.H1 := by
  intro k₁ k₂ G₁ G₂ u₁ v₁ u₂ v₂ isPar huv₁ huv₂ hnot₁ hnot₂
  cases isPar
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hv₂' : v₂ ≠ u₂ := huv₂.symm
    let G := OMA.R5H1Proof.gluedGraph G₁ G₂ v₁ u₂
    let u₃ : OMA.R5H1Proof.GlueV k₁ k₂ u₂ := Sum.inl u₁
    let v₃ : OMA.R5H1Proof.GlueV k₁ k₂ u₂ := Sum.inr ⟨v₂, hv₂'⟩
    have huv₃ : u₃ ≠ v₃ := fun h => by dsimp [u₃, v₃] at h; cases h
    have hnot₃ : ¬ G.Adj u₃ v₃ :=
      OMA.R5H1Proof.gluedGraph_not_adj G₁ G₂ u₁ v₁ u₂ v₂ huv₁ hv₂'
    obtain ⟨G', u', v', huv', hnot', htau', htwo'⟩ :=
      OMA.R5H1Proof.numSpanningTrees_and_twoForest_transfer G u₃ v₃ huv₃ hnot₃
    have hcardV : Fintype.card (OMA.R5H1Proof.GlueV k₁ k₂ u₂) ≤ k₁ + k₂ := by
      have hcard_eq : Fintype.card (OMA.R5H1Proof.GlueV k₁ k₂ u₂) =
          Fintype.card (Fin k₁ ⊕ {z : Fin k₂ // z ≠ u₂}) :=
        Fintype.card_congr (Equiv.refl _)
      have hle : Fintype.card {z : Fin k₂ // z ≠ u₂} ≤ k₂ :=
        (Fintype.card_subtype_le (fun z : Fin k₂ => z ≠ u₂)).trans_eq (Fintype.card_fin k₂)
      rw [hcard_eq, Fintype.card_sum, Fintype.card_fin]
      exact Nat.add_le_add_left (by convert hle) k₁
    refine ⟨Fintype.card (OMA.R5H1Proof.GlueV k₁ k₂ u₂), G', u', v', huv', hnot', hcardV, ?_, ?_⟩
    · rw [htau']
      exact OMA.R5H1Proof.glued_numSpanningTrees G₁ G₂ v₁ u₂
    · rw [htwo']
      exact OMA.R5H1Proof.glued_twoForests_card G₁ G₂ u₁ v₁ u₂ v₂ huv₁ hv₂'
  · simp only [↓reduceIte]
    let G := OMA.R5H1Proof.parGraph G₁ G₂ u₁ v₁ u₂ v₂
    let u₃ : OMA.R5H1Proof.ParV k₁ k₂ u₂ v₂ := Sum.inl u₁
    let v₃ : OMA.R5H1Proof.ParV k₁ k₂ u₂ v₂ := Sum.inl v₁
    have huv₃ : u₃ ≠ v₃ := fun h => huv₁ (Sum.inl.inj h)
    have hnot₃ : ¬ G.Adj u₃ v₃ :=
      OMA.R5H1Proof.parGraph_not_adj G₁ G₂ u₁ v₁ u₂ v₂ hnot₁ hnot₂
    obtain ⟨G', u', v', huv', hnot', htau', htwo'⟩ :=
      OMA.R5H1Proof.numSpanningTrees_and_twoForest_transfer G u₃ v₃ huv₃ hnot₃
    have hcardV : Fintype.card (OMA.R5H1Proof.ParV k₁ k₂ u₂ v₂) ≤ k₁ + k₂ := by
      have hcard_eq : Fintype.card (OMA.R5H1Proof.ParV k₁ k₂ u₂ v₂) =
          Fintype.card (Fin k₁ ⊕ {z : Fin k₂ // z ≠ u₂ ∧ z ≠ v₂}) :=
        Fintype.card_congr (Equiv.refl _)
      have hle : Fintype.card {z : Fin k₂ // z ≠ u₂ ∧ z ≠ v₂} ≤ k₂ :=
        (Fintype.card_subtype_le (fun z : Fin k₂ => z ≠ u₂ ∧ z ≠ v₂)).trans_eq (Fintype.card_fin k₂)
      rw [hcard_eq, Fintype.card_sum, Fintype.card_fin]
      exact Nat.add_le_add_left (by convert hle) k₁
    refine ⟨Fintype.card (OMA.R5H1Proof.ParV k₁ k₂ u₂ v₂), G', u', v', huv', hnot', hcardV, ?_, ?_⟩
    · rw [htau']
      exact OMA.R5H1Proof.par_numSpanningTrees G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂
    · rw [htwo']
      exact OMA.R5H1Proof.par_twoForests_card G₁ G₂ u₁ v₁ u₂ v₂ huv₁ huv₂ hnot₁ hnot₂

