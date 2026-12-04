import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R4

-- Problem: opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R4.H1
-- Credit: @zhongyuhaole

namespace OMA.R4H1Proof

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

private lemma walk_map_reachable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b : V, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b))
    {x y : V} (w : G.Walk x y) : H.Reachable (f x) (f y) := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab w' ih =>
    rcases hf a b hab with heq | hadj
    · rw [heq]; exact ih
    · exact hadj.reachable.trans ih

private lemma isAcyclic_of_inj_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) (hH : H.IsAcyclic) : G.IsAcyclic := by
  intro a c hc
  exact hH (c.map f) (hc.map hf)

private lemma set_ncard_transport {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (G : SimpleGraph V) (S₀ : Set (Sym2 V))
    (hS₀ : ∀ x ∈ S₀, ¬ x.IsDiag) (hdisj : Disjoint G.edgeSet S₀) :
    let G' : SimpleGraph W := G.comap e.symm
    {F : Set (Sym2 W) | F ⊆ G'.edgeSet ∧ Disjoint F (Sym2.map e '' S₀) ∧
      (SimpleGraph.fromEdgeSet (F ∪ (Sym2.map e '' S₀))).IsTree}.ncard =
    {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ Disjoint F S₀ ∧
      (SimpleGraph.fromEdgeSet (F ∪ S₀)).IsTree}.ncard := by
  classical
  intro G'
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hmem_map : ∀ F : Set (Sym2 V), F ⊆ G.edgeSet → Sym2.map e '' F ⊆ G'.edgeSet := by
    intro F hF x hx
    obtain ⟨y, hy, rfl⟩ := hx
    induction y using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := hF hy
      show G.Adj (e.symm (e a)) (e.symm (e b))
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
  let toFun :
      {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ Disjoint F S₀ ∧ (SimpleGraph.fromEdgeSet (F ∪ S₀)).IsTree} →
      {F : Set (Sym2 W) | F ⊆ G'.edgeSet ∧ Disjoint F (Sym2.map e '' S₀) ∧
        (SimpleGraph.fromEdgeSet (F ∪ (Sym2.map e '' S₀))).IsTree} :=
    fun ⟨F, hF, hD, hTr⟩ =>
      ⟨Sym2.map e '' F, hmem_map F hF,
        Set.disjoint_image_of_injective (Sym2.map.injective e.injective) hD,
        by
          have hun : Sym2.map e '' (F ∪ S₀) = (Sym2.map e '' F) ∪ (Sym2.map e '' S₀) :=
            Set.image_union _ _ _
          rw [← hun]
          exact (isTree_iso (hiso (F ∪ S₀))).mp hTr⟩
  refine (Fintype.card_of_bijective (f := toFun) ⟨?_, ?_⟩).symm
  · rintro ⟨F1, _, _, _⟩ ⟨F2, _, _, _⟩ h
    apply Subtype.ext
    exact (Set.image_injective.mpr (Sym2.map.injective e.injective)) (congrArg Subtype.val h)
  · rintro ⟨F', hF', hD', hTr'⟩
    let F : Set (Sym2 V) := Sym2.map e.symm '' F'
    have hmap : Sym2.map e '' F = F' := by
      ext x
      simp only [F, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hy
      · intro hx; exact ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, by simp [Sym2.map_map]⟩
    have hF_sub : F ⊆ G.edgeSet := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := hx
      induction y using Sym2.ind with
      | _ a b => exact hF' hy
    have hD : Disjoint F S₀ := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      have hx1' : Sym2.map e x ∈ F' := hmap ▸ Set.mem_image_of_mem _ hx1
      have hx2' : Sym2.map e x ∈ Sym2.map e '' S₀ := Set.mem_image_of_mem _ hx2
      exact Set.disjoint_left.mp hD' hx1' hx2'
    have hTr : (SimpleGraph.fromEdgeSet (F ∪ S₀)).IsTree := by
      rw [isTree_iso (hiso (F ∪ S₀)), Set.image_union, hmap]
      exact hTr'
    exact ⟨⟨F, hF_sub, hD, hTr⟩, Subtype.ext hmap⟩

end Helpers

section TwoSum

private abbrev GlueV (k₁ k₂ : ℕ) (w₁ z₁ : Fin k₂) :=
  Fin k₁ ⊕ {y : Fin k₂ // y ≠ w₁ ∧ y ≠ z₁}

private lemma card_glueV {k₁ k₂ : ℕ} {w₁ z₁ : Fin k₂} (hwz : w₁ ≠ z₁) :
    Fintype.card (GlueV k₁ k₂ w₁ z₁) + 2 = k₁ + k₂ := by
  classical
  rw [Fintype.card_sum, Fintype.card_fin]
  have hsub : Fintype.card {y : Fin k₂ // y ≠ w₁ ∧ y ≠ z₁} =
      (Finset.univ \ ({w₁, z₁} : Finset (Fin k₂))).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [not_or]
  rw [hsub, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_pair hwz]
  have hk2 : 2 ≤ k₂ := by
    have := Finset.card_le_univ ({w₁, z₁} : Finset (Fin k₂))
    rw [Finset.card_pair hwz, Fintype.card_fin] at this
    exact this
  omega

private def emb₁ {k₁ k₂ : ℕ} {w₁ z₁ : Fin k₂} : Fin k₁ → GlueV k₁ k₂ w₁ z₁ := Sum.inl

private def emb₂ {k₁ k₂ : ℕ} (u₂ v₂ : Fin k₁) (w₁ z₁ : Fin k₂) (x : Fin k₂) :
    GlueV k₁ k₂ w₁ z₁ :=
  if h1 : x = w₁ then Sum.inl u₂
  else if h2 : x = z₁ then Sum.inl v₂
  else Sum.inr ⟨x, h1, h2⟩

private lemma emb₁_inj {k₁ k₂ : ℕ} {w₁ z₁ : Fin k₂} :
    Function.Injective (emb₁ (k₁ := k₁) (k₂ := k₂) (w₁ := w₁) (z₁ := z₁)) :=
  Sum.inl_injective

private lemma emb₂_w₁ {k₁ k₂ : ℕ} (u₂ v₂ : Fin k₁) (w₁ z₁ : Fin k₂) :
    emb₂ u₂ v₂ w₁ z₁ w₁ = Sum.inl u₂ := by
  simp [emb₂]

private lemma emb₂_z₁ {k₁ k₂ : ℕ} (u₂ v₂ : Fin k₁) {w₁ z₁ : Fin k₂} (hwz : w₁ ≠ z₁) :
    emb₂ u₂ v₂ w₁ z₁ z₁ = Sum.inl v₂ := by
  simp [emb₂, hwz.symm]

private lemma emb₂_inj {k₁ k₂ : ℕ} {u₂ v₂ : Fin k₁} (huv : u₂ ≠ v₂) (w₁ z₁ : Fin k₂) :
    Function.Injective (emb₂ u₂ v₂ w₁ z₁) := by
  intro a b h
  unfold emb₂ at h
  by_cases ha1 : a = w₁ <;> by_cases hb1 : b = w₁
  · exact ha1.trans hb1.symm
  · simp only [ha1, hb1, ↓reduceDIte] at h
    by_cases hb2 : b = z₁
    · simp only [hb2, ↓reduceDIte, Sum.inl.injEq] at h
      exact (huv h).elim
    · simp only [hb2, ↓reduceDIte] at h
      exact (Sum.inl_ne_inr h).elim
  · simp only [ha1, hb1, ↓reduceDIte] at h
    by_cases ha2 : a = z₁
    · simp only [ha2, ↓reduceDIte, Sum.inl.injEq] at h
      exact (huv h.symm).elim
    · simp only [ha2, ↓reduceDIte] at h
      exact (Sum.inr_ne_inl h).elim
  · simp only [ha1, hb1, ↓reduceDIte] at h
    by_cases ha2 : a = z₁ <;> by_cases hb2 : b = z₁
    · exact ha2.trans hb2.symm
    · simp only [ha2, hb2, ↓reduceDIte] at h
      exact (Sum.inl_ne_inr h).elim
    · simp only [ha2, hb2, ↓reduceDIte] at h
      exact (Sum.inr_ne_inl h).elim
    · simp only [ha2, hb2, ↓reduceDIte, Sum.inr.injEq, Subtype.mk.injEq] at h
      exact h

private lemma emb₂_eq_inl {k₁ k₂ : ℕ} {u₂ v₂ : Fin k₁} {w₁ z₁ : Fin k₂}
    {x : Fin k₂} {y : Fin k₁} (h : emb₂ u₂ v₂ w₁ z₁ x = Sum.inl y) :
    (x = w₁ ∧ y = u₂) ∨ (x = z₁ ∧ y = v₂) := by
  unfold emb₂ at h
  by_cases h1 : x = w₁
  · simp only [h1, ↓reduceDIte, Sum.inl.injEq] at h
    exact Or.inl ⟨h1, h.symm⟩
  · simp only [h1, ↓reduceDIte] at h
    by_cases h2 : x = z₁
    · simp only [h2, ↓reduceDIte, Sum.inl.injEq] at h
      exact Or.inr ⟨h2, h.symm⟩
    · simp only [h2, ↓reduceDIte] at h
      exact (Sum.inr_ne_inl h).elim

private lemma map_emb₁_ne_emb₂ {k₁ k₂ : ℕ} {u₂ v₂ : Fin k₁} {w₁ z₁ : Fin k₂}
    {e₁ : Sym2 (Fin k₁)} {e₂ : Sym2 (Fin k₂)}
    (hnd : ¬ e₂.IsDiag) (hne : e₂ ≠ s(w₁, z₁)) :
    Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) e₁ ≠ Sym2.map (emb₂ u₂ v₂ w₁ z₁) e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ x y =>
      intro h
      rw [Sym2.mk_isDiag_iff] at hnd
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
      have hxy : ((x = w₁ ∧ y = z₁) ∨ (x = z₁ ∧ y = w₁)) → False := by
        intro hc
        apply hne
        rw [Sym2.eq_iff]
        exact hc
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases emb₂_eq_inl h1.symm with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
        rcases emb₂_eq_inl h2.symm with ⟨hy, _⟩ | ⟨hy, _⟩
        · exact hnd (hx.trans hy.symm)
        · exact hxy (Or.inl ⟨hx, hy⟩)
        · exact hxy (Or.inr ⟨hx, hy⟩)
        · exact hnd (hx.trans hy.symm)
      · rcases emb₂_eq_inl h1.symm with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
        rcases emb₂_eq_inl h2.symm with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact hnd (hx.trans hy.symm)
        · exact hxy (Or.inr ⟨hx, hy⟩)
        · exact hxy (Or.inl ⟨hx, hy⟩)
        · exact hnd (hx.trans hy.symm)

private lemma path_in_glued_stays_one_side {k₁ k₂ : ℕ} {u₂ v₂ : Fin k₁} {w₁ z₁ : Fin k₂}
    (huv : u₂ ≠ v₂) (hwz : w₁ ≠ z₁)
    {S₁ : Set (Sym2 (Fin k₁))} {S₂ : Set (Sym2 (Fin k₂))}
    (hnd₁ : ∀ e ∈ S₁, ¬ e.IsDiag) (hnd₂ : ∀ e ∈ S₂, ¬ e.IsDiag)
    (hnot₂ : s(w₁, z₁) ∉ S₂) :
    let S := (Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' S₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' S₂)
    (SimpleGraph.fromEdgeSet S).Reachable (Sum.inl u₂) (Sum.inl v₂) →
    (SimpleGraph.fromEdgeSet S₁).Reachable u₂ v₂ ∨ (SimpleGraph.fromEdgeSet S₂).Reachable w₁ z₁ := by
  intro S hreach
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  -- Helper: a walk starting at Sum.inl y (y ≠ u₂) that avoids Sum.inl u₂ and ends at Sum.inl v₂
  -- without revisiting Sum.inl v₂ early stays in S₁!
  have hstay₁ : ∀ {a : Fin k₁} (w : (SimpleGraph.fromEdgeSet S).Walk (Sum.inl a) (Sum.inl v₂)),
      w.IsPath → Sum.inl u₂ ∉ w.support →
      (SimpleGraph.fromEdgeSet S₁).Reachable a v₂ := by
    intro a w hw hno_u
    -- Induction on w.length!
    generalize hlen : w.length = L
    induction L using Nat.strong_induction_on generalizing a with
    | h L ih =>
      cases w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x y z hxy w' =>
        have hno_u' : Sum.inl u₂ ∉ w'.support := fun hm => hno_u (by simp [hm])
        have hw' : w'.IsPath := hw.of_cons
        have ha_ne_v : a ≠ v₂ := by
          intro h; subst h
          have hmem : Sum.inl a ∈ w'.support := SimpleGraph.Walk.end_mem_support w'
          have hnd_s := hw.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_s
          exact hnd_s.1 hmem
        have ha_ne_u : a ≠ u₂ := fun h => hno_u (by simp [h])
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        rcases hxy.1 with ⟨e, he, heq⟩ | ⟨e, he, heq⟩
        · induction e using Sym2.ind with
          | _ p₁ p₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨hp₁, hy⟩ | ⟨hy, hp₂⟩
            · have hp₁' : p₁ = a := Sum.inl.inj hp₁
              subst hp₁'; subst hy
              have hadj : (SimpleGraph.fromEdgeSet S₁).Adj p₁ p₂ := by
                rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨he, by simpa [Sym2.mk_isDiag_iff] using hnd₁ _ he⟩
              exact hadj.reachable.trans (ih w'.length (by simp [← hlen]) w' hw' hno_u' rfl)
            · have hp₂' : p₂ = a := Sum.inl.inj hp₂
              subst hp₂'; subst hy
              have hadj : (SimpleGraph.fromEdgeSet S₁).Adj p₂ p₁ := by
                rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨by simpa [Sym2.eq_swap] using he, (by simpa [Sym2.mk_isDiag_iff] using hnd₁ _ he : p₁ ≠ p₂).symm⟩
              exact hadj.reachable.trans (ih w'.length (by simp [← hlen]) w' hw' hno_u' rfl)
        · induction e using Sym2.ind with
          | _ p₁ p₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨hp₁, _⟩ | ⟨_, hp₂⟩
            · rcases emb₂_eq_inl hp₁ with ⟨_, h⟩ | ⟨_, h⟩
              · exact (ha_ne_u h).elim
              · exact (ha_ne_v h).elim
            · rcases emb₂_eq_inl hp₂ with ⟨_, h⟩ | ⟨_, h⟩
              · exact (ha_ne_u h).elim
              · exact (ha_ne_v h).elim
  have hstay₂ : ∀ {x : {y : Fin k₂ // y ≠ w₁ ∧ y ≠ z₁}}
      (w : (SimpleGraph.fromEdgeSet S).Walk (Sum.inr x) (Sum.inl v₂)),
      w.IsPath → Sum.inl u₂ ∉ w.support →
      (SimpleGraph.fromEdgeSet S₂).Reachable x.1 z₁ := by
    intro x w hw hno_u
    generalize hlen : w.length = L
    induction L using Nat.strong_induction_on generalizing x with
    | h L ih =>
      cases w with
      | @cons a b c hab w' =>
        have hno_u' : Sum.inl u₂ ∉ w'.support := fun hm => hno_u (by simp [hm])
        have hw' : w'.IsPath := hw.of_cons
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        rcases hab.1 with ⟨e, _, heq⟩ | ⟨e, he, heq⟩
        · induction e using Sym2.ind with
          | _ p₁ p₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact (Sum.inl_ne_inr h1).elim
            · exact (Sum.inl_ne_inr h2).elim
        · induction e using Sym2.ind with
          | _ p₁ p₂ =>
            have hstep : ∀ q₁ q₂ : Fin k₂, s(q₁, q₂) ∈ S₂ →
                emb₂ u₂ v₂ w₁ z₁ q₁ = Sum.inr x → emb₂ u₂ v₂ w₁ z₁ q₂ = b →
                (SimpleGraph.fromEdgeSet S₂).Reachable x.1 z₁ := by
              intro q₁ q₂ hq hq₁ hq₂
              have hq₁_eq : q₁ = x.1 := by
                have hx_emb : emb₂ u₂ v₂ w₁ z₁ x.1 = Sum.inr x := by
                  unfold emb₂; rw [dif_neg x.2.1, dif_neg x.2.2]
                exact emb₂_inj huv w₁ z₁ (hq₁.trans hx_emb.symm)
              subst hq₁_eq
              have hadj : (SimpleGraph.fromEdgeSet S₂).Adj x.1 q₂ := by
                rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨hq, by simpa [Sym2.mk_isDiag_iff] using hnd₂ _ hq⟩
              by_cases hq2w : q₂ = w₁
              · subst hq2w
                rw [emb₂_w₁] at hq₂
                subst hq₂
                exact (hno_u' (SimpleGraph.Walk.start_mem_support w')).elim
              · by_cases hq2z : q₂ = z₁
                · subst hq2z; exact hadj.reachable
                · have hb_eq : b = Sum.inr ⟨q₂, hq2w, hq2z⟩ := by
                    rw [← hq₂]; unfold emb₂; rw [dif_neg hq2w, dif_neg hq2z]
                  subst hb_eq
                  exact hadj.reachable.trans (ih w'.length (by simp [← hlen]) w' hw' hno_u' rfl)
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · exact hstep p₁ p₂ he h1 h2
            · exact hstep p₂ p₁ (by simpa [Sym2.eq_swap] using he) h1 h2
  -- Now inspect the first step of p!
  cases p with
  | nil => exact (huv rfl).elim
  | @cons a b c hab p' =>
    have hp' : p'.IsPath := hp.of_cons
    have hno_u' : Sum.inl u₂ ∉ p'.support := by
      have hnd_s := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd_s
      exact hnd_s.1
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    rcases hab.1 with ⟨e, he, heq⟩ | ⟨e, he, heq⟩
    · left
      induction e using Sym2.ind with
      | _ p₁ p₂ =>
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨hp₁, hb⟩ | ⟨hb, hp₂⟩
        · have hp₁' : p₁ = u₂ := Sum.inl.inj hp₁
          subst hp₁'; subst hb
          have hadj : (SimpleGraph.fromEdgeSet S₁).Adj p₁ p₂ := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨he, by simpa [Sym2.mk_isDiag_iff] using hnd₁ _ he⟩
          exact hadj.reachable.trans (hstay₁ p' hp' hno_u')
        · have hp₂' : p₂ = u₂ := Sum.inl.inj hp₂
          subst hp₂'; subst hb
          have hadj : (SimpleGraph.fromEdgeSet S₁).Adj p₂ p₁ := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨by simpa [Sym2.eq_swap] using he, (by simpa [Sym2.mk_isDiag_iff] using hnd₁ _ he : p₁ ≠ p₂).symm⟩
          exact hadj.reachable.trans (hstay₁ p' hp' hno_u')
    · right
      induction e using Sym2.ind with
      | _ p₁ p₂ =>
        have hstep0 : ∀ q₁ q₂ : Fin k₂, s(q₁, q₂) ∈ S₂ →
            emb₂ u₂ v₂ w₁ z₁ q₁ = Sum.inl u₂ → emb₂ u₂ v₂ w₁ z₁ q₂ = b →
            (SimpleGraph.fromEdgeSet S₂).Reachable w₁ z₁ := by
          intro q₁ q₂ hq hq₁ hq₂
          have hq₁w : q₁ = w₁ := by
            rcases emb₂_eq_inl hq₁ with ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · exact (huv h).elim
          subst hq₁w
          have hadj : (SimpleGraph.fromEdgeSet S₂).Adj q₁ q₂ := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨hq, by simpa [Sym2.mk_isDiag_iff] using hnd₂ _ hq⟩
          by_cases hq2w : q₂ = q₁
          · exact (hadj.ne hq2w.symm).elim
          · by_cases hq2z : q₂ = z₁
            · subst hq2z; exact (hnot₂ hq).elim
            · have hb_eq : b = Sum.inr ⟨q₂, hq2w, hq2z⟩ := by
                rw [← hq₂]; unfold emb₂; rw [dif_neg hq2w, dif_neg hq2z]
              subst hb_eq
              exact hadj.reachable.trans (hstay₂ p' hp' hno_u')
        rw [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact hstep0 p₁ p₂ he h1 h2
        · exact hstep0 p₂ p₁ (by simpa [Sym2.eq_swap] using he) h1 h2

private lemma twoSum_isTree_iff {k₁ k₂ : ℕ} {u₂ v₂ : Fin k₁} {w₁ z₁ : Fin k₂}
    (huv : u₂ ≠ v₂) (hwz : w₁ ≠ z₁)
    {S₁ : Set (Sym2 (Fin k₁))} {S₂ : Set (Sym2 (Fin k₂))}
    (hnd₁ : ∀ e ∈ S₁, ¬ e.IsDiag) (hnd₂ : ∀ e ∈ S₂, ¬ e.IsDiag)
    (hnot₁ : s(u₂, v₂) ∉ S₁) (hnot₂ : s(w₁, z₁) ∉ S₂) :
    let S := (Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' S₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' S₂)
    (SimpleGraph.fromEdgeSet S).IsTree ↔
      (((SimpleGraph.fromEdgeSet S₁).IsTree ∧ (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) S₂)).IsTree) ∨
       ((SimpleGraph.fromEdgeSet (insert s(u₂, v₂) S₁)).IsTree ∧ (SimpleGraph.fromEdgeSet S₂).IsTree)) := by
  classical
  intro S
  have hS_nd : ∀ e ∈ S, ¬ e.IsDiag := by
    intro e he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · induction x using Sym2.ind with
      | _ a b =>
        have h := hnd₁ _ hx
        rw [Sym2.mk_isDiag_iff] at h
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun heq => h (emb₁_inj heq)
    · induction x using Sym2.ind with
      | _ a b =>
        have h := hnd₂ _ hx
        rw [Sym2.mk_isDiag_iff] at h
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun heq => h (emb₂_inj huv w₁ z₁ heq)
  have hS_edge : (SimpleGraph.fromEdgeSet S).edgeSet = S :=
    edgeSet_fromEdgeSet_of_not_isDiag hS_nd
  have hS₁_edge : (SimpleGraph.fromEdgeSet S₁).edgeSet = S₁ :=
    edgeSet_fromEdgeSet_of_not_isDiag hnd₁
  have hS₂_edge : (SimpleGraph.fromEdgeSet S₂).edgeSet = S₂ :=
    edgeSet_fromEdgeSet_of_not_isDiag hnd₂
  have hS₁_ins_edge : (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) S₁)).edgeSet = insert s(u₂, v₂) S₁ := by
    refine edgeSet_fromEdgeSet_of_not_isDiag fun e he => ?_
    rcases he with rfl | he
    · simpa [Sym2.mk_isDiag_iff] using huv
    · exact hnd₁ e he
  have hS₂_ins_edge : (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) S₂)).edgeSet = insert s(w₁, z₁) S₂ := by
    refine edgeSet_fromEdgeSet_of_not_isDiag fun e he => ?_
    rcases he with rfl | he
    · simpa [Sym2.mk_isDiag_iff] using hwz
    · exact hnd₂ e he
  have hdisj : Disjoint (Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' S₁)
      (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' S₂) := by
    rw [Set.disjoint_left]
    rintro x ⟨e₁, _, rfl⟩ ⟨e₂, he₂, heq⟩
    exact map_emb₁_ne_emb₂ (hnd₂ e₂ he₂) (fun h => hnot₂ (h ▸ he₂)) heq.symm
  have hS_ncard : S.ncard = S₁.ncard + S₂.ncard := by
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective emb₁_inj),
      Set.ncard_image_of_injective _ (Sym2.map.injective (emb₂_inj huv w₁ z₁))]
  have hcardV := card_glueV (k₁ := k₁) hwz
  constructor
  · intro hTr
    have hcardS := (SimpleGraph.isTree_iff_connected_and_card.mp hTr).2
    rw [hS_edge, Nat.card_coe_set_eq, hS_ncard, Nat.card_eq_fintype_card] at hcardS
    have hsum_card : S₁.ncard + S₂.ncard + 3 = k₁ + k₂ := by omega
    let hhom₁ : SimpleGraph.fromEdgeSet S₁ →g SimpleGraph.fromEdgeSet S :=
      { toFun := emb₁
        map_rel' := fun {a b} hab => by
          rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
          exact ⟨Or.inl ⟨s(a, b), hab.1, rfl⟩, fun h => hab.2 (emb₁_inj h)⟩ }
    let hhom₂ : SimpleGraph.fromEdgeSet S₂ →g SimpleGraph.fromEdgeSet S :=
      { toFun := emb₂ u₂ v₂ w₁ z₁
        map_rel' := fun {a b} hab => by
          rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
          exact ⟨Or.inr ⟨s(a, b), hab.1, rfl⟩, fun h => hab.2 (emb₂_inj huv w₁ z₁ h)⟩ }
    have hacyc₁ : (SimpleGraph.fromEdgeSet S₁).IsAcyclic :=
      isAcyclic_of_inj_hom hhom₁ emb₁_inj hTr.isAcyclic
    have hacyc₂ : (SimpleGraph.fromEdgeSet S₂).IsAcyclic :=
      isAcyclic_of_inj_hom hhom₂ (emb₂_inj huv w₁ z₁) hTr.isAcyclic
    -- Connectivity of insert s(u₂, v₂) S₁ via projection π₁
    have hconn₁_ins : (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) S₁)).Connected := by
      have : Nonempty (Fin k₁) := ⟨u₂⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := hTr.connected (Sum.inl a) (Sum.inl b)
      let π₁ : GlueV k₁ k₂ w₁ z₁ → Fin k₁ := Sum.elim id (fun _ => u₂)
      have hπ₁_emb₂ : ∀ x : Fin k₂, π₁ (emb₂ u₂ v₂ w₁ z₁ x) = if x = z₁ then v₂ else u₂ := by
        intro x
        unfold emb₂
        by_cases h1 : x = w₁
        · have : x ≠ z₁ := fun h => hwz (h1.symm.trans h)
          rw [dif_pos h1, if_neg this]; rfl
        · by_cases h2 : x = z₁
          · rw [dif_neg h1, dif_pos h2, if_pos h2]; rfl
          · rw [dif_neg h1, dif_neg h2, if_neg h2]; rfl
      have hπ₁ : ∀ x y : GlueV k₁ k₂ w₁ z₁, (SimpleGraph.fromEdgeSet S).Adj x y →
          π₁ x = π₁ y ∨ (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) S₁)).Adj (π₁ x) (π₁ y) := by
        intro x y hxy
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        rcases hxy.1 with ⟨e, he, heq⟩ | ⟨e, he, heq⟩
        · induction e using Sym2.ind with
          | _ p₁ p₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · right; simp only [emb₁, π₁, Sum.elim_inl, id_eq]; rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨Or.inr he, by simpa [Sym2.mk_isDiag_iff] using hnd₁ _ he⟩
            · right; simp only [emb₁, π₁, Sum.elim_inl, id_eq]; rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨Or.inr (by simpa [Sym2.eq_swap] using he), (by simpa [Sym2.mk_isDiag_iff] using hnd₁ _ he : p₁ ≠ p₂).symm⟩
        · induction e using Sym2.ind with
          | _ p₁ p₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hπ₁_emb₂, hπ₁_emb₂]
              by_cases hp1 : p₁ = z₁ <;> by_cases hp2 : p₂ = z₁
              · simp [hp1, hp2]
              · rw [if_pos hp1, if_neg hp2]; right; rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv.symm⟩
              · rw [if_neg hp1, if_pos hp2]; right; rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨Set.mem_insert _ _, huv⟩
              · rw [if_neg hp1, if_neg hp2]; exact Or.inl rfl
            · rw [hπ₁_emb₂, hπ₁_emb₂]
              by_cases hp1 : p₁ = z₁ <;> by_cases hp2 : p₂ = z₁
              · simp [hp1, hp2]
              · rw [if_neg hp2, if_pos hp1]; right; rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨Set.mem_insert _ _, huv⟩
              · rw [if_pos hp2, if_neg hp1]; right; rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, huv.symm⟩
              · rw [if_neg hp2, if_neg hp1]; exact Or.inl rfl
      simpa [π₁] using walk_map_reachable π₁ hπ₁ w
    -- Connectivity of insert s(w₁, z₁) S₂ via projection π₂
    have hconn₂_ins : (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) S₂)).Connected := by
      have : Nonempty (Fin k₂) := ⟨w₁⟩
      refine ⟨fun a b => ?_⟩
      obtain ⟨w⟩ := hTr.connected (emb₂ u₂ v₂ w₁ z₁ a) (emb₂ u₂ v₂ w₁ z₁ b)
      let π₂ : GlueV k₁ k₂ w₁ z₁ → Fin k₂ :=
        Sum.elim (fun y => if y = v₂ then z₁ else w₁) Subtype.val
      have hπ₂_emb₂ : ∀ x : Fin k₂, π₂ (emb₂ u₂ v₂ w₁ z₁ x) = x := by
        intro x
        unfold emb₂
        by_cases h1 : x = w₁
        · simp [h1, π₂, huv]
        · by_cases h2 : x = z₁
          · rw [dif_neg h1, dif_pos h2]; simp [π₂, h2]
          · simp [h1, h2, π₂]
      have hπ₂ : ∀ x y : GlueV k₁ k₂ w₁ z₁, (SimpleGraph.fromEdgeSet S).Adj x y →
          π₂ x = π₂ y ∨ (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) S₂)).Adj (π₂ x) (π₂ y) := by
        intro x y hxy
        rw [SimpleGraph.fromEdgeSet_adj] at hxy
        rcases hxy.1 with ⟨e, _, heq⟩ | ⟨e, he, heq⟩
        · induction e using Sym2.ind with
          | _ p₁ p₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp only [emb₁, π₂, Sum.elim_inl]
              by_cases hp1 : p₁ = v₂ <;> by_cases hp2 : p₂ = v₂
              · simp [hp1, hp2]
              · rw [if_pos hp1, if_neg hp2]; right; rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, hwz.symm⟩
              · rw [if_neg hp1, if_pos hp2]; right; rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨Set.mem_insert _ _, hwz⟩
              · rw [if_neg hp1, if_neg hp2]; exact Or.inl rfl
            · simp only [emb₁, π₂, Sum.elim_inl]
              by_cases hp1 : p₁ = v₂ <;> by_cases hp2 : p₂ = v₂
              · simp [hp1, hp2]
              · rw [if_neg hp2, if_pos hp1]; right; rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨Set.mem_insert _ _, hwz⟩
              · rw [if_pos hp2, if_neg hp1]; right; rw [SimpleGraph.fromEdgeSet_adj]
                exact ⟨by rw [Sym2.eq_swap]; exact Set.mem_insert _ _, hwz.symm⟩
              · rw [if_neg hp2, if_neg hp1]; exact Or.inl rfl
        · induction e using Sym2.ind with
          | _ p₁ p₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hπ₂_emb₂, hπ₂_emb₂]; right; rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨Or.inr he, by simpa [Sym2.mk_isDiag_iff] using hnd₂ _ he⟩
            · rw [hπ₂_emb₂, hπ₂_emb₂]; right; rw [SimpleGraph.fromEdgeSet_adj]
              exact ⟨Or.inr (by simpa [Sym2.eq_swap] using he), (by simpa [Sym2.mk_isDiag_iff] using hnd₂ _ he : p₁ ≠ p₂).symm⟩
      have hr := walk_map_reachable π₂ hπ₂ w
      rwa [hπ₂_emb₂, hπ₂_emb₂] at hr
    -- Split using path_in_glued_stays_one_side!
    rcases path_in_glued_stays_one_side huv hwz hnd₁ hnd₂ hnot₂ (hTr.connected (Sum.inl u₂) (Sum.inl v₂)) with h1 | h2
    · left
      have hconn₁ : (SimpleGraph.fromEdgeSet S₁).Connected := by
        have : Nonempty (Fin k₁) := ⟨u₂⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨w⟩ := hconn₁_ins a b
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy w' ih =>
          rw [SimpleGraph.fromEdgeSet_adj] at hxy
          have hstep : (SimpleGraph.fromEdgeSet S₁).Reachable x y := by
            rcases hxy.1 with heq | hmem
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h1
              · exact h1.symm
            · have hadj : (SimpleGraph.fromEdgeSet S₁).Adj x y := by
                rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩
              exact hadj.reachable
          exact hstep.trans ih
      have hTr₁ : (SimpleGraph.fromEdgeSet S₁).IsTree := ⟨hconn₁, hacyc₁⟩
      have hcard₁ := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
      rw [hS₁_edge, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₁
      refine ⟨hTr₁, ?_⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn₂_ins, ?_⟩
      rw [hS₂_ins_edge, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot₂ (Set.toFinite S₂),
        Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
    · right
      have hconn₂ : (SimpleGraph.fromEdgeSet S₂).Connected := by
        have : Nonempty (Fin k₂) := ⟨w₁⟩
        refine ⟨fun a b => ?_⟩
        obtain ⟨w⟩ := hconn₂_ins a b
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x y z hxy w' ih =>
          rw [SimpleGraph.fromEdgeSet_adj] at hxy
          have hstep : (SimpleGraph.fromEdgeSet S₂).Reachable x y := by
            rcases hxy.1 with heq | hmem
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h2
              · exact h2.symm
            · have hadj : (SimpleGraph.fromEdgeSet S₂).Adj x y := by
                rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hxy.2⟩
              exact hadj.reachable
          exact hstep.trans ih
      have hTr₂ : (SimpleGraph.fromEdgeSet S₂).IsTree := ⟨hconn₂, hacyc₂⟩
      have hcard₂ := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₂).2
      rw [hS₂_edge, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₂
      refine ⟨?_, hTr₂⟩
      rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨hconn₁_ins, ?_⟩
      rw [hS₁_ins_edge, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot₁ (Set.toFinite S₁),
        Nat.card_eq_fintype_card, Fintype.card_fin]
      omega
  · rintro (⟨hTr₁, hTr₂⟩ | ⟨hTr₁, hTr₂⟩)
    · rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · have : Nonempty (GlueV k₁ k₂ w₁ z₁) := ⟨Sum.inl u₂⟩
        have hinl : ∀ a b : Fin k₁, (SimpleGraph.fromEdgeSet S).Reachable (Sum.inl a) (Sum.inl b) := by
          intro a b
          obtain ⟨w⟩ := hTr₁.connected a b
          refine walk_map_reachable emb₁ (fun x y hxy => Or.inr ?_) w
          rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
          exact ⟨Or.inl ⟨s(x, y), hxy.1, rfl⟩, fun h => hxy.2 (emb₁_inj h)⟩
        have hemb₂ : ∀ a b : Fin k₂,
            (SimpleGraph.fromEdgeSet S).Reachable (emb₂ u₂ v₂ w₁ z₁ a) (emb₂ u₂ v₂ w₁ z₁ b) := by
          intro a b
          obtain ⟨w⟩ := hTr₂.connected a b
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy w' ih =>
            rw [SimpleGraph.fromEdgeSet_adj] at hxy
            have hstep : (SimpleGraph.fromEdgeSet S).Reachable
                (emb₂ u₂ v₂ w₁ z₁ x) (emb₂ u₂ v₂ w₁ z₁ y) := by
              rcases hxy.1 with heq | hmem
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rw [emb₂_w₁, emb₂_z₁ _ _ hwz]; exact hinl u₂ v₂
                · rw [emb₂_w₁, emb₂_z₁ _ _ hwz]; exact (hinl u₂ v₂).symm
              · have hadj : (SimpleGraph.fromEdgeSet S).Adj
                    (emb₂ u₂ v₂ w₁ z₁ x) (emb₂ u₂ v₂ w₁ z₁ y) := by
                  rw [SimpleGraph.fromEdgeSet_adj]
                  exact ⟨Or.inr ⟨s(x, y), hmem, rfl⟩, fun h => hxy.2 (emb₂_inj huv w₁ z₁ h)⟩
                exact hadj.reachable
            exact hstep.trans ih
        have hto_u : ∀ x : GlueV k₁ k₂ w₁ z₁,
            (SimpleGraph.fromEdgeSet S).Reachable (Sum.inl u₂) x := by
          intro x
          cases x with
          | inl a => exact hinl u₂ a
          | inr y =>
            have h := hemb₂ w₁ y.1
            rw [emb₂_w₁] at h
            have hy : emb₂ u₂ v₂ w₁ z₁ y.1 = Sum.inr y := by
              unfold emb₂; rw [dif_neg y.2.1, dif_neg y.2.2]
            rwa [hy] at h
        exact ⟨fun x y => (hto_u x).symm.trans (hto_u y)⟩
      · have hcard₁ := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
        have hcard₂ := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₂).2
        rw [hS₁_edge, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₁
        rw [hS₂_ins_edge, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot₂ (Set.toFinite S₂),
          Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₂
        rw [hS_edge, Nat.card_coe_set_eq, hS_ncard, Nat.card_eq_fintype_card]
        omega
    · rw [SimpleGraph.isTree_iff_connected_and_card]
      refine ⟨?_, ?_⟩
      · have : Nonempty (GlueV k₁ k₂ w₁ z₁) := ⟨Sum.inl u₂⟩
        have hemb₂ : ∀ a b : Fin k₂,
            (SimpleGraph.fromEdgeSet S).Reachable (emb₂ u₂ v₂ w₁ z₁ a) (emb₂ u₂ v₂ w₁ z₁ b) := by
          intro a b
          obtain ⟨w⟩ := hTr₂.connected a b
          refine walk_map_reachable (emb₂ u₂ v₂ w₁ z₁) (fun x y hxy => Or.inr ?_) w
          rw [SimpleGraph.fromEdgeSet_adj] at hxy ⊢
          exact ⟨Or.inr ⟨s(x, y), hxy.1, rfl⟩, fun h => hxy.2 (emb₂_inj huv w₁ z₁ h)⟩
        have huv_reach : (SimpleGraph.fromEdgeSet S).Reachable (Sum.inl u₂) (Sum.inl v₂) := by
          have h := hemb₂ w₁ z₁
          rwa [emb₂_w₁, emb₂_z₁ _ _ hwz] at h
        have hinl : ∀ a b : Fin k₁, (SimpleGraph.fromEdgeSet S).Reachable (Sum.inl a) (Sum.inl b) := by
          intro a b
          obtain ⟨w⟩ := hTr₁.connected a b
          induction w with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy w' ih =>
            rw [SimpleGraph.fromEdgeSet_adj] at hxy
            have hstep : (SimpleGraph.fromEdgeSet S).Reachable (Sum.inl x) (Sum.inl y) := by
              rcases hxy.1 with heq | hmem
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact huv_reach
                · exact huv_reach.symm
              · have hadj : (SimpleGraph.fromEdgeSet S).Adj (Sum.inl x) (Sum.inl y) := by
                  rw [SimpleGraph.fromEdgeSet_adj]
                  exact ⟨Or.inl ⟨s(x, y), hmem, rfl⟩, fun h => hxy.2 (emb₁_inj h)⟩
                exact hadj.reachable
            exact hstep.trans ih
        have hto_u : ∀ x : GlueV k₁ k₂ w₁ z₁,
            (SimpleGraph.fromEdgeSet S).Reachable (Sum.inl u₂) x := by
          intro x
          cases x with
          | inl a => exact hinl u₂ a
          | inr y =>
            have h := hemb₂ w₁ y.1
            rw [emb₂_w₁] at h
            have hy : emb₂ u₂ v₂ w₁ z₁ y.1 = Sum.inr y := by
              unfold emb₂; rw [dif_neg y.2.1, dif_neg y.2.2]
            rwa [hy] at h
        exact ⟨fun x y => (hto_u x).symm.trans (hto_u y)⟩
      · have hcard₁ := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
        have hcard₂ := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₂).2
        rw [hS₁_ins_edge, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hnot₁ (Set.toFinite S₁),
          Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₁
        rw [hS₂_edge, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard₂
        rw [hS_edge, Nat.card_coe_set_eq, hS_ncard, Nat.card_eq_fintype_card]
        omega

private lemma twoSum_count_formula {k₁ k₂ : ℕ}
    (G₁ : SimpleGraph (Fin k₁)) (G₂ : SimpleGraph (Fin k₂))
    {u₂ v₂ : Fin k₁} {w₁ z₁ : Fin k₂}
    (huv : u₂ ≠ v₂) (hwz : w₁ ≠ z₁)
    (hno₁ : ¬ G₁.Adj u₂ v₂) (hno₂ : ¬ G₂.Adj w₁ z₁)
    (E₁ : Set (Sym2 (Fin k₁))) (E₂ : Set (Sym2 (Fin k₂)))
    (hE₁_nd : ∀ e ∈ E₁, ¬ e.IsDiag) (hE₂_nd : ∀ e ∈ E₂, ¬ e.IsDiag)
    (hE₁_disj : Disjoint G₁.edgeSet E₁) (hE₂_disj : Disjoint G₂.edgeSet E₂)
    (hE₁_no : s(u₂, v₂) ∉ E₁) (hE₂_no : s(w₁, z₁) ∉ E₂) :
    let G₃ : SimpleGraph (GlueV k₁ k₂ w₁ z₁) :=
      SimpleGraph.fromEdgeSet ((Sym2.map emb₁ '' G₁.edgeSet) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' G₂.edgeSet))
    let E₃ : Set (Sym2 (GlueV k₁ k₂ w₁ z₁)) :=
      (Sym2.map emb₁ '' E₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' E₂)
    {F : Set (Sym2 (GlueV k₁ k₂ w₁ z₁)) | F ⊆ G₃.edgeSet ∧ Disjoint F E₃ ∧
      (SimpleGraph.fromEdgeSet (F ∪ E₃)).IsTree}.ncard =
    {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ E₁ ∧
      (SimpleGraph.fromEdgeSet (F₁ ∪ E₁)).IsTree}.ncard *
    {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ E₂ ∧
      (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (F₂ ∪ E₂))).IsTree}.ncard +
    {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ E₁ ∧
      (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) (F₁ ∪ E₁))).IsTree}.ncard *
    {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ E₂ ∧
      (SimpleGraph.fromEdgeSet (F₂ ∪ E₂)).IsTree}.ncard := by
  classical
  intro G₃ E₃
  have hG₃_edge : G₃.edgeSet =
      (Sym2.map emb₁ '' G₁.edgeSet) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' G₂.edgeSet) := by
    refine edgeSet_fromEdgeSet_of_not_isDiag fun e he => ?_
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · induction x using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun h => G₁.ne_of_adj hx (emb₁_inj h)
    · induction x using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun h => G₂.ne_of_adj hx (emb₂_inj huv w₁ z₁ h)
  have hdisj_G : Disjoint (Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' G₁.edgeSet)
      (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' G₂.edgeSet) := by
    rw [Set.disjoint_left]
    rintro x ⟨e₁, _, rfl⟩ ⟨e₂, he₂, heq⟩
    have hnd : ¬ e₂.IsDiag := by simpa using G₂.not_isDiag_of_mem_edgeSet he₂
    have hne : e₂ ≠ s(w₁, z₁) := fun h => by rw [h] at he₂; exact hno₂ he₂
    exact map_emb₁_ne_emb₂ hnd hne heq.symm
  have hdisj_GE : Disjoint G₃.edgeSet E₃ := by
    rw [hG₃_edge, Set.disjoint_left]
    rintro x (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩) (⟨e₁', he₁', heq⟩ | ⟨e₂', he₂', heq⟩)
    · exact Set.disjoint_left.mp hE₁_disj he₁ ((Sym2.map.injective emb₁_inj heq) ▸ he₁')
    · exact map_emb₁_ne_emb₂ (hE₂_nd e₂' he₂') (fun h => hE₂_no (h ▸ he₂')) heq.symm
    · have hnd : ¬ e₂.IsDiag := by simpa using G₂.not_isDiag_of_mem_edgeSet he₂
      exact map_emb₁_ne_emb₂ hnd (fun h => by rw [h] at he₂; exact hno₂ he₂) heq
    · exact Set.disjoint_left.mp hE₂_disj he₂ ((Sym2.map.injective (emb₂_inj huv w₁ z₁) heq) ▸ he₂')
  let LHS := {F : Set (Sym2 (GlueV k₁ k₂ w₁ z₁)) | F ⊆ G₃.edgeSet ∧ Disjoint F E₃ ∧
    (SimpleGraph.fromEdgeSet (F ∪ E₃)).IsTree}
  let A₁ := {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ E₁ ∧
    (SimpleGraph.fromEdgeSet (F₁ ∪ E₁)).IsTree}
  let B₂ := {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ E₂ ∧
    (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (F₂ ∪ E₂))).IsTree}
  let B₁ := {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ E₁ ∧
    (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) (F₁ ∪ E₁))).IsTree}
  let A₂ := {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ E₂ ∧
    (SimpleGraph.fromEdgeSet (F₂ ∪ E₂)).IsTree}
  have hL : LHS.ncard = Fintype.card LHS := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hA₁ : A₁.ncard = Fintype.card A₁ := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hB₂ : B₂.ncard = Fintype.card B₂ := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hB₁ : B₁.ncard = Fintype.card B₁ := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hA₂ : A₂.ncard = Fintype.card A₂ := by rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [hL, hA₁, hB₂, hB₁, hA₂]
  have hS_helper : ∀ (F₁ : Set (Sym2 (Fin k₁))) (F₂ : Set (Sym2 (Fin k₂))),
      F₁ ⊆ G₁.edgeSet → F₂ ⊆ G₂.edgeSet →
      (∀ e ∈ F₁ ∪ E₁, ¬ e.IsDiag) ∧ (∀ e ∈ F₂ ∪ E₂, ¬ e.IsDiag) ∧
      s(u₂, v₂) ∉ F₁ ∪ E₁ ∧ s(w₁, z₁) ∉ F₂ ∪ E₂ := by
    intro F₁ F₂ hF₁ hF₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro e (he | he)
      · simpa using G₁.not_isDiag_of_mem_edgeSet (hF₁ he)
      · exact hE₁_nd e he
    · rintro e (he | he)
      · simpa using G₂.not_isDiag_of_mem_edgeSet (hF₂ he)
      · exact hE₂_nd e he
    · rintro (he | he)
      · exact hno₁ (hF₁ he)
      · exact hE₁_no he
    · rintro (he | he)
      · exact hno₂ (hF₂ he)
      · exact hE₂_no he
  have hunion_eq : ∀ (F₁ : Set (Sym2 (Fin k₁))) (F₂ : Set (Sym2 (Fin k₂))),
      ((Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' F₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂)) ∪ E₃ =
      (Sym2.map emb₁ '' (F₁ ∪ E₁)) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' (F₂ ∪ E₂)) := by
    intro F₁ F₂
    simp only [E₃, Set.image_union]
    ext x; simp only [Set.mem_union]; tauto
  let toFun : (A₁ × B₂) ⊕ (B₁ × A₂) → LHS := fun s =>
    match s with
    | Sum.inl (⟨F₁, hF₁, _, hTr₁⟩, ⟨F₂, hF₂, _, hTr₂⟩) =>
      let F := (Sym2.map emb₁ '' F₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂)
      have hF_sub : F ⊆ G₃.edgeSet := by
        rw [hG₃_edge]
        exact Set.union_subset_union (Set.image_mono hF₁) (Set.image_mono hF₂)
      ⟨F, hF_sub, Set.disjoint_of_subset_left hF_sub hdisj_GE,
        by
          have hh := hS_helper F₁ F₂ hF₁ hF₂
          rw [hunion_eq]
          exact (twoSum_isTree_iff huv hwz hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).mpr (Or.inl ⟨hTr₁, hTr₂⟩)⟩
    | Sum.inr (⟨F₁, hF₁, _, hTr₁⟩, ⟨F₂, hF₂, _, hTr₂⟩) =>
      let F := (Sym2.map emb₁ '' F₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂)
      have hF_sub : F ⊆ G₃.edgeSet := by
        rw [hG₃_edge]
        exact Set.union_subset_union (Set.image_mono hF₁) (Set.image_mono hF₂)
      ⟨F, hF_sub, Set.disjoint_of_subset_left hF_sub hdisj_GE,
        by
          have hh := hS_helper F₁ F₂ hF₁ hF₂
          rw [hunion_eq]
          exact (twoSum_isTree_iff huv hwz hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).mpr (Or.inr ⟨hTr₁, hTr₂⟩)⟩
  have hproj : ∀ (F₁ F₁' : Set (Sym2 (Fin k₁))) (F₂ F₂' : Set (Sym2 (Fin k₂))),
      F₁ ⊆ G₁.edgeSet → F₁' ⊆ G₁.edgeSet → F₂ ⊆ G₂.edgeSet → F₂' ⊆ G₂.edgeSet →
      (Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' F₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂) =
      (Sym2.map emb₁ '' F₁') ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂') →
      F₁ = F₁' ∧ F₂ = F₂' := by
    intro F₁ F₁' F₂ F₂' h1 h1' h2 h2' heq
    constructor
    · ext e
      constructor
      · intro he
        have hm : Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) e ∈
            (Sym2.map emb₁ '' F₁') ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂') :=
          heq ▸ Or.inl (Set.mem_image_of_mem _ he)
        rcases hm with ⟨e', he', hmeq⟩ | ⟨e₂, he₂, hmeq⟩
        · exact (Sym2.map.injective emb₁_inj hmeq) ▸ he'
        · exact (Set.disjoint_left.mp hdisj_G (Set.mem_image_of_mem _ (h1 he))
            (hmeq ▸ Set.mem_image_of_mem _ (h2' he₂))).elim
      · intro he
        have hm : Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) e ∈
            (Sym2.map emb₁ '' F₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂) :=
          heq.symm ▸ Or.inl (Set.mem_image_of_mem _ he)
        rcases hm with ⟨e', he', hmeq⟩ | ⟨e₂, he₂, hmeq⟩
        · exact (Sym2.map.injective emb₁_inj hmeq) ▸ he'
        · exact (Set.disjoint_left.mp hdisj_G (Set.mem_image_of_mem _ (h1' he))
            (hmeq ▸ Set.mem_image_of_mem _ (h2 he₂))).elim
    · ext e
      constructor
      · intro he
        have hm : Sym2.map (emb₂ u₂ v₂ w₁ z₁) e ∈
            (Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' F₁') ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂') :=
          heq ▸ Or.inr (Set.mem_image_of_mem _ he)
        rcases hm with ⟨e₁, he₁, hmeq⟩ | ⟨e', he', hmeq⟩
        · exact (Set.disjoint_left.mp hdisj_G (hmeq ▸ Set.mem_image_of_mem _ (h1' he₁))
            (Set.mem_image_of_mem _ (h2 he))).elim
        · exact (Sym2.map.injective (emb₂_inj huv w₁ z₁) hmeq) ▸ he'
      · intro he
        have hm : Sym2.map (emb₂ u₂ v₂ w₁ z₁) e ∈
            (Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' F₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂) :=
          heq.symm ▸ Or.inr (Set.mem_image_of_mem _ he)
        rcases hm with ⟨e₁, he₁, hmeq⟩ | ⟨e', he', hmeq⟩
        · exact (Set.disjoint_left.mp hdisj_G (hmeq ▸ Set.mem_image_of_mem _ (h1 he₁))
            (Set.mem_image_of_mem _ (h2' he))).elim
        · exact (Sym2.map.injective (emb₂_inj huv w₁ z₁) hmeq) ▸ he'
  have hbij : Function.Bijective toFun := by
    constructor
    · intro s₁ s₂ h
      have hval := congrArg Subtype.val h
      cases s₁ with
      | inl p₁ =>
        rcases p₁ with ⟨⟨F₁, hF₁, _, hTr₁⟩, ⟨F₂, hF₂, _, _⟩⟩
        cases s₂ with
        | inl p₂ =>
          rcases p₂ with ⟨⟨F₁', hF₁', _, _⟩, ⟨F₂', hF₂', _, _⟩⟩
          obtain ⟨rfl, rfl⟩ := hproj F₁ F₁' F₂ F₂' hF₁ hF₁' hF₂ hF₂' hval
          rfl
        | inr p₂ =>
          rcases p₂ with ⟨⟨F₁', hF₁', _, hTr₁'⟩, ⟨F₂', hF₂', _, _⟩⟩
          obtain ⟨rfl, rfl⟩ := hproj F₁ F₁' F₂ F₂' hF₁ hF₁' hF₂ hF₂' hval
          have hh := hS_helper F₁ F₂ hF₁ hF₂
          have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
          have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁').2
          rw [edgeSet_fromEdgeSet_of_not_isDiag hh.1, Nat.card_coe_set_eq] at hc1
          have hins_nd : ∀ e ∈ insert s(u₂, v₂) (F₁ ∪ E₁), ¬ e.IsDiag := by
            rintro e (rfl | he)
            · simpa [Sym2.mk_isDiag_iff] using huv
            · exact hh.1 e he
          rw [edgeSet_fromEdgeSet_of_not_isDiag hins_nd, Nat.card_coe_set_eq,
            Set.ncard_insert_of_notMem hh.2.2.1 (Set.toFinite _)] at hc2
          omega
      | inr p₁ =>
        rcases p₁ with ⟨⟨F₁, hF₁, _, hTr₁⟩, ⟨F₂, hF₂, _, _⟩⟩
        cases s₂ with
        | inl p₂ =>
          rcases p₂ with ⟨⟨F₁', hF₁', _, hTr₁'⟩, ⟨F₂', hF₂', _, _⟩⟩
          obtain ⟨rfl, rfl⟩ := hproj F₁ F₁' F₂ F₂' hF₁ hF₁' hF₂ hF₂' hval
          have hh := hS_helper F₁ F₂ hF₁ hF₂
          have hc1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁').2
          have hc2 := (SimpleGraph.isTree_iff_connected_and_card.mp hTr₁).2
          rw [edgeSet_fromEdgeSet_of_not_isDiag hh.1, Nat.card_coe_set_eq] at hc1
          have hins_nd : ∀ e ∈ insert s(u₂, v₂) (F₁ ∪ E₁), ¬ e.IsDiag := by
            rintro e (rfl | he)
            · simpa [Sym2.mk_isDiag_iff] using huv
            · exact hh.1 e he
          rw [edgeSet_fromEdgeSet_of_not_isDiag hins_nd, Nat.card_coe_set_eq,
            Set.ncard_insert_of_notMem hh.2.2.1 (Set.toFinite _)] at hc2
          omega
        | inr p₂ =>
          rcases p₂ with ⟨⟨F₁', hF₁', _, _⟩, ⟨F₂', hF₂', _, _⟩⟩
          obtain ⟨rfl, rfl⟩ := hproj F₁ F₁' F₂ F₂' hF₁ hF₁' hF₂ hF₂' hval
          rfl
    · rintro ⟨F, hF, _, hTr⟩
      let F₁ : Set (Sym2 (Fin k₁)) := {e ∈ G₁.edgeSet | Sym2.map emb₁ e ∈ F}
      let F₂ : Set (Sym2 (Fin k₂)) := {e ∈ G₂.edgeSet | Sym2.map (emb₂ u₂ v₂ w₁ z₁) e ∈ F}
      have hF₁_sub : F₁ ⊆ G₁.edgeSet := fun _ h => h.1
      have hF₂_sub : F₂ ⊆ G₂.edgeSet := fun _ h => h.1
      have hFeq : F = (Sym2.map emb₁ '' F₁) ∪ (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' F₂) := by
        ext x
        simp only [Set.mem_union, Set.mem_image, F₁, F₂, Set.mem_setOf_eq]
        constructor
        · intro hx
          have hxm := hF hx
          rw [hG₃_edge] at hxm
          rcases hxm with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
          · exact Or.inl ⟨e, ⟨he, hx⟩, rfl⟩
          · exact Or.inr ⟨e, ⟨he, hx⟩, rfl⟩
        · rintro (⟨e, ⟨_, hx⟩, rfl⟩ | ⟨e, ⟨_, hx⟩, rfl⟩) <;> exact hx
      have hh := hS_helper F₁ F₂ hF₁_sub hF₂_sub
      have hTr' : (SimpleGraph.fromEdgeSet
          ((Sym2.map (emb₁ (w₁ := w₁) (z₁ := z₁)) '' (F₁ ∪ E₁)) ∪
           (Sym2.map (emb₂ u₂ v₂ w₁ z₁) '' (F₂ ∪ E₂)))).IsTree := by
        rw [← hunion_eq, ← hFeq]
        exact hTr
      have hD₁ : Disjoint F₁ E₁ := Set.disjoint_of_subset_left hF₁_sub hE₁_disj
      have hD₂ : Disjoint F₂ E₂ := Set.disjoint_of_subset_left hF₂_sub hE₂_disj
      rcases (twoSum_isTree_iff huv hwz hh.1 hh.2.1 hh.2.2.1 hh.2.2.2).mp hTr' with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨Sum.inl (⟨F₁, hF₁_sub, hD₁, h1⟩, ⟨F₂, hF₂_sub, hD₂, h2⟩), Subtype.ext hFeq.symm⟩
      · exact ⟨Sum.inr (⟨F₁, hF₁_sub, hD₁, h1⟩, ⟨F₂, hF₂_sub, hD₂, h2⟩), Subtype.ext hFeq.symm⟩
  have hcard := Fintype.card_of_bijective hbij
  simp only [Fintype.card_sum, Fintype.card_prod] at hcard
  exact hcard.symm

end TwoSum

end OMA.R4H1Proof

open OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees in
theorem OMA.solution :
    OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R4.H1 := by
  classical
  intro k₁ k₂ G₁ G₂ u₁ v₁ u₂ v₂ w₁ z₁ w₂ z₂ hv₁ hv₂
  rcases hv₁ with ⟨hu1v1, hu2v2, hu1u2, hu1v2, hv1u2, hv1v2, hno11, hno12⟩
  rcases hv₂ with ⟨hw1z1, hw2z2, hw1w2, hw1z2, hz1w2, hz1z2, hno21, hno22⟩
  let V := OMA.R4H1Proof.GlueV k₁ k₂ w₁ z₁
  let emb₁ := OMA.R4H1Proof.emb₁ (k₁ := k₁) (k₂ := k₂) (w₁ := w₁) (z₁ := z₁)
  let emb₂ := OMA.R4H1Proof.emb₂ u₂ v₂ w₁ z₁
  let G₃ : SimpleGraph V := SimpleGraph.fromEdgeSet
    ((Sym2.map emb₁ '' G₁.edgeSet) ∪ (Sym2.map emb₂ '' G₂.edgeSet))
  have hG₃_edge : G₃.edgeSet = (Sym2.map emb₁ '' G₁.edgeSet) ∪ (Sym2.map emb₂ '' G₂.edgeSet) := by
    refine OMA.R4H1Proof.edgeSet_fromEdgeSet_of_not_isDiag fun e he => ?_
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · induction x using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun h => G₁.ne_of_adj hx (OMA.R4H1Proof.emb₁_inj h)
    · induction x using Sym2.ind with
      | _ a b =>
        rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun h => G₂.ne_of_adj hx (OMA.R4H1Proof.emb₂_inj hu2v2 w₁ z₁ h)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Gf : SimpleGraph (Fin (Fintype.card V)) := G₃.comap e.symm
  let p₁ : V := emb₁ u₁
  let q₁ : V := emb₁ v₁
  let p₂ : V := emb₂ w₂
  let q₂ : V := emb₂ z₂
  have hp₂_inr : p₂ = Sum.inr ⟨w₂, hw1w2.symm, hz1w2.symm⟩ := by
    dsimp [p₂, emb₂, OMA.R4H1Proof.emb₂]
    rw [dif_neg hw1w2.symm, dif_neg hz1w2.symm]
  have hq₂_inr : q₂ = Sum.inr ⟨z₂, hw1z2.symm, hz1z2.symm⟩ := by
    dsimp [q₂, emb₂, OMA.R4H1Proof.emb₂]
    rw [dif_neg hw1z2.symm, dif_neg hz1z2.symm]
  have hp1q1 : p₁ ≠ q₁ := fun h => hu1v1 (OMA.R4H1Proof.emb₁_inj h)
  have hp2q2 : p₂ ≠ q₂ := fun h => hw2z2 (OMA.R4H1Proof.emb₂_inj hu2v2 w₁ z₁ h)
  have hp1p2 : p₁ ≠ p₂ := by rw [hp₂_inr]; exact Sum.inl_ne_inr
  have hp1q2 : p₁ ≠ q₂ := by rw [hq₂_inr]; exact Sum.inl_ne_inr
  have hq1p2 : q₁ ≠ p₂ := by rw [hp₂_inr]; exact Sum.inl_ne_inr
  have hq1q2 : q₁ ≠ q₂ := by rw [hq₂_inr]; exact Sum.inl_ne_inr
  have hno_p1q1 : ¬ G₃.Adj p₁ q₁ := by
    intro hadj
    have hmem : s(p₁, q₁) ∈ G₃.edgeSet := hadj
    rw [hG₃_edge] at hmem
    rcases hmem with ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩
    · have hx' : x = s(u₁, v₁) := Sym2.map.injective OMA.R4H1Proof.emb₁_inj (by simpa [p₁, q₁, Sym2.map_mk] using heq)
      rw [hx'] at hx
      exact hno11 hx
    · have hnd : ¬ x.IsDiag := by simpa using G₂.not_isDiag_of_mem_edgeSet hx
      have hne : x ≠ s(w₁, z₁) := fun h => by rw [h] at hx; exact hno21 hx
      have heq' : Sym2.map (OMA.R4H1Proof.emb₁ (w₁ := w₁) (z₁ := z₁)) s(u₁, v₁) =
          Sym2.map (OMA.R4H1Proof.emb₂ u₂ v₂ w₁ z₁) x := by
        simpa [p₁, q₁, emb₁, emb₂, Sym2.map_mk] using heq.symm
      exact OMA.R4H1Proof.map_emb₁_ne_emb₂ hnd hne heq'
  have hno_p2q2 : ¬ G₃.Adj p₂ q₂ := by
    intro hadj
    have hmem : s(p₂, q₂) ∈ G₃.edgeSet := hadj
    rw [hG₃_edge] at hmem
    rcases hmem with ⟨x, hx, heq⟩ | ⟨x, hx, heq⟩
    · have hnd : ¬ (s(w₂, z₂) : Sym2 (Fin k₂)).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hw2z2
      have hne : s(w₂, z₂) ≠ s(w₁, z₁) := by
        rw [ne_eq, Sym2.eq_iff]; rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hw1w2 h.symm
        · exact hz1w2 h.symm
      have heq' : Sym2.map (OMA.R4H1Proof.emb₁ (w₁ := w₁) (z₁ := z₁)) x =
          Sym2.map (OMA.R4H1Proof.emb₂ u₂ v₂ w₁ z₁) s(w₂, z₂) := by
        simpa [p₂, q₂, emb₁, emb₂, Sym2.map_mk] using heq
      exact OMA.R4H1Proof.map_emb₁_ne_emb₂ hnd hne heq'
    · have hx' : x = s(w₂, z₂) := Sym2.map.injective (OMA.R4H1Proof.emb₂_inj hu2v2 w₁ z₁)
        (by simpa [p₂, q₂, Sym2.map_mk] using heq)
      rw [hx'] at hx
      exact hno22 hx
  refine ⟨Fintype.card V, Gf, e p₁, e q₁, e p₂, e q₂, ?_, ?_, ?_⟩
  · have hcard : Fintype.card V + 2 = k₁ + k₂ := OMA.R4H1Proof.card_glueV (k₁ := k₁) hw1z1
    omega
  · refine ⟨fun h => hp1q1 (e.injective h), fun h => hp2q2 (e.injective h),
      fun h => hp1p2 (e.injective h), fun h => hp1q2 (e.injective h),
      fun h => hq1p2 (e.injective h), fun h => hq1q2 (e.injective h),
      ?_, ?_⟩
    · show ¬ G₃.Adj (e.symm (e p₁)) (e.symm (e q₁)); simpa using hno_p1q1
    · show ¬ G₃.Adj (e.symm (e p₂)) (e.symm (e q₂)); simpa using hno_p2q2
  · -- Prove the 2x2 matrix equality entry by entry using twoSum_count_formula!
    have h01 : numSpanningTrees Gf =
        {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₁, z₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) F)).IsTree}.ncard * numSpanningTrees G₁ +
        numSpanningTrees G₂ * {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₂, v₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}.ncard := by
      have ht := OMA.R4H1Proof.set_ncard_transport e G₃ ∅ (by simp) (by simp)
      have hc := OMA.R4H1Proof.twoSum_count_formula G₁ G₂ hu2v2 hw1z1 hno12 hno21
        ∅ ∅ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      simp only [Set.image_empty, Set.union_empty] at ht hc
      simp only [← Set.bot_eq_empty, disjoint_bot_right, true_and] at ht hc
      have h1 : numSpanningTrees Gf =
          {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsTree}.ncard := rfl
      have hg1 : numSpanningTrees G₁ =
          {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsTree}.ncard := rfl
      have hg2 : numSpanningTrees G₂ =
          {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ (SimpleGraph.fromEdgeSet F).IsTree}.ncard := rfl
      have hf1 : {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree} =
          {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₂, v₂) ∉ F ∧ (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree} := by
        ext F; simp only [Set.mem_setOf_eq]
        exact ⟨fun ⟨hF, hT⟩ => ⟨hF, fun hm => hno12 (hF hm), hT⟩, fun ⟨hF, _, hT⟩ => ⟨hF, hT⟩⟩
      have hf2 : {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) F)).IsTree} =
          {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₁, z₁) ∉ F ∧ (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) F)).IsTree} := by
        ext F; simp only [Set.mem_setOf_eq]
        exact ⟨fun ⟨hF, hT⟩ => ⟨hF, fun hm => hno21 (hF hm), hT⟩, fun ⟨hF, _, hT⟩ => ⟨hF, hT⟩⟩
      rw [h1, ht, hc, hf1, hf2, ← hg1, ← hg2]
      ring
    have h00 : {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ s(e p₁, e q₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(e p₁, e q₁) F)).IsTree}.ncard =
        {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₁, z₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) F)).IsTree}.ncard *
        {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}.ncard +
        numSpanningTrees G₂ *
        {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧ s(u₂, v₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) (insert s(u₂, v₂) F))).IsTree}.ncard := by
      have hdisj_s : Disjoint G₃.edgeSet {s(p₁, q₁)} := by
        simp [Set.disjoint_singleton_right]; exact hno_p1q1
      have hnd_s : ∀ x ∈ ({s(p₁, q₁)} : Set (Sym2 V)), ¬ x.IsDiag := by
        rintro x rfl; simpa [Sym2.mk_isDiag_iff] using hp1q1
      have ht := OMA.R4H1Proof.set_ncard_transport e G₃ {s(p₁, q₁)} hnd_s hdisj_s
      have hE1_nd : ∀ x ∈ ({s(u₁, v₁)} : Set (Sym2 (Fin k₁))), ¬ x.IsDiag := by
        rintro x rfl; simpa [Sym2.mk_isDiag_iff] using hu1v1
      have hE1_disj : Disjoint G₁.edgeSet {s(u₁, v₁)} := by
        simp [Set.disjoint_singleton_right]; exact hno11
      have hE1_no : s(u₂, v₂) ∉ ({s(u₁, v₁)} : Set (Sym2 (Fin k₁))) := by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hu1u2 h.symm
        · exact hv1u2 h.symm
      have hc := OMA.R4H1Proof.twoSum_count_formula G₁ G₂ hu2v2 hw1z1 hno12 hno21
        {s(u₁, v₁)} ∅ hE1_nd (by simp) hE1_disj (by simp) hE1_no (by simp)
      have hmap_s : Sym2.map e '' {s(p₁, q₁)} = {s(e p₁, e q₁)} := by simp [Sym2.map_mk]
      have hmap_e1 : (Sym2.map emb₁ '' {s(u₁, v₁)}) ∪ (Sym2.map emb₂ '' ∅) = {s(p₁, q₁)} := by
        simp [p₁, q₁, Sym2.map_mk]
      rw [hmap_s] at ht
      rw [hmap_e1] at hc
      have hrew_L : {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ s(e p₁, e q₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(e p₁, e q₁) F)).IsTree} =
          {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ Disjoint F {s(e p₁, e q₁)} ∧
          (SimpleGraph.fromEdgeSet (F ∪ {s(e p₁, e q₁)})).IsTree} := by
        ext F; simp [Set.disjoint_singleton_right, Set.union_singleton]
      rw [hrew_L, ht, hc]
      have ha1 : {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ {s(u₁, v₁)} ∧
          (SimpleGraph.fromEdgeSet (F₁ ∪ {s(u₁, v₁)})).IsTree} =
          {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree} := by
        ext F; simp [Set.disjoint_singleton_right, Set.union_singleton]
      have hb2 : {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ ∅ ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (F₂ ∪ ∅))).IsTree} =
          {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₁, z₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) F)).IsTree} := by
        ext F; simp only [Set.mem_setOf_eq, Set.union_empty]
        exact ⟨fun ⟨hF, _, hT⟩ => ⟨hF, fun hm => hno21 (hF hm), hT⟩, fun ⟨hF, _, hT⟩ => ⟨hF, by simp, hT⟩⟩
      have hb1 : {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ {s(u₁, v₁)} ∧
          (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) (F₁ ∪ {s(u₁, v₁)}))).IsTree} =
          {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧ s(u₂, v₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) (insert s(u₂, v₂) F))).IsTree} := by
        ext F
        simp only [Set.mem_setOf_eq, Set.disjoint_singleton_right, Set.union_singleton, Set.insert_comm]
        exact ⟨fun ⟨hF, hn1, hT⟩ => ⟨hF, hn1, fun hm => hno12 (hF hm), hT⟩,
          fun ⟨hF, hn1, _, hT⟩ => ⟨hF, hn1, hT⟩⟩
      have ha2 : {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ ∅ ∧
          (SimpleGraph.fromEdgeSet (F₂ ∪ ∅)).IsTree}.ncard = numSpanningTrees G₂ := by
        simp [numSpanningTrees]
      rw [ha1, hb2, hb1, ha2]
      ring
    have h11 : {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ s(e p₂, e q₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(e p₂, e q₂) F)).IsTree}.ncard =
        {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₁, z₁) ∉ F ∧ s(w₂, z₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (insert s(w₂, z₂) F))).IsTree}.ncard * numSpanningTrees G₁ +
        {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₂, z₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₂, z₂) F)).IsTree}.ncard *
        {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₂, v₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree}.ncard := by
      have hdisj_s : Disjoint G₃.edgeSet {s(p₂, q₂)} := by
        simp [Set.disjoint_singleton_right]; exact hno_p2q2
      have hnd_s : ∀ x ∈ ({s(p₂, q₂)} : Set (Sym2 V)), ¬ x.IsDiag := by
        rintro x rfl; simpa [Sym2.mk_isDiag_iff] using hp2q2
      have ht := OMA.R4H1Proof.set_ncard_transport e G₃ {s(p₂, q₂)} hnd_s hdisj_s
      have hE2_nd : ∀ x ∈ ({s(w₂, z₂)} : Set (Sym2 (Fin k₂))), ¬ x.IsDiag := by
        rintro x rfl; simpa [Sym2.mk_isDiag_iff] using hw2z2
      have hE2_disj : Disjoint G₂.edgeSet {s(w₂, z₂)} := by
        simp [Set.disjoint_singleton_right]; exact hno22
      have hE2_no : s(w₁, z₁) ∉ ({s(w₂, z₂)} : Set (Sym2 (Fin k₂))) := by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hw1w2 h
        · exact hw1z2 h
      have hc := OMA.R4H1Proof.twoSum_count_formula G₁ G₂ hu2v2 hw1z1 hno12 hno21
        ∅ {s(w₂, z₂)} (by simp) hE2_nd (by simp) hE2_disj (by simp) hE2_no
      have hmap_s : Sym2.map e '' {s(p₂, q₂)} = {s(e p₂, e q₂)} := by simp [Sym2.map_mk]
      have hmap_e2 : (Sym2.map emb₁ '' ∅) ∪ (Sym2.map emb₂ '' {s(w₂, z₂)}) = {s(p₂, q₂)} := by
        simp [p₂, q₂, Sym2.map_mk]
      rw [hmap_s] at ht
      rw [hmap_e2] at hc
      have hrew_L : {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ s(e p₂, e q₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(e p₂, e q₂) F)).IsTree} =
          {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ Disjoint F {s(e p₂, e q₂)} ∧
          (SimpleGraph.fromEdgeSet (F ∪ {s(e p₂, e q₂)})).IsTree} := by
        ext F; simp [Set.disjoint_singleton_right, Set.union_singleton]
      rw [hrew_L, ht, hc]
      have ha1 : {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ ∅ ∧
          (SimpleGraph.fromEdgeSet (F₁ ∪ ∅)).IsTree}.ncard = numSpanningTrees G₁ := by
        simp [numSpanningTrees]
      have hb2 : {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ {s(w₂, z₂)} ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (F₂ ∪ {s(w₂, z₂)}))).IsTree} =
          {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₁, z₁) ∉ F ∧ s(w₂, z₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (insert s(w₂, z₂) F))).IsTree} := by
        ext F; simp only [Set.mem_setOf_eq, Set.disjoint_singleton_right, Set.union_singleton]
        exact ⟨fun ⟨hF, hn2, hT⟩ => ⟨hF, fun hm => hno21 (hF hm), hn2, hT⟩,
          fun ⟨hF, _, hn2, hT⟩ => ⟨hF, hn2, hT⟩⟩
      have hb1 : {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ ∅ ∧
          (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) (F₁ ∪ ∅))).IsTree} =
          {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₂, v₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) F)).IsTree} := by
        ext F; simp only [Set.mem_setOf_eq, Set.union_empty]
        exact ⟨fun ⟨hF, _, hT⟩ => ⟨hF, fun hm => hno12 (hF hm), hT⟩, fun ⟨hF, _, hT⟩ => ⟨hF, by simp, hT⟩⟩
      have ha2 : {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ {s(w₂, z₂)} ∧
          (SimpleGraph.fromEdgeSet (F₂ ∪ {s(w₂, z₂)})).IsTree} =
          {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₂, z₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₂, z₂) F)).IsTree} := by
        ext F; simp [Set.disjoint_singleton_right, Set.union_singleton]
      rw [ha1, hb2, hb1, ha2]
      ring
    have h10 : {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ s(e p₁, e q₁) ∉ F ∧ s(e p₂, e q₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(e p₁, e q₁) (insert s(e p₂, e q₂) F))).IsTree}.ncard =
        {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₁, z₁) ∉ F ∧ s(w₂, z₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (insert s(w₂, z₂) F))).IsTree}.ncard *
        {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree}.ncard +
        {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₂, z₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₂, z₂) F)).IsTree}.ncard *
        {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧ s(u₂, v₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) (insert s(u₂, v₂) F))).IsTree}.ncard := by
      have hdisj_s : Disjoint G₃.edgeSet ({s(p₁, q₁), s(p₂, q₂)} : Set (Sym2 V)) := by
        rw [Set.disjoint_right]
        rintro x (rfl | rfl)
        · exact hno_p1q1
        · exact hno_p2q2
      have hnd_s : ∀ x ∈ ({s(p₁, q₁), s(p₂, q₂)} : Set (Sym2 V)), ¬ x.IsDiag := by
        rintro x (rfl | rfl)
        · simpa [Sym2.mk_isDiag_iff] using hp1q1
        · simpa [Sym2.mk_isDiag_iff] using hp2q2
      have ht := OMA.R4H1Proof.set_ncard_transport e G₃ {s(p₁, q₁), s(p₂, q₂)} hnd_s hdisj_s
      have hE1_nd : ∀ x ∈ ({s(u₁, v₁)} : Set (Sym2 (Fin k₁))), ¬ x.IsDiag := by
        rintro x rfl; simpa [Sym2.mk_isDiag_iff] using hu1v1
      have hE2_nd : ∀ x ∈ ({s(w₂, z₂)} : Set (Sym2 (Fin k₂))), ¬ x.IsDiag := by
        rintro x rfl; simpa [Sym2.mk_isDiag_iff] using hw2z2
      have hE1_disj : Disjoint G₁.edgeSet {s(u₁, v₁)} := by
        simp [Set.disjoint_singleton_right]; exact hno11
      have hE2_disj : Disjoint G₂.edgeSet {s(w₂, z₂)} := by
        simp [Set.disjoint_singleton_right]; exact hno22
      have hE1_no : s(u₂, v₂) ∉ ({s(u₁, v₁)} : Set (Sym2 (Fin k₁))) := by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hu1u2 h.symm
        · exact hv1u2 h.symm
      have hE2_no : s(w₁, z₁) ∉ ({s(w₂, z₂)} : Set (Sym2 (Fin k₂))) := by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact hw1w2 h
        · exact hw1z2 h
      have hc := OMA.R4H1Proof.twoSum_count_formula G₁ G₂ hu2v2 hw1z1 hno12 hno21
        {s(u₁, v₁)} {s(w₂, z₂)} hE1_nd hE2_nd hE1_disj hE2_disj hE1_no hE2_no
      have hmap_s : Sym2.map e '' ({s(p₁, q₁), s(p₂, q₂)} : Set (Sym2 V)) =
          {s(e p₁, e q₁), s(e p₂, e q₂)} := by
        simp [Set.image_insert_eq, Sym2.map_mk]
      have hmap_e12 : (Sym2.map emb₁ '' {s(u₁, v₁)}) ∪ (Sym2.map emb₂ '' {s(w₂, z₂)}) =
          {s(p₁, q₁), s(p₂, q₂)} := by
        ext x; simp [p₁, q₁, p₂, q₂, Sym2.map_mk]; tauto
      rw [hmap_s] at ht
      rw [hmap_e12] at hc
      have hrew_L : {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ s(e p₁, e q₁) ∉ F ∧ s(e p₂, e q₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(e p₁, e q₁) (insert s(e p₂, e q₂) F))).IsTree} =
          {F : Set (Sym2 (Fin (Fintype.card V))) | F ⊆ Gf.edgeSet ∧ Disjoint F {s(e p₁, e q₁), s(e p₂, e q₂)} ∧
          (SimpleGraph.fromEdgeSet (F ∪ {s(e p₁, e q₁), s(e p₂, e q₂)})).IsTree} := by
        ext F
        have hu : F ∪ ({s(e p₁, e q₁), s(e p₂, e q₂)} : Set (Sym2 (Fin (Fintype.card V)))) =
            insert s(e p₁, e q₁) (insert s(e p₂, e q₂) F) := by
          ext x; simp
        have hd : Disjoint F ({s(e p₁, e q₁), s(e p₂, e q₂)} : Set (Sym2 (Fin (Fintype.card V)))) ↔
            s(e p₁, e q₁) ∉ F ∧ s(e p₂, e q₂) ∉ F := by
          rw [Set.disjoint_right]
          constructor
          · intro h; exact ⟨h (Or.inl rfl), h (Or.inr rfl)⟩
          · rintro ⟨h1, h2⟩ x (rfl | rfl) <;> assumption
        simp only [Set.mem_setOf_eq, hu, hd]
        tauto
      rw [hrew_L, ht, hc]
      have ha1 : {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ {s(u₁, v₁)} ∧
          (SimpleGraph.fromEdgeSet (F₁ ∪ {s(u₁, v₁)})).IsTree} =
          {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) F)).IsTree} := by
        ext F; simp [Set.disjoint_singleton_right, Set.union_singleton]
      have hb2 : {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ {s(w₂, z₂)} ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (F₂ ∪ {s(w₂, z₂)}))).IsTree} =
          {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₁, z₁) ∉ F ∧ s(w₂, z₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₁, z₁) (insert s(w₂, z₂) F))).IsTree} := by
        ext F; simp only [Set.mem_setOf_eq, Set.disjoint_singleton_right, Set.union_singleton]
        exact ⟨fun ⟨hF, hn2, hT⟩ => ⟨hF, fun hm => hno21 (hF hm), hn2, hT⟩,
          fun ⟨hF, _, hn2, hT⟩ => ⟨hF, hn2, hT⟩⟩
      have hb1 : {F₁ : Set (Sym2 (Fin k₁)) | F₁ ⊆ G₁.edgeSet ∧ Disjoint F₁ {s(u₁, v₁)} ∧
          (SimpleGraph.fromEdgeSet (insert s(u₂, v₂) (F₁ ∪ {s(u₁, v₁)}))).IsTree} =
          {F : Set (Sym2 (Fin k₁)) | F ⊆ G₁.edgeSet ∧ s(u₁, v₁) ∉ F ∧ s(u₂, v₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(u₁, v₁) (insert s(u₂, v₂) F))).IsTree} := by
        ext F; simp only [Set.mem_setOf_eq, Set.disjoint_singleton_right, Set.union_singleton, Set.insert_comm]
        exact ⟨fun ⟨hF, hn1, hT⟩ => ⟨hF, hn1, fun hm => hno12 (hF hm), hT⟩,
          fun ⟨hF, hn1, _, hT⟩ => ⟨hF, hn1, hT⟩⟩
      have ha2 : {F₂ : Set (Sym2 (Fin k₂)) | F₂ ⊆ G₂.edgeSet ∧ Disjoint F₂ {s(w₂, z₂)} ∧
          (SimpleGraph.fromEdgeSet (F₂ ∪ {s(w₂, z₂)})).IsTree} =
          {F : Set (Sym2 (Fin k₂)) | F ⊆ G₂.edgeSet ∧ s(w₂, z₂) ∉ F ∧
          (SimpleGraph.fromEdgeSet (insert s(w₂, z₂) F)).IsTree} := by
        ext F; simp [Set.disjoint_singleton_right, Set.union_singleton]
      rw [ha1, hb2, hb1, ha2]
      ring
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact h00
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact h01
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact h10
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact h11
