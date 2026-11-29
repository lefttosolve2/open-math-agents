import OMAReductions.R_opg_jones_conjecture_R1

-- Step opg-jones-conjecture.R1.H4: hypothesis H4 of reduction opg-jones-conjecture.R1
-- Credit: @xor2k

open scoped Classical

namespace OMA.Proof_opg_jones_conjecture_R1_H4

open SimpleGraph OMA.S_opg_jones_conjecture

private lemma feedback_set_nonempty {V : Type} [Fintype V] (G : SimpleGraph V) :
    {k | ∃ X : Finset V, X.card = k ∧ (G.induce ((X : Set V)ᶜ)).IsAcyclic}.Nonempty := by
  refine ⟨Finset.univ.card, Finset.univ, rfl, fun {v} _ _ => ?_⟩
  exact v.2 (Finset.mem_univ v.1)

private lemma cyclePacking_nonempty {V : Type} (G : SimpleGraph V) :
    {k | HasCyclePacking G k}.Nonempty :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private lemma cyclePacking_bddAbove {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove {k | HasCyclePacking G k} := by
  refine ⟨Fintype.card V, fun k hk => ?_⟩
  obtain ⟨c, _, hdisj⟩ := hk
  have hinj : Function.Injective (fun i : Fin k => (c i).1) := by
    intro i j hij
    by_contra hne
    have hmem : (c i).1 ∈ (c i).2.support := SimpleGraph.Walk.start_mem_support _
    have hmem' : (c i).1 ∈ (c j).2.support := by
      have h1 : (c i).1 = (c j).1 := hij
      rw [h1]
      exact SimpleGraph.Walk.start_mem_support _
    exact hdisj i j hne (c i).1 hmem hmem'
  simpa using Fintype.card_le_of_injective _ hinj

private lemma walk_stays_in_component {V : Type} (G : SimpleGraph V) (T : Set V)
    (hsep : ∀ u ∈ T, ∀ v ∈ Tᶜ, ¬ G.Adj u v)
    (X : Finset V) {u v : ((X : Set V)ᶜ : Set V)}
    (p : (G.induce ((X : Set V)ᶜ)).Walk u v) (hu : u.1 ∈ T) :
    ∀ w ∈ p.support, w.1 ∈ T := by
  induction p with
  | nil =>
    intro w hw
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ hu
  | @cons a b c hab p ih =>
    intro w hw
    have hb : b.1 ∈ T := by
      by_contra hbn
      exact hsep a.1 hu b.1 hbn hab
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hwp
    · exact hu
    · exact ih hb w hwp

private def liftWalk {V : Type} (G : SimpleGraph V) (T : Set V) (X : Finset V)
    (XT : Finset T)
    (hsub : ∀ (x : T), x ∈ XT → x.1 ∈ X) :
    ∀ {u v : ((X : Set V)ᶜ : Set V)}
      (p : (G.induce ((X : Set V)ᶜ)).Walk u v)
      (hmem : ∀ w ∈ p.support, w.1 ∈ T),
      ((G.induce T).induce ((XT : Set T)ᶜ)).Walk
        ⟨⟨u.1, hmem u (SimpleGraph.Walk.start_mem_support p)⟩, fun h => u.2 (hsub _ h)⟩
        ⟨⟨v.1, hmem v (SimpleGraph.Walk.end_mem_support p)⟩, fun h => v.2 (hsub _ h)⟩
  | _, _, .nil, _ => .nil
  | u, _, .cons (v := b) hab q, hmem =>
    let u' : ((XT : Set T)ᶜ : Set T) :=
      ⟨⟨u.1, hmem u (SimpleGraph.Walk.start_mem_support (.cons hab q))⟩, fun h => u.2 (hsub _ h)⟩
    let b' : ((XT : Set T)ᶜ : Set T) :=
      ⟨⟨b.1, hmem b (by simp)⟩, fun h => b.2 (hsub _ h)⟩
    .cons (show ((G.induce T).induce ((XT : Set T)ᶜ)).Adj u' b' from hab)
      (liftWalk G T X XT hsub q (fun w hw => hmem w (by simp [hw])))

private lemma liftWalk_map_eq {V : Type} (G : SimpleGraph V) (T : Set V) (X : Finset V)
    (XT : Finset T)
    (hsub : ∀ (x : T), x ∈ XT → x.1 ∈ X)
    (hX_sub : ∀ (x : T), x.1 ∈ X → x ∈ XT)
    {u v : ((X : Set V)ᶜ : Set V)}
    (p : (G.induce ((X : Set V)ᶜ)).Walk u v)
    (hmem : ∀ w ∈ p.support, w.1 ∈ T) :
    (liftWalk G T X XT hsub p hmem).map
      ({ toFun := fun x => ⟨x.1.1, fun hx => x.2 (hX_sub x.1 hx)⟩
         map_rel' := fun h => h } :
        ((G.induce T).induce ((XT : Set T)ᶜ)) →g (G.induce ((X : Set V)ᶜ))) = p := by
  induction p with
  | nil => rfl
  | @cons a b c hab q ih =>
    simp only [liftWalk, SimpleGraph.Walk.map_cons]
    congr 1
    exact ih (fun w hw => hmem w (by simp [hw]))

private lemma isCycle_of_map_inj {V W : Type} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (f : H₁ →g H₂) {u : V} {q : H₁.Walk u u}
    (hc : (q.map f).IsCycle) : q.IsCycle := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
  · have hnd : (q.map f).edges.Nodup := hc.edges_nodup
    rw [SimpleGraph.Walk.edges_map] at hnd
    exact List.Nodup.of_map _ hnd
  · intro hnil
    exact hc.ne_nil (by simp [hnil])
  · have hnd : (q.map f).support.tail.Nodup := hc.support_nodup
    rw [SimpleGraph.Walk.support_map, ← List.map_tail] at hnd
    exact List.Nodup.of_map _ hnd

private lemma feedback_union_le {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (hsep : ∀ u ∈ S, ∀ v ∈ Sᶜ, ¬ G.Adj u v) :
    feedbackVertexNumber G ≤
      feedbackVertexNumber (G.induce S) + feedbackVertexNumber (G.induce Sᶜ) := by
  obtain ⟨X₁, hX₁_card, hX₁_acyc⟩ := Nat.sInf_mem (feedback_set_nonempty (G.induce S))
  obtain ⟨X₂, hX₂_card, hX₂_acyc⟩ := Nat.sInf_mem (feedback_set_nonempty (G.induce Sᶜ))
  let emb₁ : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let emb₂ : (Sᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let X : Finset V := X₁.map emb₁ ∪ X₂.map emb₂
  have hX_card : X.card ≤ X₁.card + X₂.card := by
    calc X.card ≤ (X₁.map emb₁).card + (X₂.map emb₂).card := Finset.card_union_le _ _
      _ = X₁.card + X₂.card := by simp
  have hX_acyc : (G.induce ((X : Set V)ᶜ)).IsAcyclic := by
    intro v p hp
    by_cases hv : v.1 ∈ S
    · have hmem : ∀ w ∈ p.support, w.1 ∈ S := walk_stays_in_component G S hsep X p hv
      have hsub : ∀ x : S, x ∈ X₁ → x.1 ∈ X := fun x hx =>
        Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      have hX_sub : ∀ x : S, x.1 ∈ X → x ∈ X₁ := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h1
          exact Subtype.ext hyx ▸ hy
        · obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp h2
          have hyS : y.1 ∈ S := by
            change y.1 = x.1 at hyx
            rw [hyx]
            exact x.2
          exact (y.2 hyS).elim
      let incl : ((G.induce S).induce ((X₁ : Set S)ᶜ)) →g (G.induce ((X : Set V)ᶜ)) :=
        { toFun := fun x => ⟨x.1.1, fun hx => x.2 (hX_sub x.1 hx)⟩
          map_rel' := fun h => h }
      let q := liftWalk G S X X₁ hsub p hmem
      have hmap : q.map incl = p := liftWalk_map_eq G S X X₁ hsub hX_sub p hmem
      have hq : q.IsCycle := isCycle_of_map_inj incl (hmap.symm ▸ hp)
      exact hX₁_acyc q hq
    · have hsep' : ∀ u ∈ (Sᶜ : Set V), ∀ w ∈ ((Sᶜ : Set V)ᶜ : Set V), ¬ G.Adj u w := by
        intro u hu w hw huv
        rw [compl_compl] at hw
        exact hsep w hw u hu huv.symm
      have hmem : ∀ w ∈ p.support, w.1 ∈ (Sᶜ : Set V) := walk_stays_in_component G Sᶜ hsep' X p hv
      have hsub : ∀ x : (Sᶜ : Set V), x ∈ X₂ → x.1 ∈ X := fun x hx =>
        Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
      have hX_sub : ∀ x : (Sᶜ : Set V), x.1 ∈ X → x ∈ X₂ := by
        intro x hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp h1
          have hxS : x.1 ∈ S := by
            change y.1 = x.1 at hyx
            rw [← hyx]
            exact y.2
          exact (x.2 hxS).elim
        · obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp h2
          exact Subtype.ext hyx ▸ hy
      let incl : ((G.induce Sᶜ).induce ((X₂ : Set (Sᶜ : Set V))ᶜ)) →g (G.induce ((X : Set V)ᶜ)) :=
        { toFun := fun x => ⟨x.1.1, fun hx => x.2 (hX_sub x.1 hx)⟩
          map_rel' := fun h => h }
      let q := liftWalk G Sᶜ X X₂ hsub p hmem
      have hmap : q.map incl = p := liftWalk_map_eq G Sᶜ X X₂ hsub hX_sub p hmem
      have hq : q.IsCycle := isCycle_of_map_inj incl (hmap.symm ▸ hp)
      exact hX₂_acyc q hq
  have hle : feedbackVertexNumber G ≤ X.card :=
    Nat.sInf_le ⟨X, rfl, hX_acyc⟩
  calc feedbackVertexNumber G ≤ X.card := hle
    _ ≤ X₁.card + X₂.card := hX_card
    _ = feedbackVertexNumber (G.induce S) + feedbackVertexNumber (G.induce Sᶜ) := by
      rw [hX₁_card, hX₂_card]
      rfl

private lemma cyclePacking_union_ge {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    cyclePackingNumber (G.induce S) + cyclePackingNumber (G.induce Sᶜ) ≤
      cyclePackingNumber G := by
  set k₁ := cyclePackingNumber (G.induce S)
  set k₂ := cyclePackingNumber (G.induce Sᶜ)
  have hk₁ : HasCyclePacking (G.induce S) k₁ :=
    Nat.sSup_mem (cyclePacking_nonempty _) (cyclePacking_bddAbove _)
  have hk₂ : HasCyclePacking (G.induce Sᶜ) k₂ :=
    Nat.sSup_mem (cyclePacking_nonempty _) (cyclePacking_bddAbove _)
  obtain ⟨c₁, hc₁_cyc, hc₁_disj⟩ := hk₁
  obtain ⟨c₂, hc₂_cyc, hc₂_disj⟩ := hk₂
  let emb₁ : G.induce S ↪g G := SimpleGraph.Embedding.induce S
  let emb₂ : G.induce Sᶜ ↪g G := SimpleGraph.Embedding.induce Sᶜ
  let c : Fin (k₁ + k₂) → Σ v : V, G.Walk v v := fun idx =>
    if h : idx.1 < k₁ then
      ⟨(c₁ ⟨idx.1, h⟩).1.1, (c₁ ⟨idx.1, h⟩).2.map emb₁.toHom⟩
    else
      ⟨(c₂ ⟨idx.1 - k₁, by omega⟩).1.1, (c₂ ⟨idx.1 - k₁, by omega⟩).2.map emb₂.toHom⟩
  have hc_lt : ∀ (idx : Fin (k₁ + k₂)) (h : idx.1 < k₁),
      c idx = ⟨(c₁ ⟨idx.1, h⟩).1.1, (c₁ ⟨idx.1, h⟩).2.map emb₁.toHom⟩ := fun idx h => dif_pos h
  have hc_ge : ∀ (idx : Fin (k₁ + k₂)) (h : ¬ idx.1 < k₁),
      c idx = ⟨(c₂ ⟨idx.1 - k₁, by omega⟩).1.1, (c₂ ⟨idx.1 - k₁, by omega⟩).2.map emb₂.toHom⟩ :=
    fun idx h => dif_neg h
  have hsupp_lt : ∀ (idx : Fin (k₁ + k₂)) (h : idx.1 < k₁),
      (c idx).2.support = ((c₁ ⟨idx.1, h⟩).2.map emb₁.toHom).support := by
    intro idx h; rw [hc_lt idx h]
    rfl
  have hsupp_ge : ∀ (idx : Fin (k₁ + k₂)) (h : ¬ idx.1 < k₁),
      (c idx).2.support = ((c₂ ⟨idx.1 - k₁, by omega⟩).2.map emb₂.toHom).support := by
    intro idx h; rw [hc_ge idx h]
    rfl
  have hpack : HasCyclePacking G (k₁ + k₂) := by
    refine ⟨c, ?_, ?_⟩
    · intro idx
      by_cases h : idx.1 < k₁
      · rw [hc_lt idx h]
        exact (hc₁_cyc ⟨idx.1, h⟩).map (f := emb₁.toHom) emb₁.injective
      · rw [hc_ge idx h]
        exact (hc₂_cyc ⟨idx.1 - k₁, by omega⟩).map (f := emb₂.toHom) emb₂.injective
    · intro idx₁ idx₂ hne v hv₁ hv₂
      by_cases h₁ : idx₁.1 < k₁ <;> by_cases h₂ : idx₂.1 < k₁
      · rw [hsupp_lt idx₁ h₁, SimpleGraph.Walk.support_map, List.mem_map] at hv₁
        rw [hsupp_lt idx₂ h₂, SimpleGraph.Walk.support_map, List.mem_map] at hv₂
        obtain ⟨u₁, hu₁, rfl⟩ := hv₁
        obtain ⟨u₂, hu₂, heq⟩ := hv₂
        have hi : (⟨idx₁.1, h₁⟩ : Fin k₁) ≠ ⟨idx₂.1, h₂⟩ := by
          intro h
          apply hne
          apply Fin.ext
          exact congrArg (fun x : Fin k₁ => x.1) h
        exact hc₁_disj _ _ hi u₁ hu₁ (Subtype.ext heq.symm ▸ hu₂)
      · rw [hsupp_lt idx₁ h₁, SimpleGraph.Walk.support_map, List.mem_map] at hv₁
        rw [hsupp_ge idx₂ h₂, SimpleGraph.Walk.support_map, List.mem_map] at hv₂
        obtain ⟨u₁, _, rfl⟩ := hv₁
        obtain ⟨u₂, _, heq⟩ := hv₂
        exact u₂.2 (by change u₂.1 = u₁.1 at heq; rw [heq]; exact u₁.2)
      · rw [hsupp_ge idx₁ h₁, SimpleGraph.Walk.support_map, List.mem_map] at hv₁
        rw [hsupp_lt idx₂ h₂, SimpleGraph.Walk.support_map, List.mem_map] at hv₂
        obtain ⟨u₁, _, rfl⟩ := hv₁
        obtain ⟨u₂, _, heq⟩ := hv₂
        exact u₁.2 (by change u₂.1 = u₁.1 at heq; rw [← heq]; exact u₂.2)
      · rw [hsupp_ge idx₁ h₁, SimpleGraph.Walk.support_map, List.mem_map] at hv₁
        rw [hsupp_ge idx₂ h₂, SimpleGraph.Walk.support_map, List.mem_map] at hv₂
        obtain ⟨u₁, hu₁, rfl⟩ := hv₁
        obtain ⟨u₂, hu₂, heq⟩ := hv₂
        have hj : (⟨idx₁.1 - k₁, by omega⟩ : Fin k₂) ≠ ⟨idx₂.1 - k₁, by omega⟩ := by
          intro h
          apply hne
          apply Fin.ext
          have := congrArg Fin.val h
          dsimp at this
          omega
        exact hc₂_disj _ _ hj u₁ hu₁ (Subtype.ext heq.symm ▸ hu₂)
  exact le_csSup (cyclePacking_bddAbove G) hpack

end OMA.Proof_opg_jones_conjecture_R1_H4

theorem OMA.solution : OMA.R_opg_jones_conjecture_R1.H4 := by
  intro V _ G S hsep
  exact ⟨OMA.Proof_opg_jones_conjecture_R1_H4.feedback_union_le G S hsep,
    OMA.Proof_opg_jones_conjecture_R1_H4.cyclePacking_union_ge G S⟩
