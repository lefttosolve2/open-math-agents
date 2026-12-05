import OMAStatements.S_mo_27083

open SimpleGraph

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u v a b : V}
    (p : G.Walk u v) (hmem : s(a, b) ∈ p.edges) : a ∈ p.support := by
  induction p with
  | nil => simp at hmem
  | @cons x y z hadj q ih =>
    simp only [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Walk.start_mem_support _
      · exact Walk.support_subset_support_cons _ _ (Walk.start_mem_support _)
    · exact Walk.support_subset_support_cons _ _ (ih hmem)

private lemma reachable_from_x_or_y {V : Type*} {G : SimpleGraph V} {x y : V} :
    ∀ {u : V}, G.Walk u x →
      (G.deleteEdges {s(x, y)}).Reachable x u ∨ (G.deleteEdges {s(x, y)}).Reachable y u
  | _, Walk.nil => Or.inl (Reachable.refl _)
  | _, @Walk.cons _ _ a b _ hab q => by
    by_cases he : s(a, b) = s(x, y)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨hax, _⟩ | ⟨hay, _⟩
      · exact Or.inl (hax ▸ Reachable.refl _)
      · exact Or.inr (hay ▸ Reachable.refl _)
    · have hab' : (G.deleteEdges {s(x, y)}).Adj b a :=
        (deleteEdges_adj.mpr ⟨hab, by simp [he]⟩).symm
      rcases reachable_from_x_or_y q with h | h
      · exact Or.inl (h.trans hab'.reachable)
      · exact Or.inr (h.trans hab'.reachable)

private lemma induce_reachable_connected {V : Type*} {G : SimpleGraph V} (x : V) :
    (G.induce {u : V | G.Reachable x u}).Connected := by
  refine { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, nonempty := ⟨⟨x, Reachable.refl _⟩⟩ }
  have h1 : (G.induce {u : V | G.Reachable x u}).Reachable ⟨x, Reachable.refl _⟩ ⟨u, hu⟩ := by
    obtain ⟨p⟩ := hu
    have hw : ∀ z ∈ p.support, z ∈ {w : V | G.Reachable x w} := fun z hz => by
      obtain ⟨r, _, _⟩ := (Walk.nil_isSubwalk_iff_exists p).mp ((Walk.isSubwalk_nil_iff_mem_support p).mpr hz)
      exact ⟨r⟩
    exact ⟨(p.induce _ hw).copy rfl rfl⟩
  have h2 : (G.induce {u : V | G.Reachable x u}).Reachable ⟨x, Reachable.refl _⟩ ⟨v, hv⟩ := by
    obtain ⟨p⟩ := hv
    have hw : ∀ z ∈ p.support, z ∈ {w : V | G.Reachable x w} := fun z hz => by
      obtain ⟨r, _, _⟩ := (Walk.nil_isSubwalk_iff_exists p).mp ((Walk.isSubwalk_nil_iff_mem_support p).mpr hz)
      exact ⟨r⟩
    exact ⟨(p.induce _ hw).copy rfl rfl⟩
  exact h1.symm.trans h2

private lemma list_count_map_of_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).count (f a) = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    split_ifs with h1 h2 h2
    · exact congrArg (· + 1) ih
    · exact absurd (hf h1) h2
    · exact absurd (congrArg f h2) h1
    · exact ih

private lemma list_count_map_eq_zero_of_not_mem_range {α β : Type*} [DecidableEq β]
    (f : α → β) (l : List α) (b : β) (hb : ∀ a, f a ≠ b) :
    (l.map f).count b = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq, hb x, ↓reduceIte]
    exact ih

private lemma card_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [Fintype s] [DecidableEq s]
    [DecidableRel (G.induce s).Adj] :
    (G.induce s).edgeFinset.card ≤ G.edgeFinset.card := by
  have himg : (G.induce s).edgeFinset.image (Sym2.map Subtype.val) ⊆ G.edgeFinset := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨e', he', rfl⟩ := he
    rw [mem_edgeFinset] at he' ⊢
    induction e' using Sym2.ind with
    | _ a b => exact he'
  have hinj : Set.InjOn (Sym2.map (Subtype.val : s → V)) (G.induce s).edgeFinset := by
    intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.coe_injective h
  calc (G.induce s).edgeFinset.card
      = ((G.induce s).edgeFinset.image (Sym2.map Subtype.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card himg

private lemma double_walk_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : V), G.Connected → G.edgeFinset.card ≤ n →
        ∃ w : G.Walk v v, ∀ e : Sym2 V, e ∈ G.edgeSet → w.edges.count e = 2 := by
  classical
  intro n
  induction n with
  | zero =>
    intro V _ _ G _ v _ hcard
    have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨Walk.nil, fun e he => ?_⟩
    rw [← mem_edgeFinset, hempty] at he
    exact absurd he (Finset.notMem_empty e)
  | succ m ih =>
    intro V _ _ G _ v hconn hcard
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨Walk.nil, fun e he => ?_⟩
      rw [← mem_edgeFinset, hempty] at he
      exact absurd he (Finset.notMem_empty e)
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [mem_edgeFinset] at he₀
      obtain ⟨x, y, hxy, rfl⟩ : ∃ x y, G.Adj x y ∧ s(x, y) = e₀ := by
        induction e₀ using Sym2.ind with
        | _ a b => exact ⟨a, b, he₀, rfl⟩
      let G' := G.deleteEdges {s(x, y)}
      have hG'le : G' ≤ G := G.deleteEdges_le _
      have hcard' : G'.edgeFinset.card ≤ m := by
        have hmem : s(x, y) ∈ G.edgeFinset := mem_edgeFinset.mpr he₀
        have heq : G'.edgeFinset = G.edgeFinset.erase s(x, y) := by
          ext e
          simp [G', mem_edgeFinset, mem_edgeSet, edgeSet_deleteEdges]
          tauto
        rw [heq, Finset.card_erase_of_mem hmem]
        omega
      by_cases hconn' : G'.Connected
      · obtain ⟨w', hw'⟩ := ih G' v hconn' hcard'
        have hx_sup : x ∈ w'.support := by
          obtain ⟨p⟩ := hconn' x y
          cases p with
          | nil => exact absurd rfl hxy.ne
          | @cons _ z _ hxz _ =>
            have hcnt : w'.edges.count s(x, z) = 2 := hw' s(x, z) hxz
            have hmem : s(x, z) ∈ w'.edges := List.count_pos_iff.mp (by omega)
            exact mem_support_of_mem_edges w' hmem
        obtain ⟨p₁, p₂, hp⟩ := (Walk.nil_isSubwalk_iff_exists w').mp
          ((Walk.isSubwalk_nil_iff_mem_support w').mpr hx_sup)
        let q₁ := p₁.mapLe hG'le
        let q₂ := p₂.mapLe hG'le
        let loop : G.Walk x x := Walk.cons hxy (Walk.cons hxy.symm Walk.nil)
        refine ⟨(q₁.append loop).append q₂, fun e he => ?_⟩
        have hedges : ((q₁.append loop).append q₂).edges =
            p₁.edges ++ [s(x, y), s(y, x)] ++ p₂.edges := by
          simp [q₁, q₂, loop]
        have hw'edges : w'.edges = p₁.edges ++ p₂.edges := by rw [hp, Walk.edges_append]
        rw [hedges, List.count_append, List.count_append,
          List.count_cons, List.count_cons, List.count_nil]
        have hsyx : s(y, x) = s(x, y) := Sym2.eq_swap
        rw [hsyx]
        by_cases hes : e = s(x, y)
        · subst hes
          have hnot : s(x, y) ∉ w'.edges := by
            intro hm
            have hmemG' := w'.edges_subset_edgeSet hm
            simp [G', edgeSet_deleteEdges] at hmemG'
          have hc0 : w'.edges.count s(x, y) = 0 := List.count_eq_zero.mpr hnot
          rw [hw'edges, List.count_append] at hc0
          have h1e : (if (s(x, y) == s(x, y)) = true then 1 else 0) = 1 := by simp
          rw [h1e]
          omega
        · have he' : e ∈ G'.edgeSet := by
            simp [G', edgeSet_deleteEdges, he, hes]
          have hc2 := hw' e he'
          rw [hw'edges, List.count_append] at hc2
          have h0a : (if (s(x, y) == e) = true then 1 else 0) = 0 := by simp [Ne.symm hes]
          have h0b : (if (e == s(x, y)) = true then 1 else 0) = 0 := by simp [hes]
          simp only [h0a, h0b, zero_add, add_zero]
          omega
      · have hnot_reach : ¬ G'.Reachable x y := by
          intro hxy'
          apply hconn'
          refine { preconnected := fun a b => ?_, nonempty := ⟨v⟩ }
          have ha : G'.Reachable x a ∨ G'.Reachable y a := by
            obtain ⟨pa⟩ := hconn a x
            exact reachable_from_x_or_y pa
          have hb : G'.Reachable x b ∨ G'.Reachable y b := by
            obtain ⟨pb⟩ := hconn b x
            exact reachable_from_x_or_y pb
          have hxa : G'.Reachable x a := ha.elim id (hxy'.trans)
          have hxb : G'.Reachable x b := hb.elim id (hxy'.trans)
          exact hxa.symm.trans hxb
        let stitch : ∀ (a b : V), G.Adj a b → (G.deleteEdges {s(a, b)}).Reachable a v →
            ¬ (G.deleteEdges {s(a, b)}).Reachable a b →
            (G.deleteEdges {s(a, b)}).edgeFinset.card ≤ m →
            ∃ w : G.Walk v v, ∀ e ∈ G.edgeSet, w.edges.count e = 2 := by
          intro a b hab hav hnotab hcm
          let Ga := G.deleteEdges {s(a, b)}
          let V₁ : Set V := {u : V | Ga.Reachable a u}
          let V₂ : Set V := {u : V | Ga.Reachable b u}
          let G₁ := Ga.induce V₁
          let G₂ := Ga.induce V₂
          have hc1 : G₁.Connected := induce_reachable_connected a
          have hc2 : G₂.Connected := induce_reachable_connected b
          have hle1 : G₁.edgeFinset.card ≤ m := (card_induce_le Ga V₁).trans hcm
          have hle2 : G₂.edgeFinset.card ≤ m := (card_induce_le Ga V₂).trans hcm
          obtain ⟨w₁, hw₁⟩ := ih G₁ ⟨v, hav⟩ hc1 hle1
          obtain ⟨w₂, hw₂⟩ := ih G₂ ⟨b, Reachable.refl _⟩ hc2 hle2
          let h₁ : G₁ →g G := (Hom.ofLE (G.deleteEdges_le _)).comp (Embedding.induce V₁).toHom
          let h₂ : G₂ →g G := (Hom.ofLE (G.deleteEdges_le _)).comp (Embedding.induce V₂).toHom
          let u₁ : G.Walk v v := w₁.map h₁
          let u₂ : G.Walk b b := w₂.map h₂
          have ha_sup : a ∈ u₁.support := by
            by_cases hsing : ∃ z ∈ V₁, z ≠ a
            · obtain ⟨z, hz, hne⟩ := hsing
              obtain ⟨pz⟩ := hc1 ⟨a, Reachable.refl _⟩ ⟨z, hz⟩
              cases pz with
              | nil => exact absurd rfl hne.symm
              | @cons _ w' _ haw' _ =>
                have hcnt : w₁.edges.count s(⟨a, Reachable.refl _⟩, w') = 2 :=
                  hw₁ s(⟨a, Reachable.refl _⟩, w') haw'
                have hmem : s(⟨a, Reachable.refl _⟩, w') ∈ w₁.edges :=
                  List.count_pos_iff.mp (by omega)
                have hmem' : s(a, w'.1) ∈ u₁.edges := by
                  change s(a, w'.1) ∈ (w₁.map h₁).edges
                  rw [Walk.edges_map, List.mem_map]
                  exact ⟨s(⟨a, Reachable.refl _⟩, w'), hmem, rfl⟩
                exact mem_support_of_mem_edges u₁ hmem'
            · push Not at hsing
              have hva : v = a := hsing v hav
              subst hva
              exact Walk.start_mem_support u₁
          obtain ⟨p₁, p₂, hp⟩ := (Walk.nil_isSubwalk_iff_exists u₁).mp
            ((Walk.isSubwalk_nil_iff_mem_support u₁).mpr ha_sup)
          let mid : G.Walk a a := Walk.cons hab (u₂.append (Walk.cons hab.symm Walk.nil))
          refine ⟨(p₁.append mid).append p₂, fun e he => ?_⟩
          have hedges : ((p₁.append mid).append p₂).edges =
              p₁.edges ++ [s(a, b)] ++ u₂.edges ++ [s(b, a)] ++ p₂.edges := by
            simp [mid, List.append_assoc]
          have hu1edges : u₁.edges = p₁.edges ++ p₂.edges := by rw [hp, Walk.edges_append]
          have h1inj : Function.Injective (Sym2.map h₁) :=
            Sym2.map.injective Subtype.coe_injective
          have h2inj : Function.Injective (Sym2.map h₂) :=
            Sym2.map.injective Subtype.coe_injective
          rw [hedges, List.count_append, List.count_append, List.count_append, List.count_append]
          have hu1c : u₁.edges.count e = p₁.edges.count e + p₂.edges.count e := by
            rw [hu1edges, List.count_append]
          by_cases hes : e = s(a, b)
          · subst hes
            have hz1 : u₁.edges.count s(a, b) = 0 := by
              rw [List.count_eq_zero]
              intro hm
              change s(a, b) ∈ (w₁.map h₁).edges at hm
              rw [Walk.edges_map, List.mem_map] at hm
              obtain ⟨e', he', heq⟩ := hm
              have hg := w₁.edges_subset_edgeSet he'
              induction e' using Sym2.ind with
              | _ r t =>
                have hr : s(r.1, t.1) ∈ Ga.edgeSet := hg
                have hrr : s(r.1, t.1) = s(a, b) := heq
                rw [hrr] at hr
                simp [Ga, edgeSet_deleteEdges] at hr
            have hz2 : u₂.edges.count s(a, b) = 0 := by
              rw [List.count_eq_zero]
              intro hm
              change s(a, b) ∈ (w₂.map h₂).edges at hm
              rw [Walk.edges_map, List.mem_map] at hm
              obtain ⟨e', he', heq⟩ := hm
              have hg := w₂.edges_subset_edgeSet he'
              induction e' using Sym2.ind with
              | _ r t =>
                have hr : s(r.1, t.1) ∈ Ga.edgeSet := hg
                have hrr : s(r.1, t.1) = s(a, b) := heq
                rw [hrr] at hr
                simp [Ga, edgeSet_deleteEdges] at hr
            have hc_sa : ([s(a, b)] : List (Sym2 V)).count s(a, b) = 1 := by simp
            have hc_sb : ([s(b, a)] : List (Sym2 V)).count s(a, b) = 1 := by simp [Sym2.eq_swap]
            rw [hc_sa, hc_sb]
            omega
          · have heGa : e ∈ Ga.edgeSet := by
              rw [edgeSet_deleteEdges]
              exact ⟨he, by simp [hes]⟩
            obtain ⟨r, t, hrt, rfl⟩ : ∃ r t, Ga.Adj r t ∧ s(r, t) = e := by
              induction e using Sym2.ind with
              | _ r t => exact ⟨r, t, heGa, rfl⟩
            have hrt_or : r ∈ V₁ ∨ r ∈ V₂ := by
              obtain ⟨pr⟩ := hconn r a
              exact reachable_from_x_or_y pr
            have hc_sa : ([s(a, b)] : List (Sym2 V)).count s(r, t) = 0 := by
              simp [List.count_cons, Ne.symm hes]
            have hc_sb : ([s(b, a)] : List (Sym2 V)).count s(r, t) = 0 := by
              simp [List.count_cons, Sym2.eq_swap, Ne.symm hes]
            rw [hc_sa, hc_sb]
            rcases hrt_or with hr1 | hr2
            · have ht1 : t ∈ V₁ := hr1.trans hrt.reachable
              have he1 : s(⟨r, hr1⟩, ⟨t, ht1⟩) ∈ G₁.edgeSet := hrt
              have hc1_2 : u₁.edges.count (Sym2.map h₁ s(⟨r, hr1⟩, ⟨t, ht1⟩)) = 2 := by
                change (w₁.map h₁).edges.count _ = 2
                rw [Walk.edges_map, list_count_map_of_inj _ h1inj, hw₁ _ he1]
              have heq1 : Sym2.map h₁ s(⟨r, hr1⟩, ⟨t, ht1⟩) = s(r, t) := rfl
              rw [heq1] at hc1_2
              have hc2_0 : u₂.edges.count s(r, t) = 0 := by
                change (w₂.map h₂).edges.count s(r, t) = 0
                rw [Walk.edges_map]
                apply list_count_map_eq_zero_of_not_mem_range
                intro e' heq'
                induction e' using Sym2.ind with
                | _ c d =>
                  have heqc : (c.1 = r ∧ d.1 = t) ∨ (c.1 = t ∧ d.1 = r) := by
                    simpa [Sym2.eq_iff, h₂] using heq'
                  rcases heqc with ⟨hcr, _⟩ | ⟨_, hdr⟩
                  · exact hnotab (hr1.trans (hcr ▸ c.2).symm)
                  · exact hnotab (hr1.trans (hdr ▸ d.2).symm)
              omega
            · have ht2 : t ∈ V₂ := hr2.trans hrt.reachable
              have he2 : s(⟨r, hr2⟩, ⟨t, ht2⟩) ∈ G₂.edgeSet := hrt
              have hc2_2 : u₂.edges.count (Sym2.map h₂ s(⟨r, hr2⟩, ⟨t, ht2⟩)) = 2 := by
                change (w₂.map h₂).edges.count _ = 2
                rw [Walk.edges_map, list_count_map_of_inj _ h2inj, hw₂ _ he2]
              have heq2 : Sym2.map h₂ s(⟨r, hr2⟩, ⟨t, ht2⟩) = s(r, t) := rfl
              rw [heq2] at hc2_2
              have hc1_0 : u₁.edges.count s(r, t) = 0 := by
                change (w₁.map h₁).edges.count s(r, t) = 0
                rw [Walk.edges_map]
                apply list_count_map_eq_zero_of_not_mem_range
                intro e' heq'
                induction e' using Sym2.ind with
                | _ c d =>
                  have heqc : (c.1 = r ∧ d.1 = t) ∨ (c.1 = t ∧ d.1 = r) := by
                    simpa [Sym2.eq_iff, h₁] using heq'
                  rcases heqc with ⟨hcr, _⟩ | ⟨_, hdr⟩
                  · exact hnotab (c.2.trans (hcr.symm ▸ hr2).symm)
                  · exact hnotab (d.2.trans (hdr.symm ▸ hr2).symm)
              omega
        have hv_or : G'.Reachable x v ∨ G'.Reachable y v := by
          obtain ⟨pv⟩ := hconn v x
          exact reachable_from_x_or_y pv
        rcases hv_or with hxv | hyv
        · exact stitch x y hxy hxv hnot_reach hcard'
        · have hsw : G.deleteEdges {s(y, x)} = G' := by simp [G', Sym2.eq_swap]
          have hceq : (G.deleteEdges {s(y, x)}).edgeFinset = G'.edgeFinset := by
            ext e
            simp [G', mem_edgeFinset, edgeSet_deleteEdges, Sym2.eq_swap]
          exact stitch y x hxy.symm (by rwa [hsw]) (fun h => hnot_reach (by rw [← hsw]; exact h.symm)) (by rw [hceq]; exact hcard')

theorem OMA.solution : type_of% @OMA.S_mo_27083.main := by
  classical
  intro V _ _ G v hconn
  exact double_walk_aux G.edgeFinset.card G v hconn le_rfl
