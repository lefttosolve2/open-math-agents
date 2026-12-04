import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1

/-!
Proof of `OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1.H1`:
reduces the Berge-Fulkerson conjecture for finite bridgeless cubic non-3-edge-colourable graphs
to connected bridgeless cubic non-3-edge-colourable graphs on `Fin (2 * m)` with `3 ≤ m`.
-/

section

open SimpleGraph BergeFulkersonConjecture Finset

private lemma card_mod_three_eq (c0 : Fin 3) :
    (Finset.univ.filter fun i : Fin 6 =>
      (⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = c0).card = 2 := by
  fin_cases c0 <;> decide

open Classical in
private lemma cover_of_colorable
    {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hcub : IsCubic G) (hcol : G.lineGraph.Colorable 3) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  obtain ⟨col⟩ := hcol
  let N : Fin 3 → G.Subgraph := fun c =>
    { verts := Set.univ
      Adj := fun u v => ∃ h : G.Adj u v, col ⟨s(u, v), h⟩ = c
      adj_sub := fun ⟨h, _⟩ => h
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ ⟨h, hc⟩ =>
        ⟨h.symm, by
          have hs : (⟨s(_, _), h.symm⟩ : G.edgeSet) = ⟨s(_, _), h⟩ := Subtype.ext Sym2.eq_swap
          rw [hs, hc]⟩⟩ }
  have hN : ∀ c, (N c).IsPerfectMatching := by
    intro c
    refine ⟨?_, fun _ => Set.mem_univ _⟩
    intro v _
    let f : G.neighborFinset v → Fin 3 :=
      fun w => col ⟨s(v, w.1), (G.mem_neighborFinset v w.1).mp w.2⟩
    have hf_inj : Function.Injective f := by
      intro w1 w2 hfeq
      by_contra hne
      have hwne : w1.1 ≠ w2.1 := fun h => hne (Subtype.ext h)
      have h1 : G.Adj v w1.1 := (G.mem_neighborFinset v w1.1).mp w1.2
      have h2 : G.Adj v w2.1 := (G.mem_neighborFinset v w2.1).mp w2.2
      let e1 : G.edgeSet := ⟨s(v, w1.1), h1⟩
      let e2 : G.edgeSet := ⟨s(v, w2.1), h2⟩
      have hene : e1 ≠ e2 := by
        intro heq
        have hs : s(v, w1.1) = s(v, w2.1) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
        · exact hwne h
        · exact G.ne_of_adj h2 h
      have hadj : G.lineGraph.Adj e1 e2 := by
        refine ⟨hene, ⟨v, ?_, ?_⟩⟩
        · exact Sym2.mem_mk_left v w1.1
        · exact Sym2.mem_mk_left v w2.1
      exact col.valid hadj hfeq
    have hcard : Fintype.card (G.neighborFinset v) = Fintype.card (Fin 3) := by
      rw [Fintype.card_coe, G.card_neighborFinset_eq_degree, hcub v, Fintype.card_fin]
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
    obtain ⟨w, hw⟩ := hf_bij.2 c
    refine ⟨w.1, ⟨(G.mem_neighborFinset v w.1).mp w.2, hw⟩, ?_⟩
    intro w' ⟨h', hw'⟩
    have hw'_mem : w' ∈ G.neighborFinset v := (G.mem_neighborFinset v w').mpr h'
    have hsub : (⟨w', hw'_mem⟩ : G.neighborFinset v) = w := hf_inj (hw'.trans hw.symm)
    exact congrArg Subtype.val hsub
  let M : Fin 6 → G.Subgraph := fun i => N ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  refine ⟨M, fun i => hN _, ?_⟩
  intro e he
  revert he
  refine Sym2.ind ?_ e
  intro u v huv
  let c0 : Fin 3 := col ⟨s(u, v), huv⟩
  rw [← card_mod_three_eq c0]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
  constructor
  · rintro ⟨_, hc⟩
    exact hc.symm
  · intro hc
    exact ⟨huv, hc.symm⟩

private def colorFin4Aux (a b : Fin 4) : Fin 3 :=
  match a.val, b.val with
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 1
  | _, _ => 2

private lemma colorFin4Aux_symm (a b : Fin 4) : colorFin4Aux a b = colorFin4Aux b a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma colorFin4Aux_ne (v w1 w2 : Fin 4)
    (h1 : v ≠ w1) (h2 : v ≠ w2) (h12 : w1 ≠ w2) :
    colorFin4Aux v w1 ≠ colorFin4Aux v w2 := by
  revert h1 h2 h12
  fin_cases v <;> fin_cases w1 <;> fin_cases w2 <;> decide

private lemma colorable_three_of_card_four
    {W : Type*} [Fintype W] (G : SimpleGraph W) (hcard : Fintype.card W = 4) :
    G.lineGraph.Colorable 3 := by
  let e : W ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let colorEdge : Sym2 W → Fin 3 :=
    Sym2.lift ⟨fun a b => colorFin4Aux (e a) (e b), fun a b => colorFin4Aux_symm (e a) (e b)⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x : G.edgeSet => colorEdge x.1) ?_⟩
  intro x y hadj
  rcases hadj with ⟨hne, ⟨v, hvx, hvy⟩⟩
  obtain ⟨w1, hx⟩ := Sym2.mem_iff_exists.mp hvx
  obtain ⟨w2, hy⟩ := Sym2.mem_iff_exists.mp hvy
  have hadj1 : G.Adj v w1 := by
    have h := x.2
    rw [hx] at h
    exact h
  have hadj2 : G.Adj v w2 := by
    have h := y.2
    rw [hy] at h
    exact h
  have hv1 : v ≠ w1 := G.ne_of_adj hadj1
  have hv2 : v ≠ w2 := G.ne_of_adj hadj2
  have hw12 : w1 ≠ w2 := by
    intro h
    apply hne
    apply Subtype.ext
    rw [hx, hy, h]
  have hcolor : colorEdge x.1 ≠ colorEdge y.1 := by
    rw [hx, hy]
    change colorFin4Aux (e v) (e w1) ≠ colorFin4Aux (e v) (e w2)
    exact colorFin4Aux_ne (e v) (e w1) (e w2)
      (fun h => hv1 (e.injective h))
      (fun h => hv2 (e.injective h))
      (fun h => hw12 (e.injective h))
  exact hcolor

private lemma mem_supp_of_adj {V : Type*} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {v w : V} (hv : v ∈ c.supp) (hadj : G.Adj v w) : w ∈ c.supp := by
  rw [ConnectedComponent.mem_supp_iff] at hv ⊢
  rw [← hv]
  exact (ConnectedComponent.eq.mpr hadj.reachable).symm

private lemma walk_mem_supp {V : Type*} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {a b : V} (p : G.Walk a b) (ha : a ∈ c.supp) : ∀ x ∈ p.support, x ∈ c.supp := by
  induction p with
  | nil =>
    intro x hx
    simp only [Walk.support_nil, List.mem_singleton] at hx
    rwa [hx]
  | @cons u v w hadj q ih =>
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih (mem_supp_of_adj ha hadj) x hx

private lemma connected_induce_supp {V : Type*} {G : SimpleGraph V} (c : G.ConnectedComponent) :
    (G.induce c.supp).Connected := by
  have : Nonempty c.supp := by
    obtain ⟨v, hv⟩ := c.nonempty_supp
    exact ⟨⟨v, hv⟩⟩
  refine ⟨?_⟩
  intro u v
  have hreach : G.Reachable u.1 v.1 := by
    rw [← ConnectedComponent.eq]
    rw [(ConnectedComponent.mem_supp_iff c u.1).mp u.2,
      (ConnectedComponent.mem_supp_iff c v.1).mp v.2]
  obtain ⟨p⟩ := hreach
  exact ⟨p.induce c.supp (walk_mem_supp p u.2)⟩

private lemma isCubic_induce_supp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj]
    (hcub : IsCubic G) : IsCubic (G.induce c.supp) := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : ((G.induce c.supp).neighborFinset v).card = (G.neighborFinset v.1).card := by
    refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro w1 _ w2 _ h
      exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine ⟨⟨w, mem_supp_of_adj v.2 hw⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hw
  rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hcub v.1]

private lemma reachable_deleteEdges_induce {V : Type*} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {u v : c.supp} {a b : V} (p : (G.deleteEdges {s(u.1, v.1)}).Walk a b) (ha : a ∈ c.supp) :
    ∃ hb : b ∈ c.supp, ((G.induce c.supp).deleteEdges {s(u, v)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil =>
    exact ⟨ha, Reachable.refl _⟩
  | @cons x y z hadj q ih =>
    rw [SimpleGraph.deleteEdges_adj] at hadj
    have hxy : G.Adj x y := hadj.1
    have hy : y ∈ c.supp := mem_supp_of_adj ha hxy
    have hadj' : ((G.induce c.supp).deleteEdges {s(u, v)}).Adj ⟨x, ha⟩ ⟨y, hy⟩ := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hxy, ?_⟩
      intro hmem
      apply hadj.2
      rw [Set.mem_singleton_iff] at hmem ⊢
      have hmap := congrArg (Sym2.map Subtype.val) hmem
      simpa using hmap
    obtain ⟨hz, hreach⟩ := ih hy
    exact ⟨hz, hadj'.reachable.trans hreach⟩

private lemma isBridgeless_induce_supp {V : Type*} {G : SimpleGraph V} (c : G.ConnectedComponent)
    (hbr : G.IsBridgeless) : (G.induce c.supp).IsBridgeless := by
  intro e he
  revert he
  refine Sym2.ind ?_ e
  intro u v huv
  rw [SimpleGraph.isBridge_iff, not_not]
  have hnb : ¬ G.IsBridge s(u.1, v.1) := hbr s(u.1, v.1) huv
  rw [SimpleGraph.isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  obtain ⟨_, hreach⟩ := reachable_deleteEdges_induce p u.2
  exact hreach

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') (hconn : G.Connected) : G'.Connected := by
  have : Nonempty W := by
    obtain ⟨v⟩ := hconn.nonempty
    exact ⟨iso v⟩
  refine ⟨?_⟩
  intro a b
  obtain ⟨p⟩ := hconn.preconnected (iso.symm a) (iso.symm b)
  have hq : G'.Walk (iso (iso.symm a)) (iso (iso.symm b)) := p.map iso.toHom
  rw [iso.apply_symm_apply, iso.apply_symm_apply] at hq
  exact ⟨hq⟩

private lemma isCubic_of_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (iso : G ≃g G') (hcub : IsCubic G) : IsCubic G' := by
  intro w
  have h := iso.degree_eq (iso.symm w)
  rw [iso.apply_symm_apply] at h
  rw [h, hcub]

private lemma reachable_deleteEdges_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') {u v a b : V} (p : (G.deleteEdges {s(u, v)}).Walk a b) :
    (G'.deleteEdges {s(iso u, iso v)}).Reachable (iso a) (iso b) := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hadj q ih =>
    rw [SimpleGraph.deleteEdges_adj] at hadj
    have hadj' : (G'.deleteEdges {s(iso u, iso v)}).Adj (iso x) (iso y) := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨iso.map_rel_iff.mpr hadj.1, ?_⟩
      intro hmem
      apply hadj.2
      rw [Set.mem_singleton_iff] at hmem ⊢
      have hmap := congrArg (Sym2.map iso.symm) hmem
      simpa using hmap
    exact hadj'.reachable.trans ih

private lemma isBridgeless_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') (hbr : G.IsBridgeless) : G'.IsBridgeless := by
  intro e he
  revert he
  refine Sym2.ind ?_ e
  intro a b hab
  rw [SimpleGraph.isBridge_iff, not_not]
  have hab' : G.Adj (iso.symm a) (iso.symm b) := iso.symm.map_rel_iff.mpr hab
  have hnb : ¬ G.IsBridge s(iso.symm a, iso.symm b) := hbr _ hab'
  rw [SimpleGraph.isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  have hr := reachable_deleteEdges_map iso p
  rw [iso.apply_symm_apply, iso.apply_symm_apply] at hr
  exact hr

private lemma colorable_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') {k : ℕ} (hcol : G'.lineGraph.Colorable k) : G.lineGraph.Colorable k := by
  obtain ⟨col'⟩ := hcol
  have hmem : ∀ x : G.edgeSet, Sym2.map iso x.1 ∈ G'.edgeSet := by
    intro x
    rcases x with ⟨e, he⟩
    revert he
    refine Sym2.ind ?_ e
    intro u v huv
    exact iso.map_rel_iff.mpr huv
  refine ⟨SimpleGraph.Coloring.mk (fun x : G.edgeSet => col' ⟨Sym2.map iso x.1, hmem x⟩) ?_⟩
  intro x y hadj
  rcases hadj with ⟨hne, ⟨v, hvx, hvy⟩⟩
  apply col'.valid
  refine ⟨?_, ⟨iso v, ?_, ?_⟩⟩
  · intro heq
    apply hne
    apply Subtype.ext
    have h1 : Sym2.map iso x.1 = Sym2.map iso y.1 := congrArg Subtype.val heq
    have h2 := congrArg (Sym2.map iso.symm) h1
    simpa [Sym2.map_map] using h2
  · exact Sym2.mem_map.mpr ⟨v, hvx, rfl⟩
  · exact Sym2.mem_map.mpr ⟨v, hvy, rfl⟩

open Classical in
private lemma cover_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (iso : G ≃g G') {k m : ℕ} {M' : Fin k → G'.Subgraph}
    (hM' : IsPerfectMatchingCover G' k m M') :
    ∃ M : Fin k → G.Subgraph, IsPerfectMatchingCover G k m M := by
  let M : Fin k → G.Subgraph := fun i =>
    { verts := iso ⁻¹' (M' i).verts
      Adj := fun u v => (M' i).Adj (iso u) (iso v)
      adj_sub := fun h => iso.map_rel_iff.mp ((M' i).adj_sub h)
      edge_vert := fun h => (M' i).edge_vert h
      symm := ⟨fun _ _ h => (M' i).adj_symm h⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun u => (hM'.1 i).2 (iso u)⟩
    intro u hu
    obtain ⟨w', hw', huniq⟩ := (hM'.1 i).1 hu
    refine ⟨iso.symm w', ?_, ?_⟩
    · change (M' i).Adj (iso u) (iso (iso.symm w'))
      rwa [iso.apply_symm_apply]
    · intro w hw
      have h1 : iso w = w' := huniq (iso w) hw
      have h2 := congrArg iso.symm h1
      simpa using h2
  · intro e he
    revert he
    refine Sym2.ind ?_ e
    intro u v huv
    have huv' : s(iso u, iso v) ∈ G'.edgeSet := iso.map_rel_iff.mpr huv
    have hfilt :
        (Finset.univ.filter fun i : Fin k => s(u, v) ∈ (M i).edgeSet) =
        (Finset.univ.filter fun i : Fin k => s(iso u, iso v) ∈ (M' i).edgeSet) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
      rfl
    rw [hfilt]
    exact hM'.2 s(iso u, iso v) huv'

private lemma connected_cubic_cover
    (hcore : ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
        ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M)
    {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcub : IsCubic G) (hbr : G.IsBridgeless) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  by_cases hcol : G.lineGraph.Colorable 3
  · exact cover_of_colorable G hcub hcol
  · have hhand : 3 * Fintype.card W = 2 * G.edgeFinset.card := by
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
      have hlhs : ∑ v : W, G.degree v = 3 * Fintype.card W := by
        calc ∑ v : W, G.degree v
            = ∑ _v : W, 3 := Finset.sum_congr rfl (fun v _ => hcub v)
          _ = 3 * Fintype.card W := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      omega
    have heven : ∃ m : ℕ, Fintype.card W = 2 * m := ⟨Fintype.card W / 2, by omega⟩
    obtain ⟨m, hm⟩ := heven
    have hm3 : 3 ≤ m := by
      rcases m with _ | _ | _ | m
      · obtain ⟨v⟩ := hconn.nonempty
        have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      · obtain ⟨v⟩ := hconn.nonempty
        have hdeg : G.degree v < Fintype.card W := SimpleGraph.degree_lt_card_verts v
        have h3 : G.degree v = 3 := hcub v
        omega
      · exact False.elim (hcol (colorable_three_of_card_four G (by omega)))
      · omega
    let e : W ≃ Fin (2 * m) := Fintype.equivFinOfCardEq hm
    let G' : SimpleGraph (Fin (2 * m)) := G.comap e.symm
    have : DecidableRel G'.Adj := Classical.decRel _
    let iso : G ≃g G' :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          simp [G'] }
    have hconn' : G'.Connected := connected_of_iso iso hconn
    have hcub' : IsCubic G' := isCubic_of_iso iso hcub
    have hbr' : G'.IsBridgeless := isBridgeless_of_iso iso hbr
    have hcol' : ¬ G'.lineGraph.Colorable 3 := fun h => hcol (colorable_of_iso iso h)
    obtain ⟨M', hM'⟩ := hcore m G' hm3 hconn' hcub' hbr' hcol'
    exact cover_of_iso iso hM'

end

theorem OMA.solution : OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1.H1 := by
  open SimpleGraph BergeFulkersonConjecture in
  intro hcore V _ _ G _ hcub hbr _
  have hcomp : ∀ c : G.ConnectedComponent,
      ∃ Mc : Fin 6 → (G.induce c.supp).Subgraph,
        IsPerfectMatchingCover (G.induce c.supp) 6 2 Mc := by
    intro c
    classical
    exact connected_cubic_cover hcore (G.induce c.supp)
      (connected_induce_supp c) (isCubic_induce_supp G c hcub) (isBridgeless_induce_supp c hbr)
  choose Mc hMc using hcomp
  let M : Fin 6 → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj := fun u v =>
        ∃ (c : G.ConnectedComponent) (hu : u ∈ c.supp) (hv : v ∈ c.supp),
          (Mc c i).Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := fun ⟨c, hu, hv, hadj⟩ => (Mc c i).adj_sub hadj
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ ⟨c, hu, hv, hadj⟩ => ⟨c, hv, hu, (Mc c i).adj_symm hadj⟩⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro i
    refine ⟨?_, fun _ => Set.mem_univ _⟩
    intro u _
    let c := G.connectedComponentMk u
    have hu : u ∈ c.supp := (ConnectedComponent.mem_supp_iff c u).mpr rfl
    obtain ⟨w, hw, huniq⟩ := (hMc c).1 i |>.1 ((hMc c).1 i |>.2 ⟨u, hu⟩)
    refine ⟨w.1, ⟨c, hu, w.2, hw⟩, ?_⟩
    intro w' ⟨c', hu', hw', hadj'⟩
    have hc : c' = c := by
      rw [ConnectedComponent.mem_supp_iff] at hu'
      exact hu'.symm
    subst hc
    have hw_eq : (⟨w', hw'⟩ : c.supp) = w := huniq ⟨w', hw'⟩ hadj'
    exact congrArg Subtype.val hw_eq
  · intro e he
    revert he
    refine Sym2.ind ?_ e
    intro u v huv
    let c := G.connectedComponentMk u
    have hu : u ∈ c.supp := (ConnectedComponent.mem_supp_iff c u).mpr rfl
    have hv : v ∈ c.supp := mem_supp_of_adj hu huv
    have hec : s((⟨u, hu⟩ : c.supp), (⟨v, hv⟩ : c.supp)) ∈ (G.induce c.supp).edgeSet := huv
    rw [← (hMc c).2 _ hec]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨c', hu', hv', hadj'⟩
      have hc : c' = c := by
        rw [ConnectedComponent.mem_supp_iff] at hu'
        exact hu'.symm
      subst hc
      exact hadj'
    · intro hadj
      exact ⟨c, hu, hv, hadj⟩
