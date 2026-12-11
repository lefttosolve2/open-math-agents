import OMAReductions.R_opg_kriesells_conjecture_R1

/-!
# Two edge-disjoint Steiner trees on at most three terminals

For three terminals, truncate two paths from the third terminal at their first
contact with the union of four disjoint paths joining the other two terminals.
If their contact paths differ, attach each prefix to its contact path. If
both contacts are on the same path, attach the prefixes to opposite ends
using disjoint subpaths, and use two spare paths to connect those ends.
Connected witnesses then give edge-disjoint spanning trees of their supports.
-/

namespace OMA.R_opg_kriesells_conjecture_R1_H1_R1

open SimpleGraph OMA.S_opg_kriesells_conjecture

private def Pack {V : Type} (G : SimpleGraph V) (T : Set V) : Prop :=
  ∃ H : Fin 2 → G.Subgraph, (∀ i, (H i).coe.IsTree ∧ T ⊆ (H i).verts) ∧
    ∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet

/-- The remaining spanning case, with at least four terminals. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), 4 ≤ Fintype.card V →
    (∀ u v, HasEdgeDisjointPaths G u v 4) → Pack G Set.univ

/-- The remaining proper-terminal-set case, with at least four terminals. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Set V), 4 ≤ T.ncard → T ≠ Set.univ →
    (∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v 4) → Pack G T

variable {V : Type} {G : SimpleGraph V}

private theorem spanning_tree (D : G.Subgraph) (hD : D.Connected) :
    ∃ K : G.Subgraph, K ≤ D ∧ K.verts = D.verts ∧ K.coe.IsTree := by
  obtain ⟨F, hFD, hF⟩ := hD.coe.exists_isTree_le
  let K : G.Subgraph :=
    { verts := D.verts
      Adj := fun u v => ∃ (hu : u ∈ D.verts) (hv : v ∈ D.verts), F.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := by
        rintro _ _ ⟨_, _, h⟩
        exact D.adj_sub (hFD h)
      edge_vert := by
        rintro _ _ ⟨hu, _, _⟩
        exact hu
      symm := ⟨by
        rintro _ _ ⟨hu, hv, h⟩
        exact ⟨hv, hu, h.symm⟩⟩ }
  have e : F ≃g K.coe :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro u v
        constructor
        · rintro ⟨_, _, h⟩
          exact h
        · intro h
          exact ⟨u.2, v.2, h⟩ }
  refine ⟨K, ⟨le_rfl, ?_⟩, rfl, (Iso.isTree_iff e).mp hF⟩
  rintro _ _ ⟨_, _, h⟩
  exact hFD h

private theorem pack_two {T : Set V} {D E : G.Subgraph} (hD : D.Connected) (hE : E.Connected)
    (hTD : T ⊆ D.verts) (hTE : T ⊆ E.verts) (hdisj : Disjoint D.edgeSet E.edgeSet) : Pack G T := by
  obtain ⟨K, hKD, hKv, hKt⟩ := spanning_tree D hD
  obtain ⟨L, hLE, hLv, hLt⟩ := spanning_tree E hE
  have hKL := hdisj.mono (Subgraph.edgeSet_mono hKD) (Subgraph.edgeSet_mono hLE)
  refine ⟨![K, L], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hKt, hKv ▸ hTD⟩
    · exact ⟨hLt, hLv ▸ hTE⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hKL
    · exact hKL.symm
    · exact (hij rfl).elim

private theorem pack_walks {a b c d : V} {T : Set V} (p : G.Walk a b) (q : G.Walk c d)
    (hp : ∀ z ∈ T, z ∈ p.support) (hq : ∀ z ∈ T, z ∈ q.support)
    (hdisj : List.Disjoint p.edges q.edges) : Pack G T := by
  refine pack_two p.toSubgraph_connected q.toSubgraph_connected
    (fun _ hz => p.mem_verts_toSubgraph.mpr (hp _ hz))
    (fun _ hz => q.mem_verts_toSubgraph.mpr (hq _ hz)) ?_
  rw [p.edgeSet_toSubgraph, q.edgeSet_toSubgraph, Set.disjoint_left]
  exact fun _ hp' hq' => hdisj hp' hq'

private theorem first_contact (S : Set V) {a b : V} (p : G.Walk a b) (hb : b ∈ S) :
    ∃ x ∈ S, ∃ q : G.Walk a x, q.edges ⊆ p.edges ∧ ∀ e ∈ q.edges, ∃ z ∈ e, z ∉ S := by
  induction p with
  | nil => exact ⟨_, hb, .nil, by simp, by simp⟩
  | @cons a b c hab p ih =>
    by_cases ha : a ∈ S
    · exact ⟨_, ha, .nil, by simp, by simp⟩
    · obtain ⟨x, hx, q, hsub, hout⟩ := ih hb
      refine ⟨x, hx, .cons hab q, ?_, ?_⟩
      · intro e he
        simp only [Walk.edges_cons, List.mem_cons] at he ⊢
        exact he.imp_right (fun h => hsub h)
      · intro e he
        simp only [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨a, Sym2.mem_iff.mpr (Or.inl rfl), ha⟩
        · exact hout _ he

private def EndSegments {a b : V} (p : G.Walk a b) (x y : V) : Prop :=
  ∃ (l : G.Walk a x) (r : G.Walk y b), l.edges ⊆ p.edges ∧ r.edges ⊆ p.edges ∧
    l.edges.Disjoint r.edges

private theorem split_contacts [DecidableEq V] {a b x y : V} (p : G.Walk a b) (hp : p.IsPath)
    (hx : x ∈ p.support) (hy : y ∈ p.support) : EndSegments p x y ∨ EndSegments p y x := by
  let l := p.takeUntil y hy
  let r := p.dropUntil y hy
  have hd : l.edges.Disjoint r.edges := hp.isTrail.disjoint_edges_takeUntil_dropUntil hy
  have hl : l.edges ⊆ p.edges := p.edges_takeUntil_subset_edges hy
  have hr : r.edges ⊆ p.edges := p.edges_dropUntil_subset_edges hy
  by_cases hxl : x ∈ l.support
  · have hm := l.edges_takeUntil_subset_edges hxl
    exact Or.inl ⟨l.takeUntil x hxl, r, fun _ h => hl (hm h), hr, fun _ h => hd (hm h)⟩
  · have hxr : x ∈ r.support := by
      have hx' : x ∈ (l.append r).support := by rwa [Walk.take_spec]
      exact ((l.mem_support_append_iff r).mp hx').resolve_left hxl
    have hm := r.edges_dropUntil_subset_edges hxr
    exact Or.inr ⟨l, r.dropUntil x hxr, hl, fun _ h => hr (hm h), fun _ h h' => hd h (hm h')⟩

private theorem attach {a b c x : V} (p : G.Walk a b) (q : G.Walk c x)
    (hx : x ∈ p.toSubgraph.verts) : (p.toSubgraph ⊔ q.toSubgraph).Connected :=
  Subgraph.connected_sup p.toSubgraph_connected.preconnected q.toSubgraph_connected.preconnected
    ⟨x, hx, q.end_mem_verts_toSubgraph⟩

private theorem triple_pack {a b c : V} (hab : HasEdgeDisjointPaths G a b 4)
    (hca : HasEdgeDisjointPaths G c a 4) : Pack G ({a, b, c} : Set V) := by
  classical
  obtain ⟨P, hP, hdP⟩ := hab
  obtain ⟨Q, _, hdQ⟩ := hca
  let S : Set V := {z | ∃ i, z ∈ (P i).support}
  have ha : a ∈ S := ⟨0, (P 0).start_mem_support⟩
  obtain ⟨x, ⟨i, hx⟩, A, hA, hAo⟩ := first_contact S (Q 0) ha
  obtain ⟨y, ⟨j, hy⟩, B, hB, hBo⟩ := first_contact S (Q 1) ha
  have hAB : A.edges.Disjoint B.edges := fun _ he hf => hdQ 0 1 (by decide) (hA he) (hB hf)
  have off {e : Sym2 V} (he : ∃ z ∈ e, z ∉ S) (k : Fin 4) : e ∉ (P k).edges := by
    obtain ⟨z, hz, ho⟩ := he
    exact fun h => ho ⟨k, Walk.mem_support_of_mem_edges h hz⟩
  have build {u v : V} {i j : Fin 4} (hij : i ≠ j) (R : G.Walk c u) (W : G.Walk c v)
      (hu : u ∈ (P i).support) (hv : v ∈ (P j).support)
      (hRW : R.edges.Disjoint W.edges)
      (hRi : ∀ e ∈ R.edges, e ∉ (P j).edges) (hWi : ∀ e ∈ W.edges, e ∉ (P i).edges) :
      Pack G ({a, b, c} : Set V) := by
    refine pack_two (attach (P i) R ((P i).mem_verts_toSubgraph.mpr hu))
      (attach (P j) W ((P j).mem_verts_toSubgraph.mpr hv)) ?_ ?_ ?_
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (P i).start_mem_verts_toSubgraph
      · exact Or.inl (P i).end_mem_verts_toSubgraph
      · exact Or.inr R.start_mem_verts_toSubgraph
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (P j).start_mem_verts_toSubgraph
      · exact Or.inl (P j).end_mem_verts_toSubgraph
      · exact Or.inr W.start_mem_verts_toSubgraph
    · rw [Subgraph.edgeSet_sup, Subgraph.edgeSet_sup, (P i).edgeSet_toSubgraph,
        (P j).edgeSet_toSubgraph, R.edgeSet_toSubgraph, W.edgeSet_toSubgraph, Set.disjoint_left]
      rintro e (he | he) (hf | hf)
      · exact hdP i j hij he hf
      · exact hWi _ hf he
      · exact hRi _ he hf
      · exact hRW he hf
  by_cases hij : i = j
  · subst j
    classical
    have hs : 1 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      decide
    obtain ⟨k, l, hk, hl, hkl⟩ := Finset.one_lt_card_iff.mp hs
    have hki := (Finset.mem_erase.mp hk).1
    have hli := (Finset.mem_erase.mp hl).1
    have finish {u v : V} (R : G.Walk c u) (W : G.Walk c v)
        (hrw : R.edges.Disjoint W.edges)
        (hRo : ∀ e ∈ R.edges, ∃ z ∈ e, z ∉ S) (hWo : ∀ e ∈ W.edges, ∃ z ∈ e, z ∉ S)
        (hseg : EndSegments (P i) u v) : Pack G ({a, b, c} : Set V) := by
      obtain ⟨L, M, hL, hM, hLM⟩ := hseg
      refine build hkl (R.append L.reverse) (W.append M) (P k).start_mem_support
        (P l).end_mem_support ?_ ?_ ?_
      · intro e he hf
        simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he hf
        rcases he with he | he <;> rcases hf with hf | hf
        · exact hrw he hf
        · exact off (hRo _ he) i (hM hf)
        · exact off (hWo _ hf) i (hL he)
        · exact hLM he hf
      · intro e he hf
        simp only [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
        exact he.elim (fun he => off (hRo _ he) l hf)
          (fun he => hdP i l hli.symm (hL he) hf)
      · intro e he hf
        simp only [Walk.edges_append, List.mem_append] at he
        exact he.elim (fun he => off (hWo _ he) k hf)
          (fun he => hdP i k hki.symm (hM he) hf)
    exact (split_contacts (P i) (hP i) hx hy).elim
      (finish A B hAB hAo hBo) (finish B A hAB.symm hBo hAo)
  · exact build hij A B hx hy hAB (fun e he => off (hAo e he) j)
      (fun e he => off (hBo e he) i)

private theorem small_pack [Fintype V] {T : Set V} (hT : T.Nonempty) (hsmall : T.ncard ≤ 3)
    (hpaths : ∀ u ∈ T, ∀ v ∈ T, HasEdgeDisjointPaths G u v 4) : Pack G T := by
  classical
  obtain ⟨a, ha⟩ := hT
  by_cases hb : ∃ b ∈ T, b ≠ a
  · obtain ⟨b, hb, hba⟩ := hb
    by_cases hc : ∃ c ∈ T, c ≠ a ∧ c ≠ b
    · obtain ⟨c, hc, hca, hcb⟩ := hc
      have hsub : ({a, b, c} : Set V) ⊆ T := by
        intro z hz
        simpa [Set.mem_insert_iff] using hz.elim (fun h => h ▸ ha)
          (fun h => h.elim (fun h => h ▸ hb) (fun h => h ▸ hc))
      have hcard : ({a, b, c} : Set V).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hba.symm, hca.symm]), Set.ncard_pair hcb.symm]
      have heq := Set.eq_of_subset_of_ncard_le hsub (hcard ▸ hsmall)
      rw [← heq]
      exact triple_pack (hpaths a ha b hb) (hpaths c hc a ha)
    · obtain ⟨P, _, hd⟩ := hpaths a ha b hb
      have hs (i : Fin 4) (z : V) (hz : z ∈ T) : z ∈ (P i).support := by
        by_cases hza : z = a
        · exact hza ▸ (P i).start_mem_support
        · by_cases hzb : z = b
          · exact hzb ▸ (P i).end_mem_support
          · exact (hc ⟨z, hz, hza, hzb⟩).elim
      exact pack_walks (P 0) (P 1) (hs 0) (hs 1) (hd _ _ (by decide))
  · have hs (z : V) (hz : z ∈ T) : z ∈ (Walk.nil : G.Walk a a).support := by
      have hza : z = a := not_not.mp (fun h => hb ⟨z, hz, h⟩)
      simp [hza]
    exact pack_walks Walk.nil Walk.nil hs hs (by simp)

theorem main : H1 → H2 → OMA.R_opg_kriesells_conjecture_R1.H1 := by
  intro h1 h2 V _ G T hT hpaths
  by_cases hsmall : T.ncard ≤ 3
  · exact small_pack hT hsmall hpaths
  · by_cases hspan : T = Set.univ
    · subst T
      have hcard : 4 ≤ Fintype.card V := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hsmall
        omega
      exact h1 V G hcard (fun u v => hpaths u (Set.mem_univ _) v (Set.mem_univ _))
    · exact h2 V G T (by omega) hspan hpaths

end OMA.R_opg_kriesells_conjecture_R1_H1_R1
