import OMAReductions.R_opg_acyclic_edge_coloring_R1

-- Reduction opg-acyclic-edge-coloring.R1.H2.R2 of step opg-acyclic-edge-coloring.R1.H2.

namespace OMA.R_opg_acyclic_edge_coloring_R1_H2_R2

open SimpleGraph

/- The private coloring and single-edge extension lemmas through card_sdiff_univ_fin are from
https://github.com/lefttosolve2/open-math-agents/blob/9ad03f900f93d53d9749405729f462892a265495/reductions/opg-acyclic-edge-coloring.R1.lean
with the unused recoloring and subcubic cases omitted. -/
private def IsProper {V : Type} {K : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin K) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

private def IsAcyclic {V : Type} {K : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin K) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

private def IsAcyclicColoring {V : Type} {K : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin K) : Prop :=
  IsProper G c ∧ IsAcyclic G c

private lemma mem_edges_cons_fst_of_nodup {V : Type} {G : SimpleGraph V} {u w v x : V}
    (huw : G.Adj u w) (q' : G.Walk w v)
    (hnodup : (Walk.cons huw q').support.Nodup) (hmem : s(u, x) ∈ (Walk.cons huw q').edges) :
    w = x := by
  simp only [Walk.support_cons, List.nodup_cons] at hnodup
  simp only [Walk.edges_cons, List.mem_cons] at hmem
  rcases hmem with h1 | h2
  · rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd rfl huw.ne
  · exact absurd (Walk.fst_mem_support_of_mem_edges q' h2) hnodup.1

private lemma cycle_start_with_edge {V : Type} [DecidableEq V] {G : SimpleGraph V} {z a b : V}
    (p : G.Walk z z) (hp : p.IsCycle) (hab : s(a, b) ∈ p.edges) :
    ∃ (h : G.Adj a b) (q : G.Walk b a),
      (Walk.cons h q).IsCycle ∧
      (∀ e, e ∈ (Walk.cons h q).edges ↔ e ∈ p.edges) := by
  have ha : a ∈ p.support := Walk.fst_mem_support_of_mem_edges p hab
  let r : G.Walk a a := p.rotate a ha
  have hr_cyc : r.IsCycle := hp.rotate ha
  have hr_edges : ∀ e, e ∈ r.edges ↔ e ∈ p.edges := fun e => (Walk.rotate_edges p a ha).mem_iff
  have hab_r : s(a, b) ∈ r.edges := (hr_edges _).mpr hab
  cases hr : r with
  | nil => exact absurd hr hr_cyc.ne_nil
  | @cons _ w _ haw r' =>
    by_cases hwb : w = b
    · subst hwb
      refine ⟨haw, r', hr ▸ hr_cyc, ?_⟩
      intro e; rw [← hr]; exact hr_edges e
    · have hab_r' : s(a, b) ∈ r'.edges := by
        rw [hr, Walk.edges_cons, List.mem_cons] at hab_r
        rcases hab_r with h1 | h2
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact absurd rfl hwb
          · exact absurd rfl haw.ne
        · exact h2
      have hr'_nodup : r'.support.Nodup := by
        have hsn := hr_cyc.support_nodup
        rw [hr, Walk.support_cons, List.tail_cons] at hsn
        exact hsn
      have hrev_nodup : r'.reverse.support.Nodup := by
        rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hr'_nodup
      have hab_rev : s(a, b) ∈ r'.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse]; exact hab_r'
      cases hrr' : r'.reverse with
      | nil =>
        rw [hrr'] at hab_rev
        simp at hab_rev
      | @cons _ w' _ haw' r'' =>
        rw [hrr'] at hrev_nodup hab_rev
        have hfst : w' = b := mem_edges_cons_fst_of_nodup haw' r'' hrev_nodup hab_rev
        subst hfst
        have hr_rev : r.reverse = Walk.cons haw' (r''.append (Walk.cons haw.symm Walk.nil)) := by
          rw [hr, Walk.reverse_cons, hrr', Walk.cons_append]
        have hr_rev_cyc : r.reverse.IsCycle := hr_cyc.reverse
        refine ⟨haw', r''.append (Walk.cons haw.symm Walk.nil), hr_rev ▸ hr_rev_cyc, ?_⟩
        intro e
        rw [← hr_rev, Walk.edges_reverse, List.mem_reverse]
        exact hr_edges e

private lemma bichromatic_cycle_one_side {V : Type} {K : ℕ} {G : SimpleGraph V}
    {c : Sym2 V → Fin K} (hc : IsProper G c) {a b : V} (hab : G.Adj a b) (q : G.Walk b a)
    (hcyc : (Walk.cons hab q).IsCycle)
    (hcard : ((Walk.cons hab q).edges.map c).toFinset.card < 3) :
    ∃ β : Fin K, β ≠ c s(a, b) ∧
      (∀ e ∈ (Walk.cons hab q).edges, c e = c s(a, b) ∨ c e = β) ∧
      (∃ y : V, G.Adj b y ∧ s(b, y) ∈ (Walk.cons hab q).edges ∧ s(b, y) ≠ s(a, b) ∧ c s(b, y) = β ∧
        ∃ y' : V, G.Adj y y' ∧ s(y, y') ≠ s(a, b) ∧ c s(y, y') = c s(a, b)) := by
  set α := c s(a, b)
  cases q with
  | nil => exact absurd rfl hab.ne
  | @cons _ y _ hby q' =>
    have hnodup := hcyc.edges_nodup
    simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
    have hsby_ne : s(b, y) ≠ s(a, b) := fun h => hnodup.1 (Or.inl h.symm)
    have hya : y ≠ a := fun h => hsby_ne (by subst h; exact Sym2.eq_swap)
    set β := c s(b, y)
    have hβα : β ≠ α := by
      have := hc b y a hby hab.symm hya
      rw [Sym2.eq_swap (a := b) (b := a)] at this
      exact this
    have hall : ∀ e ∈ (Walk.cons hab (Walk.cons hby q')).edges, c e = α ∨ c e = β := by
      intro e he
      set S := ((Walk.cons hab (Walk.cons hby q')).edges.map c).toFinset
      have hαS : α ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_map, Walk.edges_cons]
        exact ⟨s(a, b), List.mem_cons_self .., rfl⟩
      have hβS : β ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_map, Walk.edges_cons]
        exact ⟨s(b, y), List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
      have heS : c e ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_map]
        exact ⟨e, he, rfl⟩
      by_contra hnot
      push Not at hnot
      have hsub : ({α, β, c e} : Finset (Fin K)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 : ({α, β, c e} : Finset (Fin K)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hnot.2.symm]
        · simp [hβα.symm, hnot.1.symm]
      have := Finset.card_le_card hsub
      omega
    cases q' with
    | nil => exact absurd rfl hya
    | @cons _ y' _ hyy' q'' =>
      have hsyy'_ne_by : s(y, y') ≠ s(b, y) := by
        have := hnodup.2.1
        intro h; exact this (by rw [← h]; exact List.mem_cons_self ..)
      have hy'b : y' ≠ b := fun h => hsyy'_ne_by (by subst h; exact Sym2.eq_swap)
      have hcyy'_ne_β : c s(y, y') ≠ β := by
        have := hc y y' b hyy' hby.symm hy'b
        rw [Sym2.eq_swap (a := y) (b := b)] at this
        exact this
      have hcyy'_mem : s(y, y') ∈ (Walk.cons hab (Walk.cons hby (Walk.cons hyy' q''))).edges := by
        simp [Walk.edges_cons]
      have hcyy'_eq : c s(y, y') = α := (hall _ hcyy'_mem).resolve_right hcyy'_ne_β
      have hsyy'_ne_ab : s(y, y') ≠ s(a, b) := by
        intro h
        exact hnodup.1 (Or.inr (by rw [← h]; exact List.mem_cons_self ..))
      exact ⟨β, hβα, hall, y, hby, by simp [Walk.edges_cons], hsby_ne, rfl, y', hyy', hsyy'_ne_ab, hcyy'_eq⟩

private lemma bichromatic_cycle_step {V : Type} [DecidableEq V] {K : ℕ} {G : SimpleGraph V}
    {c : Sym2 V → Fin K} (hc : IsProper G c) {z a b : V} (p : G.Walk z z) (hp : p.IsCycle)
    (hcard : (p.edges.map c).toFinset.card < 3) (hab : s(a, b) ∈ p.edges) :
    ∃ β : Fin K, β ≠ c s(a, b) ∧
      (∃ x : V, G.Adj a x ∧ s(a, x) ≠ s(a, b) ∧ c s(a, x) = β ∧
        ∃ x' : V, G.Adj x x' ∧ s(x, x') ≠ s(a, b) ∧ c s(x, x') = c s(a, b)) ∧
      (∃ y : V, G.Adj b y ∧ s(b, y) ≠ s(a, b) ∧ c s(b, y) = β ∧
        ∃ y' : V, G.Adj y y' ∧ s(y, y') ≠ s(a, b) ∧ c s(y, y') = c s(a, b)) := by
  obtain ⟨h1, q1, hcyc1, hed1⟩ := cycle_start_with_edge p hp hab
  have hcard1 : ((Walk.cons h1 q1).edges.map c).toFinset.card < 3 := by
    convert hcard using 2
    ext k; simp only [List.mem_toFinset, List.mem_map, hed1]
  obtain ⟨β, hβα, hall1, y, hby, _, hsby, hcby, y', hyy', hsyy', hcyy'⟩ :=
    bichromatic_cycle_one_side hc h1 q1 hcyc1 hcard1
  have hba : s(b, a) ∈ p.edges := by rwa [Sym2.eq_swap]
  obtain ⟨h2, q2, hcyc2, hed2⟩ := cycle_start_with_edge p hp hba
  have hcard2 : ((Walk.cons h2 q2).edges.map c).toFinset.card < 3 := by
    convert hcard using 2
    ext k; simp only [List.mem_toFinset, List.mem_map, hed2]
  obtain ⟨β', hβ'α, _, x, hax, hsax_mem, hsax, hcax, x', hxx', hsxx', hcxx'⟩ :=
    bichromatic_cycle_one_side hc h2 q2 hcyc2 hcard2
  have hβ'_eq : β' = β := by
    have hmem : s(a, x) ∈ (Walk.cons h1 q1).edges := (hed1 _).mpr ((hed2 _).mp hsax_mem)
    have hdisj := hall1 s(a, x) hmem
    rw [hcax] at hdisj
    rw [Sym2.eq_swap (a := b) (b := a)] at hβ'α
    exact hdisj.resolve_left hβ'α
  rw [Sym2.eq_swap (a := b) (b := a)] at hsax hsxx' hcxx'
  exact ⟨β, hβα, ⟨x, hax, hsax, hβ'_eq ▸ hcax, x', hxx', hsxx', hcxx'⟩,
    ⟨y, hby, hsby, hcby, y', hyy', hsyy', hcyy'⟩⟩

/-! ### Incident color sets and edge updates -/

private def incidentColors {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin K) (u : V) : Finset (Fin K) :=
  (G.neighborFinset u).image (fun w => c s(u, w))

private lemma mem_incidentColors {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : Sym2 V → Fin K} {u : V} {α : Fin K} :
    α ∈ incidentColors G c u ↔ ∃ w, G.Adj u w ∧ c s(u, w) = α := by
  simp [incidentColors, SimpleGraph.mem_neighborFinset]

private lemma card_incidentColors_le {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin K) (u : V) :
    (incidentColors G c u).card ≤ G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_image_le

private def updateEdge {V : Type} [DecidableEq V] {K : ℕ}
    (c : Sym2 V → Fin K) (e : Sym2 V) (α : Fin K) : Sym2 V → Fin K :=
  fun e' => if e' = e then α else c e'

private lemma updateEdge_self {V : Type} [DecidableEq V] {K : ℕ}
    (c : Sym2 V → Fin K) (e : Sym2 V) (α : Fin K) : updateEdge c e α e = α :=
  if_pos rfl

private lemma updateEdge_ne {V : Type} [DecidableEq V] {K : ℕ}
    (c : Sym2 V → Fin K) {e e' : Sym2 V} (α : Fin K) (h : e' ≠ e) : updateEdge c e α e' = c e' :=
  if_neg h

/-! ### Edge deletion degree and card helpers -/

private lemma deleteEdge_adj {V : Type} {G : SimpleGraph V} {u v a b : V} :
    (G.deleteEdges {s(u, v)}).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  simp [SimpleGraph.deleteEdges_adj]

private lemma deleteEdge_degree_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    (G.deleteEdges {s(u, v)}).degree w ≤ G.degree w := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro x hx
  simp only [SimpleGraph.mem_neighborFinset, deleteEdge_adj] at hx ⊢
  exact hx.1

private lemma deleteEdge_maxDegree_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    (G.deleteEdges {s(u, v)}).maxDegree ≤ G.maxDegree :=
  (G.deleteEdges {s(u, v)}).maxDegree_le_of_forall_degree_le _ fun w =>
    le_trans deleteEdge_degree_le (G.degree_le_maxDegree w)

private lemma deleteEdge_degree_fst {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree u + 1 = G.degree u := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, deleteEdge_adj, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hux, hne⟩
      exact ⟨fun h => hne (by subst h; rfl), hux⟩
    · rintro ⟨hne, hux⟩
      refine ⟨hux, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hne rfl
      · exact huv.ne rfl
  rw [hsub]
  exact Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G u v).mpr huv)

private lemma deleteEdge_degree_snd {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree v + 1 = G.degree v := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (G.deleteEdges {s(u, v)}).neighborFinset v = (G.neighborFinset v).erase u := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, deleteEdge_adj, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hvx, hne⟩
      exact ⟨fun h => hne (by subst h; exact Sym2.eq_swap), hvx⟩
    · rintro ⟨hne, hvx⟩
      refine ⟨hvx, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact huv.ne rfl
      · exact hne rfl
  rw [hsub]
  exact Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm)

private lemma deleteEdge_edgeFinset_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).edgeFinset.card < G.edgeFinset.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, ?_⟩
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
  · intro e he
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at he ⊢
    exact he.1

/-! ### Extending a coloring across a single deleted edge -/

private lemma sym2_ne_of_adj_ne {V : Type} {a b d u v : V}
    (h1 : s(a, b) = s(u, v)) (hab_ne : a ≠ b) (hbd : b ≠ d) : s(a, d) ≠ s(u, v) := by
  intro h
  rw [← h1] at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact hbd rfl
  · exact hab_ne rfl

private lemma proper_add_edge {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {c : Sym2 V → Fin K} {α : Fin K}
    (hc : IsProper (G.deleteEdges {s(u, v)}) c)
    (hu : α ∉ incidentColors (G.deleteEdges {s(u, v)}) c u)
    (hv : α ∉ incidentColors (G.deleteEdges {s(u, v)}) c v) :
    IsProper G (updateEdge c s(u, v) α) := by
  intro a b d hab had hbd
  by_cases h1 : s(a, b) = s(u, v)
  · have h2 : s(a, d) ≠ s(u, v) := sym2_ne_of_adj_ne h1 hab.ne hbd
    rw [updateEdge, if_pos h1, updateEdge, if_neg h2]
    intro heq
    have had' : (G.deleteEdges {s(u, v)}).Adj a d := deleteEdge_adj.mpr ⟨had, h2⟩
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu (mem_incidentColors.mpr ⟨d, had', heq.symm⟩)
    · exact hv (mem_incidentColors.mpr ⟨d, had', heq.symm⟩)
  · by_cases h2 : s(a, d) = s(u, v)
    · rw [updateEdge, if_neg h1, updateEdge, if_pos h2]
      intro heq
      have hab' : (G.deleteEdges {s(u, v)}).Adj a b := deleteEdge_adj.mpr ⟨hab, h1⟩
      rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu (mem_incidentColors.mpr ⟨b, hab', heq⟩)
      · exact hv (mem_incidentColors.mpr ⟨b, hab', heq⟩)
    · rw [updateEdge_ne _ _ h1, updateEdge_ne _ _ h2]
      exact hc a b d (deleteEdge_adj.mpr ⟨hab, h1⟩) (deleteEdge_adj.mpr ⟨had, h2⟩) hbd

private lemma acyclic_add_edge_contra {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {c : Sym2 V → Fin K} {α : Fin K}
    (hc : IsAcyclicColoring (G.deleteEdges {s(u, v)}) c)
    (hu : α ∉ incidentColors (G.deleteEdges {s(u, v)}) c u)
    (hv : α ∉ incidentColors (G.deleteEdges {s(u, v)}) c v)
    (hbad : ¬ IsAcyclic G (updateEdge c s(u, v) α)) :
    ∃ β : Fin K, β ∈ incidentColors (G.deleteEdges {s(u, v)}) c u ∧
      β ∈ incidentColors (G.deleteEdges {s(u, v)}) c v ∧ β ≠ α ∧
      (∃ x, (G.deleteEdges {s(u, v)}).Adj u x ∧ c s(u, x) = β ∧
        α ∈ incidentColors (G.deleteEdges {s(u, v)}) c x) ∧
      (∃ y, (G.deleteEdges {s(u, v)}).Adj v y ∧ c s(v, y) = β ∧
        α ∈ incidentColors (G.deleteEdges {s(u, v)}) c y) := by
  set G' := G.deleteEdges {s(u, v)}
  set c' := updateEdge c s(u, v) α
  have hprop : IsProper G c' := proper_add_edge hc.1 hu hv
  simp only [IsAcyclic] at hbad
  push Not at hbad
  obtain ⟨z, p, hp, hcard⟩ := hbad
  have huv_mem : s(u, v) ∈ p.edges := by
    by_contra hnot
    have htr : ∀ e ∈ p.edges, e ∈ G'.edgeSet := by
      intro e he
      simp only [G', SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨Walk.edges_subset_edgeSet p he, fun h => hnot (h ▸ he)⟩
    have hcyc' : (p.transfer G' htr).IsCycle := hp.transfer htr
    have h3 := hc.2 z (p.transfer G' htr) hcyc'
    have heq_map : (p.transfer G' htr).edges.map c = p.edges.map c' := by
      rw [Walk.edges_transfer]
      apply List.map_congr_left
      intro e he
      have hne : e ≠ s(u, v) := fun h => hnot (h ▸ he)
      exact (updateEdge_ne c α hne).symm
    rw [heq_map] at h3
    omega
  obtain ⟨β, hβα, ⟨x, hux, hsux, hcux, x', hxx', hsxx', hcxx'⟩,
      ⟨y, hvy, hsvy, hcvy, y', hyy', hsyy', hcyy'⟩⟩ :=
    bichromatic_cycle_step hprop p hp hcard huv_mem
  dsimp only [c'] at hβα hcux hcxx' hcvy hcyy'
  rw [updateEdge_self] at hβα hcxx' hcyy'
  rw [updateEdge_ne _ _ hsux] at hcux
  rw [updateEdge_ne _ _ hsxx'] at hcxx'
  rw [updateEdge_ne _ _ hsvy] at hcvy
  rw [updateEdge_ne _ _ hsyy'] at hcyy'
  have hux' : G'.Adj u x := deleteEdge_adj.mpr ⟨hux, hsux⟩
  have hxx'' : G'.Adj x x' := deleteEdge_adj.mpr ⟨hxx', hsxx'⟩
  have hvy' : G'.Adj v y := deleteEdge_adj.mpr ⟨hvy, hsvy⟩
  have hyy'' : G'.Adj y y' := deleteEdge_adj.mpr ⟨hyy', hsyy'⟩
  exact ⟨β, mem_incidentColors.mpr ⟨x, hux', hcux⟩, mem_incidentColors.mpr ⟨y, hvy', hcvy⟩, hβα,
    ⟨x, hux', hcux, mem_incidentColors.mpr ⟨x', hxx'', hcxx'⟩⟩,
    ⟨y, hvy', hcvy, mem_incidentColors.mpr ⟨y', hyy'', hcyy'⟩⟩⟩

private lemma card_sdiff_univ_fin {K : ℕ} (S : Finset (Fin K)) :
    (Finset.univ \ S).card + S.card = K := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simpa using h

private lemma exists_unused_color {K : ℕ} (used : Finset (Fin K)) (h : used.card < K) :
    ∃ a, a ∉ used := by
  have hcard := card_sdiff_univ_fin used
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ used).card by omega)
  exact ⟨a, (Finset.mem_sdiff.mp ha).2⟩

private lemma restore_leaf {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hu : G.degree u = 1) (hD : G.maxDegree ≤ D) {c : Sym2 V → Fin (D + 2)}
    (hc : IsAcyclicColoring (G.deleteEdges {s(u, v)}) c) :
    ∃ c' : Sym2 V → Fin (D + 2), IsAcyclicColoring G c' := by
  let J := G.deleteEdges {s(u, v)}
  let A := incidentColors J c u
  let B := incidentColors J c v
  have hu' : J.degree u = 0 := by
    have h := deleteEdge_degree_fst huv
    change J.degree u + 1 = G.degree u at h
    omega
  have hA : A = ∅ := Finset.card_eq_zero.mp (by
    have h := card_incidentColors_le J c u
    change A.card ≤ J.degree u at h
    omega)
  have hB : B.card < D + 2 := by
    calc
      B.card ≤ J.degree v := card_incidentColors_le J c v
      _ ≤ G.degree v := deleteEdge_degree_le
      _ ≤ G.maxDegree := G.degree_le_maxDegree _
      _ < D + 2 := by omega
  obtain ⟨a, haB⟩ := exists_unused_color B hB
  have haA : a ∉ A := by simp [hA]
  refine ⟨updateEdge c s(u, v) a, proper_add_edge hc.1 haA haB, ?_⟩
  by_contra hbad
  obtain ⟨b, hbA, _⟩ := acyclic_add_edge_contra hc haA haB hbad
  change b ∈ A at hbA
  simp [hA] at hbA

private lemma restore_degree_two {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) (hu : G.degree u = 2)
    (hD : G.maxDegree ≤ D) (hsum : G.degree v + G.degree w ≤ D + 3)
    {c : Sym2 V → Fin (D + 2)} (hc : IsAcyclicColoring (G.deleteEdges {s(u, v)}) c) :
    ∃ c' : Sym2 V → Fin (D + 2), IsAcyclicColoring G c' := by
  let J := G.deleteEdges {s(u, v)}
  let A := incidentColors J c u
  let B := incidentColors J c v
  let C := incidentColors J c w
  let b := c s(u, w)
  have huw' : J.Adj u w := deleteEdge_adj.mpr ⟨huw, sym2_ne_of_adj_ne rfl huv.ne hvw⟩
  have hJu : J.degree u = 1 := by
    have h := deleteEdge_degree_fst huv
    change J.degree u + 1 = G.degree u at h
    omega
  have hunique (x : V) (hx : J.Adj u x) : x = w := by
    have hsmall : (J.neighborFinset u).card ≤ 1 := by
      rw [card_neighborFinset_eq_degree, hJu]
    exact Finset.card_le_one.mp hsmall x ((mem_neighborFinset _ _ _).mpr hx)
      w ((mem_neighborFinset _ _ _).mpr huw')
  have hA : ∀ a ∈ A, a = b := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := mem_incidentColors.mp ha
    rw [hunique x hx] at hxa
    exact hxa.symm
  have hbC : b ∈ C := mem_incidentColors.mpr ⟨u, huw'.symm, by rw [Sym2.eq_swap]⟩
  have hB : B.card + 1 ≤ G.degree v := by
    rw [← deleteEdge_degree_snd (u := u) huv]
    exact Nat.add_le_add_right (card_incidentColors_le J c v) 1
  have hC : C.card ≤ G.degree w := (card_incidentColors_le J c w).trans deleteEdge_degree_le
  have hrestore (a : Fin (D + 2)) (haA : a ∉ A) (haB : a ∉ B)
      (hprevent : b ∉ B ∨ a ∉ C) : ∃ c' : Sym2 V → Fin (D + 2), IsAcyclicColoring G c' := by
    refine ⟨updateEdge c s(u, v) a, proper_add_edge hc.1 haA haB, ?_⟩
    by_contra hbad
    obtain ⟨β, hβA, hβB, _, ⟨x, hx, _, haX⟩, _⟩ :=
      acyclic_add_edge_contra hc haA haB hbad
    change β ∈ A at hβA
    change β ∈ B at hβB
    rw [hA β hβA] at hβB
    rw [hunique x hx] at haX
    exact hprevent.elim (fun h => h hβB) (fun h => h haX)
  by_cases hbB : b ∈ B
  · have hinter : 0 < (B ∩ C).card := Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨hbB, hbC⟩⟩
    have hcard := Finset.card_union_add_card_inter B C
    obtain ⟨a, ha⟩ := exists_unused_color (B ∪ C) (by omega : (B ∪ C).card < D + 2)
    have haB : a ∉ B := fun h => ha (Finset.mem_union_left _ h)
    have haC : a ∉ C := fun h => ha (Finset.mem_union_right _ h)
    exact hrestore a (fun h => haB ((hA a h).symm ▸ hbB)) haB (Or.inr haC)
  · have hBmax := G.degree_le_maxDegree v
    have hcard := Finset.card_insert_le b B
    obtain ⟨a, ha⟩ := exists_unused_color (insert b B) (by omega : (insert b B).card < D + 2)
    have haA : a ∉ A := fun h => ha (Finset.mem_insert.mpr (Or.inl (hA a h)))
    have haB : a ∉ B := fun h => ha (Finset.mem_insert.mpr (Or.inr h))
    exact hrestore a haA haB (Or.inl hbB)

/-- The case in which every nonisolated vertex has degree at least three. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    5 ≤ D → G.maxDegree ≤ D → (∀ u : V, 0 < G.degree u → 3 ≤ G.degree u) →
    ∃ c : Sym2 V → Fin (D + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

/-- The degree-two case with no leaves and a large neighbor degree sum at every degree-two vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    5 ≤ D → G.maxDegree ≤ D → (∀ u : V, G.degree u ≠ 1) →
    (∃ u : V, G.degree u = 2) →
    (∀ u v w : V, G.degree u = 2 → G.Adj u v → G.Adj u w → v ≠ w →
      D + 3 < G.degree v + G.degree w) →
    ∃ c : Sym2 V → Fin (D + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_opg_acyclic_edge_coloring_R1.H2 := by
  classical
  intro h1 h2 V _ G _ _ hfive
  suffices aux : ∀ (m : ℕ) (J : SimpleGraph V) [DecidableRel J.Adj],
      J.edgeFinset.card = m → J.maxDegree ≤ G.maxDegree →
        ∃ c : Sym2 V → Fin (G.maxDegree + 2), IsAcyclicColoring J c from
    aux G.edgeFinset.card G rfl le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro J _ hm hbound
    have extend (u v : V) (huv : J.Adj u v) :
        ∃ c : Sym2 V → Fin (G.maxDegree + 2), IsAcyclicColoring (J.deleteEdges {s(u, v)}) c := by
      have hlt := deleteEdge_edgeFinset_card_lt huv
      rw [hm] at hlt
      exact ih _ hlt _ rfl (deleteEdge_maxDegree_le.trans hbound)
    by_cases hleaf : ∃ u : V, J.degree u = 1
    · obtain ⟨u, hu⟩ := hleaf
      obtain ⟨v, huv⟩ := (J.degree_pos_iff_exists_adj u).mp (show 0 < J.degree u by omega)
      obtain ⟨c, hc⟩ := extend u v huv
      exact restore_leaf huv hu hbound hc
    · by_cases htwo : ∃ u : V, J.degree u = 2
      · by_cases hlow : ∃ u v w : V, J.degree u = 2 ∧ J.Adj u v ∧ J.Adj u w ∧ v ≠ w ∧
            J.degree v + J.degree w ≤ G.maxDegree + 3
        · obtain ⟨u, v, w, hu, huv, huw, hvw, hsum⟩ := hlow
          obtain ⟨c, hc⟩ := extend u v huv
          exact restore_degree_two huv huw hvw hu hbound hsum hc
        · exact h2 V J G.maxDegree hfive hbound (fun u hu => hleaf ⟨u, hu⟩) htwo
            (fun u v w hu huv huw hvw => Nat.lt_of_not_ge fun hsum => hlow ⟨u, v, w, hu, huv, huw, hvw, hsum⟩)
      · exact h1 V J G.maxDegree hfive hbound (fun u hu => by
          have hne1 : J.degree u ≠ 1 := fun h => hleaf ⟨u, h⟩
          have hne2 : J.degree u ≠ 2 := fun h => htwo ⟨u, h⟩
          omega)

end OMA.R_opg_acyclic_edge_coloring_R1_H2_R2
