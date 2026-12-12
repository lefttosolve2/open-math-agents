import OMAStatements.S_opg_acyclic_edge_coloring

/-!
# Acyclic edge-colouring: 2-core leaf pruning, connected components, and bipartite split

Unconditionally proves:
1. Palette monotonicity for acyclic edge-colourings (`Fin K₁ → Fin K₂` for `K₁ ≤ K₂`).
2. Vertices on any simple cycle have degree at least `2`, so deleting a vertex of degree at
   most `1` preserves all cycles and any acyclic `(Δ + 2)`-edge-colouring of `G - v` extends
   to `G` (since the unique neighbor of a leaf has at most `Δ - 1` other incident edges,
   leaving at least `3` free colors). In particular, all forests and `Δ ≤ 1` graphs are closed.
3. Connected-component decomposition preserving minimum degree `≥ 2`.

Reduces the Acyclic Edge-Colouring Conjecture to connected graphs of minimum degree at least `2`,
split orthogonally into:
- `H1`: connected bipartite graphs with `∀ v, 2 ≤ G.degree v`,
- `H2`: connected non-bipartite graphs with `∀ v, 2 ≤ G.degree v`.
-/

namespace OMA.R_opg_acyclic_edge_coloring_R2

open Classical SimpleGraph

private lemma cast_acyclic {V : Type} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) {G : SimpleGraph V}
    {c : Sym2 V → Fin K₁}
    (hp : ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w))
    (ha : ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card) :
    (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w →
      Fin.castLE hK (c s(u, v)) ≠ Fin.castLE hK (c s(u, w))) ∧
    ∀ (x : V) (p : G.Walk x x), p.IsCycle →
      3 ≤ (p.edges.map (fun e => Fin.castLE hK (c e))).toFinset.card := by
  refine ⟨fun u v w huv huw hvw h => hp u v w huv huw hvw (Fin.castLE_injective hK h), ?_⟩
  intro x p hcyc
  have heq : (p.edges.map (fun e => Fin.castLE hK (c e))).toFinset =
      (p.edges.map c).toFinset.image (Fin.castLE hK) := by
    ext k
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩; exact ⟨c e, ⟨e, he, rfl⟩, rfl⟩
    · rintro ⟨a, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hK)]
  exact ha x p hcyc

private lemma degree_ge_two_of_mem_cycle {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x v : V} (p : G.Walk x x) (hp : p.IsCycle) (hv : v ∈ p.support) :
    2 ≤ G.degree v := by
  let r : G.Walk v v := p.rotate v hv
  have hr : r.IsCycle := hp.rotate hv
  cases hreq : r with
  | nil => exact absurd hreq hr.ne_nil
  | @cons _ u₁ _ hvu₁ q =>
    cases hqeq : q.reverse with
    | nil =>
      exact absurd hvu₁ (G.loopless.irrefl v)
    | @cons _ u₂ _ hvu₂ q' =>
      have hne : u₁ ≠ u₂ := by
        intro heq
        subst heq
        have htrail : r.IsTrail := hr.isTrail
        rw [hreq] at htrail
        have hnd : (Walk.cons hvu₁ q).edges.Nodup := htrail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        apply hnd.1
        have hmem_rev : s(v, u₁) ∈ q.reverse.edges := by
          rw [hqeq, Walk.edges_cons]
          exact List.mem_cons_self
        rwa [Walk.edges_reverse, List.mem_reverse] at hmem_rev
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz1 | hz2
        · rw [hz1]; exact (mem_neighborFinset G v u₁).mpr hvu₁
        · rw [hz2]; exact (mem_neighborFinset G v u₂).mpr hvu₂
      calc 2 = ({u₁, u₂} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub

private lemma induce_maxDegree_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Set V) [Fintype P] [DecidableRel (G.induce P).Adj] :
    (G.induce P).maxDegree ≤ G.maxDegree := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have hle : (G.induce P).degree v ≤ G.degree v.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw; rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢; exact hw
    · intro a _ b _ h; exact Subtype.ext h
  exact hle.trans (G.degree_le_maxDegree v.1)

private lemma induce_component_connected {V : Type} (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce {v : V | G.connectedComponentMk v = C}).Connected := by
  obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  have : Nonempty {v : V | G.connectedComponentMk v = C} := ⟨⟨v₀, hv₀⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.exact (a.2.trans b.2.symm)
  suffices ∀ {x y : V} (w : G.Walk x y) (hx : G.connectedComponentMk x = C)
      (hy : G.connectedComponentMk y = C),
      (G.induce {v : V | G.connectedComponentMk v = C}).Reachable ⟨x, hx⟩ ⟨y, hy⟩ from this p a.2 b.2
  intro x y w
  induction w with
  | nil => intro hx _; exact Reachable.refl _
  | @cons u v w huv p ih =>
    intro hu hw
    have hv : G.connectedComponentMk v = C :=
      (ConnectedComponent.sound huv.reachable).symm.trans hu
    have huv' : (G.induce {v : V | G.connectedComponentMk v = C}).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
    exact huv'.reachable.trans (ih hv hw)

private lemma induce_component_degree_eq {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.ConnectedComponent)
    (v : {x : V | G.connectedComponentMk x = C}) :
    (G.induce {x : V | G.connectedComponentMk x = C}).degree v = G.degree v.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw; rw [mem_neighborFinset] at hw ⊢; exact hw
  · intro a _ b _ h; exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hwC : G.connectedComponentMk w = C :=
      (ConnectedComponent.sound hw.reachable).symm.trans v.2
    refine ⟨⟨w, hwC⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact hw

private lemma walk_lift_induce {V : Type} {G : SimpleGraph V} {P : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ P) (hb : b ∈ P) (hsupp : ∀ z ∈ p.support, z ∈ P) :
    ∃ q : (G.induce P).Walk ⟨a, ha⟩ ⟨b, hb⟩, q.edges.map (Sym2.map Subtype.val) = p.edges ∧
      q.support.map Subtype.val = p.support := by
  induction p with
  | nil =>
    exact ⟨Walk.nil, rfl, rfl⟩
  | @cons u v w huv p ih =>
    have hv : v ∈ P := hsupp v (by simp)
    have hp_supp : ∀ z ∈ p.support, z ∈ P := fun z hz => hsupp z (by simp [hz])
    obtain ⟨q, hqe, hqs⟩ := ih hv hb hp_supp
    have huv' : (G.induce P).Adj ⟨u, ha⟩ ⟨v, hv⟩ := huv
    refine ⟨Walk.cons huv' q, ?_, ?_⟩
    · simp [Walk.edges_cons, hqe]
    · simp [Walk.support_cons, hqs]

private lemma isCycle_of_map_subtype {V : Type} {G : SimpleGraph V} {P : Set V}
    {a : P} {q : (G.induce P).Walk a a} {p : G.Walk a.1 a.1}
    (hp : p.IsCycle) (hqe : q.edges.map (Sym2.map Subtype.val) = p.edges)
    (hqs : q.support.map Subtype.val = p.support) :
    q.IsCycle := by
  refine Walk.IsCycle.mk (Walk.IsCircuit.mk (Walk.IsTrail.mk ?_) ?_) ?_
  · have hnd : (q.edges.map (Sym2.map Subtype.val)).Nodup := hqe ▸ hp.isTrail.edges_nodup
    exact List.Nodup.of_map _ hnd
  · intro hnil
    subst hnil
    have : p.edges = [] := by simpa using hqe.symm
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons _ _ => simp at this
  · have hnd : (q.support.tail.map Subtype.val).Nodup := by
      rw [List.map_tail, hqs]
      exact hp.support_nodup
    exact List.Nodup.of_map _ hnd

private lemma extend_leaf_acyclic {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hdv : G.degree v ≤ 1)
    (hsub : ∃ c' : Sym2 {x : V | x ≠ v} → Fin (G.maxDegree + 2),
      (∀ u w z, (G.induce {x : V | x ≠ v}).Adj u w → (G.induce {x : V | x ≠ v}).Adj u z →
        w ≠ z → c' s(u, w) ≠ c' s(u, z)) ∧
      ∀ (x : {x : V | x ≠ v}) (q : (G.induce {x : V | x ≠ v}).Walk x x),
        q.IsCycle → 3 ≤ (q.edges.map c').toFinset.card) :
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u w z : V, G.Adj u w → G.Adj u z → w ≠ z → c s(u, w) ≠ c s(u, z)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card := by
  rcases hsub with ⟨c', hc'p, hc'a⟩
  -- Pick a color for the at most one edge incident to v
  have hcol_leaf : ∃ col : Fin (G.maxDegree + 2),
      ∀ (u w : V) (hvu : G.Adj v u), G.Adj u w → ∀ (hwv : w ≠ v),
        col ≠ c' s(⟨u, (G.ne_of_adj hvu).symm⟩, ⟨w, hwv⟩) := by
    by_cases hex : ∃ u : V, G.Adj v u
    · rcases hex with ⟨u, hvu⟩
      have hu_uniq : ∀ u', G.Adj v u' → u' = u := by
        intro u' hvu'
        by_contra hne
        have h2 : 2 ≤ G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]
          have hsub : ({u, u'} : Finset V) ⊆ G.neighborFinset v := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzu | hzu'
            · rw [hzu]; exact (mem_neighborFinset G v u).mpr hvu
            · rw [hzu']; exact (mem_neighborFinset G v u').mpr hvu'
          calc 2 = ({u, u'} : Finset V).card := (Finset.card_pair (Ne.symm hne)).symm
            _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub
        omega
      let used : Finset (Fin (G.maxDegree + 2)) :=
        ((G.neighborFinset u).erase v).attach.image
          (fun w => c' s(⟨u, hvu.ne.symm⟩, ⟨w.1, (Finset.mem_erase.mp w.2).1⟩))
      have hused : used.card < (Finset.univ : Finset (Fin (G.maxDegree + 2))).card := by
        have h1 : used.card ≤ G.degree u := by
          calc used.card ≤ ((G.neighborFinset u).erase v).attach.card := Finset.card_image_le
            _ = ((G.neighborFinset u).erase v).card := Finset.card_attach
            _ ≤ (G.neighborFinset u).card := Finset.card_le_card (Finset.erase_subset _ _)
            _ = G.degree u := G.card_neighborFinset_eq_degree u
        have h2 := G.degree_le_maxDegree u
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, _, hcol⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      refine ⟨col, ?_⟩
      intro u' w hvu' hu'w hwv heq
      have hu'eq : u' = u := hu_uniq u' hvu'
      subst hu'eq
      apply hcol
      refine Finset.mem_image.mpr ⟨⟨w, Finset.mem_erase.mpr ⟨hwv, (mem_neighborFinset G u' w).mpr hu'w⟩⟩,
        Finset.mem_attach _ _, heq.symm⟩
    · push Not at hex
      exact ⟨0, fun u _ hvu => absurd hvu (hex u)⟩
  obtain ⟨col, hcol⟩ := hcol_leaf
  let c : Sym2 V → Fin (G.maxDegree + 2) := fun e =>
    if h : ∃ e' : Sym2 {x : V | x ≠ v}, e'.map Subtype.val = e then
      c' (Classical.choose h)
    else col
  have hc_pair : ∀ (a b : V) (ha : a ≠ v) (hb : b ≠ v),
      c s(a, b) = c' s(⟨a, ha⟩, ⟨b, hb⟩) := by
    intro a b ha hb
    have hex : ∃ e' : Sym2 {x : V | x ≠ v}, e'.map Subtype.val = s(a, b) :=
      ⟨s(⟨a, ha⟩, ⟨b, hb⟩), by simp⟩
    simp only [c, dif_pos hex]
    congr 1
    exact Sym2.map.injective Subtype.val_injective (Classical.choose_spec hex)
  have hc_inc : ∀ a : V, c s(v, a) = col := by
    intro a
    have hnot : ¬ ∃ e' : Sym2 {x : V | x ≠ v}, e'.map Subtype.val = s(v, a) := by
      rintro ⟨e', he'⟩
      have hvmem : v ∈ e'.map Subtype.val := by rw [he']; exact Sym2.mem_mk_left v a
      rw [Sym2.mem_map] at hvmem
      rcases hvmem with ⟨x, _, hxv⟩
      exact x.2 hxv
    dsimp only [c]
    rw [dif_neg hnot]
  have hc_inc' : ∀ a : V, c s(a, v) = col := by
    intro a
    rw [Sym2.eq_swap]
    exact hc_inc a
  refine ⟨c, ?_, ?_⟩
  · intro u w z huw huz hwz
    by_cases huv : u = v
    · subst huv
      exfalso
      have h2 : 2 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : ({w, z} : Finset V) ⊆ G.neighborFinset u := by
          intro t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with htw | htz
          · rw [htw]; exact (mem_neighborFinset G u w).mpr huw
          · rw [htz]; exact (mem_neighborFinset G u z).mpr huz
        calc 2 = ({w, z} : Finset V).card := (Finset.card_pair hwz).symm
          _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
      omega
    · by_cases hwv : w = v
      · subst hwv
        have hzv : z ≠ w := hwz.symm
        rw [hc_inc' u, hc_pair u z huv hzv]
        exact hcol u z huw.symm huz hzv
      · by_cases hzv : z = v
        · subst hzv
          rw [hc_pair u w huv hwv, hc_inc' u]
          exact (hcol u w huz.symm huw hwv).symm
        · rw [hc_pair u w huv hwv, hc_pair u z huv hzv]
          exact hc'p ⟨u, huv⟩ ⟨w, hwv⟩ ⟨z, hzv⟩ huw huz (fun h => hwz (congrArg Subtype.val h))
  · intro x p hp
    have hv_not : v ∉ p.support := fun hmem => by
      have h2 := degree_ge_two_of_mem_cycle G p hp hmem
      omega
    have hx : x ≠ v := fun h => hv_not (h ▸ Walk.start_mem_support p)
    have hsupp : ∀ z ∈ p.support, z ≠ v := fun z hz hzv => hv_not (hzv ▸ hz)
    obtain ⟨q, hqe, hqs⟩ := walk_lift_induce p hx hx hsupp
    have hqcyc : q.IsCycle := isCycle_of_map_subtype hp hqe hqs
    have hmap : p.edges.map c = q.edges.map c' := by
      rw [← hqe, List.map_map]
      refine List.map_congr_left fun e _ => ?_
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Function.comp_apply, Sym2.map_mk]
        exact hc_pair a.1 b.1 a.2 b.2
    rw [hmap]
    exact hc'a ⟨x, hx⟩ q hqcyc

/-- Acyclic edge-colouring conjecture for connected bipartite graphs of minimum degree at least `2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.Colorable 2 → (∀ v : V, 2 ≤ G.degree v) →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

/-- Acyclic edge-colouring conjecture for connected non-bipartite graphs of minimum degree at least `2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ G.Colorable 2 → (∀ v : V, 2 ≤ G.degree v) →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

theorem main : H1 → H2 → type_of% @OMA.S_opg_acyclic_edge_coloring.main := by
  intro h1 h2 V _ G _
  suffices hstrong : ∀ (n : ℕ) (U : Type) [Fintype U] (H : SimpleGraph U) [DecidableRel H.Adj],
      Fintype.card U = n →
      ∃ c : Sym2 U → Fin (H.maxDegree + 2),
        (∀ u v w : U, H.Adj u v → H.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
        ∀ (x : U) (p : H.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card from
    hstrong (Fintype.card V) V G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ H _ hcard
    by_cases hleaf : ∃ v : U, H.degree v ≤ 1
    · rcases hleaf with ⟨v, hdv⟩
      let U' := {x : U | x ≠ v}
      have hcard_lt : Fintype.card U' < n := by
        have h1 : Fintype.card U' = (Finset.univ.erase v).card := by
          rw [Fintype.card_of_subtype (Finset.univ.erase v) (by simp [U'])]
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
        have hpos : 0 < n := hcard ▸ Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      obtain ⟨c', hc'p, hc'a⟩ := ih _ hcard_lt U' (H.induce {x : U | x ≠ v}) rfl
      have hle : (H.induce {x : U | x ≠ v}).maxDegree + 2 ≤ H.maxDegree + 2 :=
        Nat.add_le_add_right (induce_maxDegree_le H _) 2
      have ⟨hcp, hca⟩ := cast_acyclic hle hc'p hc'a
      exact extend_leaf_acyclic H v hdv ⟨fun e => Fin.castLE hle (c' e), hcp, hca⟩
    · push Not at hleaf
      have hcomp : ∀ C : H.ConnectedComponent,
          ∃ c : Sym2 {x : U | H.connectedComponentMk x = C} → Fin (H.maxDegree + 2),
            (∀ u v w, (H.induce {x : U | H.connectedComponentMk x = C}).Adj u v →
              (H.induce {x : U | H.connectedComponentMk x = C}).Adj u w → v ≠ w →
              c s(u, v) ≠ c s(u, w)) ∧
            ∀ (x : {x : U | H.connectedComponentMk x = C})
              (p : (H.induce {x : U | H.connectedComponentMk x = C}).Walk x x),
              p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card := by
        intro C
        let HC := H.induce {x : U | H.connectedComponentMk x = C}
        have hconn : HC.Connected := induce_component_connected H C
        have hdeg : ∀ x, 2 ≤ HC.degree x := fun x => by
          rw [induce_component_degree_eq H C x]
          exact hleaf x.1
        have hraw : ∃ c : Sym2 {x : U | H.connectedComponentMk x = C} → Fin (HC.maxDegree + 2),
            (∀ u v w, HC.Adj u v → HC.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
            ∀ x (p : HC.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card := by
          by_cases hbip : HC.Colorable 2
          · exact h1 _ HC hconn hbip hdeg
          · exact h2 _ HC hconn hbip hdeg
        rcases hraw with ⟨c, hcp, hca⟩
        have hle : HC.maxDegree + 2 ≤ H.maxDegree + 2 :=
          Nat.add_le_add_right (induce_maxDegree_le H _) 2
        exact ⟨fun e => Fin.castLE hle (c e), cast_acyclic hle hcp hca⟩
      choose cC hcC using hcomp
      let col : Sym2 U → Fin (H.maxDegree + 2) := fun e =>
        if h : ∃ (C : H.ConnectedComponent) (e' : Sym2 {x : U | H.connectedComponentMk x = C}),
            e'.map Subtype.val = e then
          cC (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        else 0
      have hcol_pair : ∀ (C : H.ConnectedComponent) (a b : {x : U | H.connectedComponentMk x = C}),
          col s(a.1, b.1) = cC C s(a, b) := by
        intro C a b
        have hex : ∃ (C' : H.ConnectedComponent) (e' : Sym2 {x : U | H.connectedComponentMk x = C'}),
            e'.map Subtype.val = s(a.1, b.1) := ⟨C, s(a, b), by simp⟩
        simp only [col, dif_pos hex]
        let C' := Classical.choose hex
        have hspec := Classical.choose_spec hex
        let e' := Classical.choose hspec
        have he' : e'.map Subtype.val = s(a.1, b.1) := Classical.choose_spec hspec
        have ha_mem : a.1 ∈ e'.map Subtype.val := by rw [he']; exact Sym2.mem_mk_left _ _
        rw [Sym2.mem_map] at ha_mem
        rcases ha_mem with ⟨x, _, hxa⟩
        have hCC' : C' = C := x.2.symm.trans (hxa.symm ▸ a.2)
        have hcast : ∀ (C1 : H.ConnectedComponent) (e1 : Sym2 {x : U | H.connectedComponentMk x = C1}),
            C1 = C → e1.map Subtype.val = s(a.1, b.1) → cC C1 e1 = cC C s(a, b) := by
          intro C1 e1 hEq he1
          subst hEq
          congr 1
          exact Sym2.map.injective Subtype.val_injective he1
        exact hcast C' e' hCC' he'
      refine ⟨col, ?_, ?_⟩
      · intro u v w huv huw hvw
        let C := H.connectedComponentMk u
        have hv : H.connectedComponentMk v = C := (ConnectedComponent.sound huv.reachable).symm
        have hw : H.connectedComponentMk w = C := (ConnectedComponent.sound huw.reachable).symm
        rw [hcol_pair C ⟨u, rfl⟩ ⟨v, hv⟩, hcol_pair C ⟨u, rfl⟩ ⟨w, hw⟩]
        exact (hcC C).1 ⟨u, rfl⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv huw (fun h => hvw (congrArg Subtype.val h))
      · intro x p hp
        let C := H.connectedComponentMk x
        have hsupp : ∀ z ∈ p.support, z ∈ {y : U | H.connectedComponentMk y = C} := by
          intro z hz
          exact (ConnectedComponent.sound (p.takeUntil z hz).reachable).symm
        obtain ⟨q, hqe, hqs⟩ := walk_lift_induce (P := {y : U | H.connectedComponentMk y = C}) p rfl rfl hsupp
        have hqcyc : q.IsCycle := isCycle_of_map_subtype hp hqe hqs
        have hmap : p.edges.map col = q.edges.map (cC C) := by
          rw [← hqe, List.map_map]
          refine List.map_congr_left fun e _ => ?_
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Function.comp_apply, Sym2.map_mk]
            exact hcol_pair C a b
        rw [hmap]
        exact (hcC C).2 ⟨x, rfl⟩ q hqcyc

end OMA.R_opg_acyclic_edge_coloring_R2
