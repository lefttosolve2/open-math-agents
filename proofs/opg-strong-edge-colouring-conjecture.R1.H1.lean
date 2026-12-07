import OMAReductions.R_opg_strong_edge_colouring_conjecture_R1

/-!
# Strong edge colouring conjecture for maximum degree 2 and 3

We prove `OMA.R_opg_strong_edge_colouring_conjecture_R1.H1`: every finite simple graph `G` with
`2 ≤ G.maxDegree ≤ 3` admits a strong edge-colouring with `5` colours when `Δ = 2` and `10`
colours when `Δ = 3` (Andersen 1992; Horák–Qing–Trotter 1993).

Our proof is completely self-contained and avoids recolouring chains:
1. For `Δ ≤ 2`, every edge conflicts with at most `4` other edges, so greedy `5`-colouring works.
2. For `Δ ≤ 3`, we reduce to connected graphs. For any nonempty root set `H ⊆ V`, reverse-order
   peeling greedily `10`-colours all edges with both endpoints outside `H` (each has `≤ 9`
   conflicts). This immediately handles any non-3-regular connected subcubic graph (`H = {v₀}` with
   `deg v₀ ≤ 2`) and any cubic graph with a triangle (`H = {u}`).
3. For triangle-free cubic graphs with girth `≥ 6`, taking a 4-vertex claw `H = {u, x, y, z}` leaves
   `3` claw edges (lists `≥ 6`) and `3` disjoint pairs of boundary edges (lists `≥ 4`); at least
   `20` colour triples admit an SDR for the claw while each pair forbids at most `4` triples
   (`3 * 4 = 12 < 20`).
4. For triangle-free cubic graphs containing a `4`-cycle or `5`-cycle, taking `H` to be the cycle
   (or `K_{2,3}` / `C₄` with an opposite-spoke chord) leaves `8`–`11` edges whose list colourability
   is certified directly by Combinatorial Nullstellensatz over `ZMod 1009` via exact divided
   differences.
-/

namespace OMA.StrongEdgeColouringH1

open OMA.S_opg_strong_edge_colouring_conjecture
open OMA.R_opg_strong_edge_colouring_conjecture_R1

-- ============================================================================
-- Section 1: Edge conflicts, partial strong colourings, and the Δ ≤ 2 case
-- ============================================================================

section Basic

open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Two edges conflict in a strong edge-colouring if they are distinct and share a vertex or are
joined by an edge of `G`. -/
def EdgesConflict (e f : G.edgeSet) : Prop :=
  e ≠ f ∧ ∃ x ∈ (e : Sym2 V), ∃ y ∈ (f : Sym2 V), x = y ∨ G.Adj x y

lemma edgesConflict_symm {e f : G.edgeSet} (h : EdgesConflict G e f) : EdgesConflict G f e := by
  rcases h with ⟨hne, x, hx, y, hy, hxy⟩
  refine ⟨hne.symm, y, hy, x, hx, ?_⟩
  rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr hadj.symm

lemma edgesConflict_irrefl (e : G.edgeSet) : ¬ EdgesConflict G e e :=
  fun h => h.1 rfl

lemma isStrongEdgeColouring_iff {m : ℕ} (c : G.edgeSet → Fin m) :
    IsStrongEdgeColouring G c ↔ ∀ e f : G.edgeSet, EdgesConflict G e f → c e ≠ c f := by
  constructor
  · intro hc e f ⟨hne, x, hx, y, hy, hxy⟩ hceq
    have h := hc e f hne hceq x hx y hy
    rcases hxy with rfl | hadj
    · exact h.1 rfl
    · exact h.2 hadj
  · intro h e f hne hceq x hx y hy
    constructor
    · intro hxy
      exact h e f ⟨hne, x, hx, y, hy, Or.inl hxy⟩ hceq
    · intro hadj
      exact h e f ⟨hne, x, hx, y, hy, Or.inr hadj⟩ hceq

/-- Partial strong edge-colouring valid on a subset `E` of edges. -/
def StrongOn [Fintype V] [DecidableRel G.Adj] {m : ℕ}
    (E : Finset G.edgeSet) (c : G.edgeSet → Fin m) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, EdgesConflict G e f → c e ≠ c f

lemma strongOn_univ_iff [Fintype V] [DecidableRel G.Adj] {m : ℕ} (c : G.edgeSet → Fin m) :
    StrongOn G Finset.univ c ↔ IsStrongEdgeColouring G c := by
  rw [isStrongEdgeColouring_iff]
  simp [StrongOn]

lemma strongOn_empty [Fintype V] [DecidableRel G.Adj] {m : ℕ} (c : G.edgeSet → Fin m) :
    StrongOn G ∅ c := by
  intro e he; exact (Finset.notMem_empty e he).elim

lemma strongOn_mono [Fintype V] [DecidableRel G.Adj] {m : ℕ} {E₁ E₂ : Finset G.edgeSet}
    (hsub : E₁ ⊆ E₂) {c : G.edgeSet → Fin m} (hc : StrongOn G E₂ c) : StrongOn G E₁ c :=
  fun e he f hf hconf => hc e (hsub he) f (hsub hf) hconf

/-- Helper to construct a member of `G.edgeSet` from an adjacency. -/
def mkEdge {a b : V} (h : G.Adj a b) : G.edgeSet := ⟨s(a, b), h⟩

lemma mkEdge_symm {a b : V} (h : G.Adj a b) : mkEdge G h = mkEdge G h.symm :=
  Subtype.ext Sym2.eq_swap

lemma mem_mkEdge_iff {a b x : V} (h : G.Adj a b) :
    x ∈ (mkEdge G h : Sym2 V) ↔ x = a ∨ x = b := by
  simp [mkEdge]

lemma exists_adj_of_mem_edge {e : G.edgeSet} {x : V} (hx : x ∈ (e : Sym2 V)) :
    ∃ y : V, ∃ h : G.Adj x y, e = mkEdge G h := by
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
  have hadj : G.Adj x y := by
    have h := e.2
    rw [hy] at h
    exact h
  exact ⟨y, hadj, Subtype.ext hy⟩

/-- Incident edges at a vertex `x` as a `Finset G.edgeSet`. -/
noncomputable def incEdges [Fintype V] [DecidableRel G.Adj] (x : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet => x ∈ (e : Sym2 V)

lemma mem_incEdges [Fintype V] [DecidableRel G.Adj] {x : V} {e : G.edgeSet} :
    e ∈ incEdges G x ↔ x ∈ (e : Sym2 V) := by
  simp [incEdges]

lemma card_incEdges [Fintype V] [DecidableRel G.Adj] (x : V) :
    (incEdges G x).card = G.degree x := by
  have hbij : (incEdges G x).card = (G.neighborFinset x).card := by
    refine Finset.card_bij (fun e he =>
      (exists_adj_of_mem_edge G ((mem_incEdges G).mp he)).choose) ?_ ?_ ?_
    · intro e he
      have hspec := (exists_adj_of_mem_edge G ((mem_incEdges G).mp he)).choose_spec
      rw [SimpleGraph.mem_neighborFinset]
      exact hspec.choose
    · intro e₁ he₁ e₂ he₂ heq
      have h1 := (exists_adj_of_mem_edge G ((mem_incEdges G).mp he₁)).choose_spec.choose_spec
      have h2 := (exists_adj_of_mem_edge G ((mem_incEdges G).mp he₂)).choose_spec.choose_spec
      rw [h1, h2]
      exact Subtype.ext (congrArg (fun z => s(x, z)) heq)
    · intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      refine ⟨mkEdge G hy, (mem_incEdges G).mpr (by simp [mkEdge]), ?_⟩
      have hmem : x ∈ (mkEdge G hy : Sym2 V) := by simp [mkEdge]
      have hspec := (exists_adj_of_mem_edge G hmem).choose_spec.choose_spec
      have hsym : s(x, y) = s(x, (exists_adj_of_mem_edge G hmem).choose) :=
        congrArg Subtype.val hspec
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h.symm
      · exact (hy.ne h2.symm).elim
  rw [hbij, SimpleGraph.card_neighborFinset_eq_degree]

/-- Greedy extension of a partial strong edge-colouring by one edge. -/
lemma extend_one [Fintype V] [DecidableRel G.Adj] {m : ℕ}
    {E : Finset G.edgeSet} {c : G.edgeSet → Fin m} (hc : StrongOn G E c)
    (e : G.edgeSet)
    (hcnt : (E.filter (fun f => EdgesConflict G e f)).card < m) :
    ∃ c' : G.edgeSet → Fin m, StrongOn G (insert e E) c' ∧ ∀ f ∈ E, f ≠ e → c' f = c f := by
  classical
  let forb : Finset (Fin m) := (E.filter (fun f => EdgesConflict G e f)).image c
  have hforb : forb.card < m := lt_of_le_of_lt Finset.card_image_le hcnt
  have hne : (Finset.univ \ forb).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ forb := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  obtain ⟨col, hcol⟩ := hne
  rw [Finset.mem_sdiff] at hcol
  by_cases heE : e ∈ E
  · refine ⟨c, ?_, fun _ _ _ => rfl⟩
    rw [Finset.insert_eq_of_mem heE]
    exact hc
  · refine ⟨Function.update c e col, ?_, fun f _ hfe => Function.update_of_ne hfe col c⟩
    intro x hx y hy hconf
    rcases Finset.mem_insert.mp hx with hxe | hxE <;>
    rcases Finset.mem_insert.mp hy with hye | hyE
    · rw [hxe, hye] at hconf
      exact (edgesConflict_irrefl G e hconf).elim
    · rw [hxe]
      have hyne : y ≠ e := fun h => heE (h ▸ hyE)
      rw [Function.update_self, Function.update_of_ne hyne]
      intro heq
      apply hcol.2
      rw [hxe] at hconf
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyE, hconf⟩, heq.symm⟩
    · rw [hye]
      have hxne : x ≠ e := fun h => heE (h ▸ hxE)
      rw [Function.update_of_ne hxne, Function.update_self]
      intro heq
      apply hcol.2
      rw [hye] at hconf
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxE, edgesConflict_symm G hconf⟩, heq⟩
    · have hxe : x ≠ e := fun h => heE (h ▸ hxE)
      have hye : y ≠ e := fun h => heE (h ▸ hyE)
      rw [Function.update_of_ne hxe, Function.update_of_ne hye]
      exact hc x hxE y hyE hconf

/-- Every edge conflicting with `s(a, b)` is incident to `a`, `b`, a neighbour of `a`, or a
neighbour of `b`. -/
lemma conflict_mem_inc_union [Fintype V] [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b)
    {f : G.edgeSet} (hconf : EdgesConflict G (mkEdge G hab) f) :
    ∃ z : V, (z = a ∨ z = b ∨ G.Adj a z ∨ G.Adj b z) ∧ f ∈ incEdges G z := by
  rcases hconf with ⟨_, x, hx, y, hy, hxy⟩
  rw [mem_mkEdge_iff] at hx
  refine ⟨y, ?_, (mem_incEdges G).mpr hy⟩
  rcases hx with rfl | rfl <;> rcases hxy with rfl | hadj
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl hadj))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr hadj))

/-- For any vertex `v` and neighbour `u` of `v`, the number of edges incident to `v` other than
`s(v, u)` is at most `G.degree v - 1`. -/
lemma card_incEdges_erase_le [Fintype V] [DecidableRel G.Adj] {v u : V} (hvu : G.Adj v u) :
    ((incEdges G v).erase (mkEdge G hvu)).card = G.degree v - 1 := by
  classical
  have hmem : mkEdge G hvu ∈ incEdges G v := (mem_incEdges G).mpr (by simp [mkEdge])
  rw [Finset.card_erase_of_mem hmem, card_incEdges]

/-- Bound on the number of edges incident to a vertex `x` or any neighbour of `x` other than `y`,
excluding `s(x, y)`. In a graph of maximum degree `Δ`, this is at most `(Δ - 1) * Δ`. -/
lemma card_side_edges_le [Fintype V] [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) {x y : V} (hxy : G.Adj x y) :
    (open scoped Classical in
      ((incEdges G x).erase (mkEdge G hxy) ∪
        ((G.neighborFinset x).erase y).biUnion (fun w =>
          if hxw : G.Adj x w then (incEdges G w).erase (mkEdge G hxw) else ∅))).card
      ≤ (Δ - 1) * Δ := by
  classical
  have hdegx : G.degree x ≤ Δ := hΔ x
  have hy_mem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy
  have hcard_nb : ((G.neighborFinset x).erase y).card = G.degree x - 1 := by
    rw [Finset.card_erase_of_mem hy_mem, SimpleGraph.card_neighborFinset_eq_degree]
  have h1 : ((incEdges G x).erase (mkEdge G hxy)).card = G.degree x - 1 :=
    card_incEdges_erase_le G hxy
  have h2 : (((G.neighborFinset x).erase y).biUnion (fun w =>
      if hxw : G.Adj x w then (incEdges G w).erase (mkEdge G hxw) else ∅)).card
      ≤ (G.degree x - 1) * (Δ - 1) := by
    calc _ ≤ ∑ w ∈ (G.neighborFinset x).erase y,
              (if hxw : G.Adj x w then (incEdges G w).erase (mkEdge G hxw) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ (G.neighborFinset x).erase y, (Δ - 1) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_of_mem_erase hw)
          rw [dif_pos hxw, mkEdge_symm G hxw, card_incEdges_erase_le G hxw.symm]
          exact Nat.sub_le_sub_right (hΔ w) 1
      _ = (G.degree x - 1) * (Δ - 1) := by simp [hcard_nb]
  calc _ ≤ ((incEdges G x).erase (mkEdge G hxy)).card +
            (((G.neighborFinset x).erase y).biUnion (fun w =>
              if hxw : G.Adj x w then (incEdges G w).erase (mkEdge G hxw) else ∅)).card :=
        Finset.card_union_le _ _
    _ ≤ (G.degree x - 1) + (G.degree x - 1) * (Δ - 1) := by omega
    _ ≤ (Δ - 1) + (Δ - 1) * (Δ - 1) := by
        have hle : G.degree x - 1 ≤ Δ - 1 := by omega
        nlinarith
    _ ≤ (Δ - 1) * Δ := by
        cases Δ with
        | zero => simp
        | succ d => simp; ring_nf; omega

/-- Every edge in a graph of maximum degree at most `Δ` conflicts with at most `2 * (Δ - 1) * Δ`
other edges. -/
lemma card_all_conflicts_le [Fintype V] [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v : V, G.degree v ≤ Δ) (e : G.edgeSet) :
    (open scoped Classical in Finset.univ.filter (fun f => EdgesConflict G e f)).card
      ≤ 2 * (Δ - 1) * Δ := by
  classical
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := hs
    let SA : Finset G.edgeSet :=
      (incEdges G a).erase (mkEdge G hab) ∪
      ((G.neighborFinset a).erase b).biUnion (fun w =>
        if haw : G.Adj a w then (incEdges G w).erase (mkEdge G haw) else ∅)
    let SB : Finset G.edgeSet :=
      (incEdges G b).erase (mkEdge G hab.symm) ∪
      ((G.neighborFinset b).erase a).biUnion (fun w =>
        if hbw : G.Adj b w then (incEdges G w).erase (mkEdge G hbw) else ∅)
    have hsub : Finset.univ.filter (fun f => EdgesConflict G (mkEdge G hab) f) ⊆ SA ∪ SB := by
      intro f hf
      have hconf : EdgesConflict G (mkEdge G hab) f := (Finset.mem_filter.mp hf).2
      have hne : f ≠ mkEdge G hab := hconf.1.symm
      have hne' : f ≠ mkEdge G hab.symm := by rwa [← mkEdge_symm G hab]
      obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hab hconf
      rcases hz with rfl | rfl | haz | hbz
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hfz⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne', hfz⟩))
      · by_cases hzb : z = b
        · subst hzb
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne', hfz⟩))
        · by_cases hfeq : f = mkEdge G haz
          · subst hfeq
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨hne, (mem_incEdges G).mpr (by simp [mkEdge])⟩))
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr
              ⟨hzb, (SimpleGraph.mem_neighborFinset G a z).mpr haz⟩, ?_⟩
            rw [dif_pos haz]
            exact Finset.mem_erase.mpr ⟨hfeq, hfz⟩
      · by_cases hza : z = a
        · subst hza
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne, hfz⟩))
        · by_cases hfeq : f = mkEdge G hbz
          · subst hfeq
            exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨hne', (mem_incEdges G).mpr (by simp [mkEdge])⟩))
          · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr
              ⟨hza, (SimpleGraph.mem_neighborFinset G b z).mpr hbz⟩, ?_⟩
            rw [dif_pos hbz]
            exact Finset.mem_erase.mpr ⟨hfeq, hfz⟩
    have hA : SA.card ≤ (Δ - 1) * Δ := card_side_edges_le G hΔ hab
    have hB : SB.card ≤ (Δ - 1) * Δ := card_side_edges_le G hΔ hab.symm
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le SA SB
    calc (Finset.univ.filter (fun f => EdgesConflict G (mkEdge G hab) f)).card
        ≤ (SA ∪ SB).card := hle
      _ ≤ SA.card + SB.card := hun
      _ ≤ (Δ - 1) * Δ + (Δ - 1) * Δ := Nat.add_le_add hA hB
      _ = 2 * (Δ - 1) * Δ := by ring

/-- Every finite simple graph with maximum degree at most `2` is strongly `5`-edge-colourable. -/
theorem strong_col_deg_le_two [Fintype V] [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ 2) :
    ∃ c : G.edgeSet → Fin 5, IsStrongEdgeColouring G c := by
  classical
  have hmain : ∀ E : Finset G.edgeSet, ∃ c : G.edgeSet → Fin 5, StrongOn G E c := by
    intro E
    induction E using Finset.induction with
    | empty => exact ⟨fun _ => 0, strongOn_empty G _⟩
    | insert e s _ ih =>
      obtain ⟨c, hc⟩ := ih
      have hcnt : (s.filter (fun f => EdgesConflict G e f)).card < 5 := by
        have hsub : s.filter (fun f => EdgesConflict G e f) ⊆
            Finset.univ.filter (fun f => EdgesConflict G e f) :=
          Finset.filter_subset_filter _ (Finset.subset_univ s)
        have hle := Finset.card_le_card hsub
        have h4 := card_all_conflicts_le G hΔ e
        omega
      obtain ⟨c', hc', _⟩ := extend_one G hc e hcnt
      exact ⟨c', hc'⟩
  obtain ⟨c, hc⟩ := hmain Finset.univ
  exact ⟨c, (strongOn_univ_iff G c).mp hc⟩

end Basic

-- ============================================================================
-- Section 2: Connected component reduction and reverse-peeling outside a root H
-- ============================================================================

section ConnectedAndPeeling

open scoped Classical

/-- Reduction of strong `m`-edge-colourability to connected graphs. -/
lemma strong_col_of_connected {m : ℕ} {Δ : ℕ}
    (hconn : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → (∀ w : W, H.degree w ≤ Δ) →
      ∃ c : H.edgeSet → Fin m, IsStrongEdgeColouring H c)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : ∀ v : V, G.degree v ≤ Δ) :
    ∃ c : G.edgeSet → Fin m, IsStrongEdgeColouring G c := by
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ c : (G.induce C.supp).edgeSet → Fin m, IsStrongEdgeColouring (G.induce C.supp) c := by
    intro C
    haveI : Nonempty C.supp := by
      obtain ⟨x, hx⟩ := C.nonempty_supp
      exact ⟨⟨x, hx⟩⟩
    have hconC : (G.induce C.supp).Connected := by
      refine SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ => ?_
      have hreach : G.Reachable x y := by
        have hx' : G.connectedComponentMk x = C := hx
        have hy' : G.connectedComponentMk y = C := hy
        exact SimpleGraph.ConnectedComponent.exact (hx'.trans hy'.symm)
      obtain ⟨p⟩ := hreach
      refine ⟨p.induce C.supp ?_⟩
      intro z hz
      have hxz : G.Reachable x z := ⟨p.takeUntil z hz⟩
      have hmk : G.connectedComponentMk z = G.connectedComponentMk x :=
        SimpleGraph.ConnectedComponent.sound hxz.symm
      exact hmk.trans hx
    have hdegC : ∀ w : C.supp, (G.induce C.supp).degree w ≤ Δ := by
      intro w
      have hsub : ((G.induce C.supp).neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.1 := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu
      calc (G.induce C.supp).degree w
          = ((G.induce C.supp).neighborFinset w).card :=
            (SimpleGraph.card_neighborFinset_eq_degree (G := G.induce C.supp) (v := w)).symm
        _ = (((G.induce C.supp).neighborFinset w).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (G.neighborFinset w.1).card := Finset.card_le_card hsub
        _ = G.degree w.1 := SimpleGraph.card_neighborFinset_eq_degree (G := G) (v := w.1)
        _ ≤ Δ := hΔ w.1
    exact hconn C.supp (G.induce C.supp) hconC hdegC
  choose colC hcolC using hcomp
  let liftEdge : ∀ (e : G.edgeSet),
      ∃ C : G.ConnectedComponent, ∃ e' : (G.induce C.supp).edgeSet,
        Sym2.map Subtype.val (e' : Sym2 C.supp) = (e : Sym2 V) := by
    intro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := hs
      let C := G.connectedComponentMk a
      have ha : a ∈ C.supp := rfl
      have hb : b ∈ C.supp := SimpleGraph.ConnectedComponent.sound hab.reachable.symm
      exact ⟨C, ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab⟩, rfl⟩
  let col : G.edgeSet → Fin m := fun e =>
    colC (liftEdge e).choose (liftEdge e).choose_spec.choose
  refine ⟨col, ?_⟩
  rw [isStrongEdgeColouring_iff]
  intro e f ⟨hne, x, hx, y, hy, hxy⟩ hceq
  have haux : ∀ (Ce Cf : G.ConnectedComponent)
      (e' : (G.induce Ce.supp).edgeSet) (f' : (G.induce Cf.supp).edgeSet),
      Sym2.map Subtype.val (e' : Sym2 Ce.supp) = (e : Sym2 V) →
      Sym2.map Subtype.val (f' : Sym2 Cf.supp) = (f : Sym2 V) →
      colC Ce e' = colC Cf f' → False := by
    intro Ce Cf e' f' he' hf' hcol_eq
    have hx' : ∃ x' : Ce.supp, x' ∈ (e' : Sym2 Ce.supp) ∧ x'.1 = x := by
      rw [← he', Sym2.mem_map] at hx
      exact hx
    obtain ⟨x', hx'mem, hx'val⟩ := hx'
    have hy' : ∃ y' : Cf.supp, y' ∈ (f' : Sym2 Cf.supp) ∧ y'.1 = y := by
      rw [← hf', Sym2.mem_map] at hy
      exact hy
    obtain ⟨y', hy'mem, hy'val⟩ := hy'
    have hCeq : Ce = Cf := by
      have hcx : G.connectedComponentMk x = Ce := by rw [← hx'val]; exact x'.2
      have hcy : G.connectedComponentMk y = Cf := by rw [← hy'val]; exact y'.2
      rw [← hcx, ← hcy]
      rcases hxy with rfl | hadj
      · rfl
      · exact SimpleGraph.ConnectedComponent.sound hadj.reachable
    subst hCeq
    have hne' : e' ≠ f' := by
      intro heq
      apply hne
      apply Subtype.ext
      rw [← he', ← hf', heq]
    have hstr := hcolC Ce e' f' hne' hcol_eq x' hx'mem y' hy'mem
    rcases hxy with hxy_eq | hadj
    · exact hstr.1 (Subtype.ext (hx'val.trans (hxy_eq.trans hy'val.symm)))
    · exact hstr.2 (by change G.Adj x'.1 y'.1; rwa [hx'val, hy'val])
  exact haux (liftEdge e).choose (liftEdge f).choose
    (liftEdge e).choose_spec.choose (liftEdge f).choose_spec.choose
    (liftEdge e).choose_spec.choose_spec (liftEdge f).choose_spec.choose_spec hceq

/-- In a connected graph, any proper nonempty subset `H ⊂ Finset.univ` has an outside vertex
adjacent to a vertex inside `H`. -/
lemma exists_adj_leaving {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {H : Finset V} (hne : H.Nonempty) (hproper : H ≠ Finset.univ) :
    ∃ v : V, v ∉ H ∧ ∃ p ∈ H, G.Adj v p := by
  classical
  have hex_out : ∃ u : V, u ∉ H := by
    by_contra hall
    push_neg at hall
    apply hproper
    ext x
    simp [hall x]
  obtain ⟨u, hu⟩ := hex_out
  obtain ⟨h, hh⟩ := hne
  obtain ⟨w⟩ := hconn h u
  suffices ∀ {a b : V} (p : G.Walk a b), a ∈ H → b ∉ H → ∃ v ∉ H, ∃ q ∈ H, G.Adj v q from
    this w hh hu
  intro a b p ha hb
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ H
    · exact ih hy hb
    · exact ⟨y, hy, x, ha, hxy.symm⟩

/-- Edges of `G` with both endpoints outside `H`. -/
noncomputable def edgesOutside {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : Finset V) : Finset G.edgeSet :=
  open scoped Classical in
  Finset.univ.filter fun e : G.edgeSet => ∀ x ∈ (e : Sym2 V), x ∉ H

lemma mem_edgesOutside {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {H : Finset V} {e : G.edgeSet} :
    e ∈ edgesOutside G H ↔ ∀ x ∈ (e : Sym2 V), x ∉ H := by
  classical simp [edgesOutside]

/-- Key conflict bound for an edge `s(v, a)` when `v` has a neighbour `p` whose incident edges
are excluded from the already-coloured set `E`. In a subcubic graph, `s(v, a)` conflicts with at
most `9` edges of `E`. -/
lemma card_conflicts_with_free_nbr {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hΔ : ∀ x : V, G.degree x ≤ 3) {E : Finset G.edgeSet}
    {v a p : V} (hva : G.Adj v a) (hvp : G.Adj v p) (hpa : p ≠ a)
    (hp_free : ∀ f ∈ E, p ∉ (f : Sym2 V)) :
    (open scoped Classical in E.filter (fun f => EdgesConflict G (mkEdge G hva) f)).card ≤ 9 := by
  classical
  let SA : Finset G.edgeSet :=
    (incEdges G a).erase (mkEdge G hva.symm) ∪
    ((G.neighborFinset a).erase v).biUnion (fun w =>
      if haw : G.Adj a w then (incEdges G w).erase (mkEdge G haw) else ∅)
  let SV : Finset G.edgeSet :=
    (((G.neighborFinset v).erase a).erase p).biUnion (fun w =>
      incEdges G w)
  have hsub : E.filter (fun f => EdgesConflict G (mkEdge G hva) f) ⊆ SA ∪ SV := by
    intro f hf
    obtain ⟨hfE, hconf⟩ := Finset.mem_filter.mp hf
    have hne : f ≠ mkEdge G hva := hconf.1.symm
    have hne' : f ≠ mkEdge G hva.symm := by rwa [← mkEdge_symm G hva]
    obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hva hconf
    rcases hz with hzv | hza | hvz | haz
    · -- f is incident to v, f ≠ s(v, a)
      rw [hzv] at hfz
      obtain ⟨w, hvw, hfeq⟩ := exists_adj_of_mem_edge G ((mem_incEdges G).mp hfz)
      have hwa : w ≠ a := by
        intro h
        subst h
        exact hne hfeq
      have hwp : w ≠ p := by
        intro h
        subst h
        exact hp_free f hfE (by rw [hfeq]; simp [mkEdge])
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
      · exact Finset.mem_erase.mpr ⟨hwp, Finset.mem_erase.mpr
          ⟨hwa, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩⟩
      · exact (mem_incEdges G).mpr (by rw [hfeq]; simp [mkEdge])
    · -- f is incident to a
      rw [hza] at hfz
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne', hfz⟩))
    · -- z is a neighbour of v, f is incident to z
      by_cases hza : z = a
      · rw [hza] at hfz
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne', hfz⟩))
      · by_cases hzp : z = p
        · rw [hzp] at hfz
          exact (hp_free f hfE ((mem_incEdges G).mp hfz)).elim
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, ?_, hfz⟩)
          exact Finset.mem_erase.mpr ⟨hzp, Finset.mem_erase.mpr
            ⟨hza, (SimpleGraph.mem_neighborFinset G v z).mpr hvz⟩⟩
    · -- z is a neighbour of a, f is incident to z
      by_cases hzv : z = v
      · rw [hzv] at hfz
        obtain ⟨w, hvw, hfeq⟩ := exists_adj_of_mem_edge G ((mem_incEdges G).mp hfz)
        have hwa : w ≠ a := fun h => hne (h ▸ hfeq)
        have hwp : w ≠ p := fun h => hp_free f hfE (by rw [hfeq]; simp [mkEdge, h])
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, ?_, ?_⟩)
        · exact Finset.mem_erase.mpr ⟨hwp, Finset.mem_erase.mpr
            ⟨hwa, (SimpleGraph.mem_neighborFinset G v w).mpr hvw⟩⟩
        · exact (mem_incEdges G).mpr (by rw [hfeq]; simp [mkEdge])
      · by_cases hfeq : f = mkEdge G haz
        · subst hfeq
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨hne', (mem_incEdges G).mpr (by simp [mkEdge])⟩))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr
            ⟨hzv, (SimpleGraph.mem_neighborFinset G a z).mpr haz⟩, ?_⟩
          rw [dif_pos haz]
          exact Finset.mem_erase.mpr ⟨hfeq, hfz⟩
  have hSA : SA.card ≤ 6 := by
    have := card_side_edges_le G hΔ hva.symm
    omega
  have hSV : SV.card ≤ 3 := by
    have ha_mem : a ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v a).mpr hva
    have hp_mem : p ∈ (G.neighborFinset v).erase a :=
      Finset.mem_erase.mpr ⟨hpa, (SimpleGraph.mem_neighborFinset G v p).mpr hvp⟩
    have hnb_card : (((G.neighborFinset v).erase a).erase p).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem ha_mem,
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hΔ v
      omega
    calc SV.card ≤ ∑ w ∈ ((G.neighborFinset v).erase a).erase p, (incEdges G w).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ ((G.neighborFinset v).erase a).erase p, 3 := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [card_incEdges]
          exact hΔ w
      _ = (((G.neighborFinset v).erase a).erase p).card * 3 := by simp
      _ ≤ 3 := by omega
  calc (E.filter (fun f => EdgesConflict G (mkEdge G hva) f)).card
      ≤ (SA ∪ SV).card := Finset.card_le_card hsub
    _ ≤ SA.card + SV.card := Finset.card_union_le SA SV
    _ ≤ 9 := by omega

/-- Lemma 1 (Reverse-peeling outside any nonempty root set `H`): in any connected subcubic graph,
all edges with both endpoints outside `H` admit a strong `10`-edge-colouring. -/
theorem color_outside_nonempty {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ x : V, G.degree x ≤ 3)
    (H : Finset V) (hne : H.Nonempty) :
    ∃ c : G.edgeSet → Fin 10, StrongOn G (edgesOutside G H) c := by
  classical
  suffices ∀ n : ℕ, ∀ H : Finset V, H.Nonempty → (Finset.univ \ H).card ≤ n →
      ∃ c : G.edgeSet → Fin 10, StrongOn G (edgesOutside G H) c from
    this (Finset.univ \ H).card H hne le_rfl
  intro n
  induction n with
  | zero =>
    intro H _ hcard
    have hsub : Finset.univ \ H = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hall : ∀ x : V, x ∈ H := fun x => by
      by_contra hx
      have : x ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hsub] at this
      exact Finset.notMem_empty x this
    have hemp : edgesOutside G H = ∅ := by
      ext e
      simp only [mem_edgesOutside, Finset.notMem_empty, iff_false, not_forall, not_not]
      rcases e with ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ a b => exact ⟨a, by simp, hall a⟩
    rw [hemp]
    exact ⟨fun _ => 0, strongOn_empty G _⟩
  | succ k ih =>
    intro H hne hcard
    by_cases hfull : H = Finset.univ
    · have hemp : edgesOutside G H = ∅ := by
        ext e
        simp only [mem_edgesOutside, hfull, Finset.mem_univ, not_true_eq_false,
          Finset.notMem_empty, iff_false]
        intro hall
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with
        | _ a b => exact hall a (by simp)
      rw [hemp]
      exact ⟨fun _ => 0, strongOn_empty G _⟩
    · obtain ⟨v, hvH, p, hpH, hvp⟩ := exists_adj_leaving G hconn hne hfull
      let H' := insert v H
      have hne' : H'.Nonempty := ⟨v, Finset.mem_insert_self v H⟩
      have hcard' : (Finset.univ \ H').card ≤ k := by
        have hv_mem : v ∈ Finset.univ \ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvH⟩
        have heq : Finset.univ \ H' = (Finset.univ \ H).erase v := by
          ext x
          simp only [H', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            not_or, Finset.mem_erase]
        rw [heq, Finset.card_erase_of_mem hv_mem]
        omega
      obtain ⟨c₀, hc₀⟩ := ih H' hne' hcard'
      let diffE : Finset G.edgeSet := edgesOutside G H \ edgesOutside G H'
      have hstep : ∀ S : Finset G.edgeSet, S ⊆ diffE →
          ∃ c : G.edgeSet → Fin 10, StrongOn G (S ∪ edgesOutside G H') c := by
        intro S
        induction S using Finset.induction with
        | empty =>
          intro _
          simpa using ⟨c₀, hc₀⟩
        | insert e s _ ihS =>
          intro hsub
          obtain ⟨c, hc⟩ := ihS ((Finset.subset_insert e s).trans hsub)
          have he_diff : e ∈ diffE := hsub (Finset.mem_insert_self e s)
          have he_outH : e ∈ edgesOutside G H := (Finset.mem_sdiff.mp he_diff).1
          have he_notH' : e ∉ edgesOutside G H' := (Finset.mem_sdiff.mp he_diff).2
          have hv_in_e : v ∈ (e : Sym2 V) := by
            rw [mem_edgesOutside] at he_outH he_notH'
            push_neg at he_notH'
            obtain ⟨x, hxe, hxH'⟩ := he_notH'
            rcases Finset.mem_insert.mp hxH' with rfl | hxH
            · exact hxe
            · exact (he_outH x hxe hxH).elim
          obtain ⟨a, hva, hfeq⟩ := exists_adj_of_mem_edge G hv_in_e
          have haH : a ∉ H := (mem_edgesOutside G).mp he_outH a (by rw [hfeq]; simp [mkEdge])
          have hpa : p ≠ a := fun h => haH (h ▸ hpH)
          have hp_free : ∀ f ∈ s ∪ edgesOutside G H', p ∉ (f : Sym2 V) := by
            intro f hf
            have hfH : f ∈ edgesOutside G H := by
              rcases Finset.mem_union.mp hf with hfs | hf'
              · exact (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_of_mem hfs))).1
              · rw [mem_edgesOutside] at hf' ⊢
                intro x hx hxH
                exact hf' x hx (Finset.mem_insert_of_mem hxH)
            exact fun hpf => (mem_edgesOutside G).mp hfH p hpf hpH
          have hcnt : ((s ∪ edgesOutside G H').filter (fun f => EdgesConflict G e f)).card < 10 := by
            have h9 := card_conflicts_with_free_nbr G hΔ hva hvp hpa hp_free
            have he_eq : mkEdge G hva = e := hfeq.symm
            rw [he_eq] at h9
            omega
          obtain ⟨c', hc', _⟩ := extend_one G hc e hcnt
          exact ⟨c', by simpa only [Finset.insert_union] using hc'⟩
      obtain ⟨c, hc⟩ := hstep diffE le_rfl
      have hunion : diffE ∪ edgesOutside G H' = edgesOutside G H := by
        apply Finset.sdiff_union_of_subset
        intro e he
        rw [mem_edgesOutside] at he ⊢
        intro x hx hxH
        exact he x hx (Finset.mem_insert_of_mem hxH)
      rw [hunion] at hc
      exact ⟨c, hc⟩

/-- Corollary: any connected subcubic graph having a vertex of degree at most `2` is strongly
`10`-edge-colourable. -/
theorem color_subcubic_not_regular {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ x : V, G.degree x ≤ 3)
    {v₀ : V} (hv₀ : G.degree v₀ ≤ 2) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ {v₀} (Finset.singleton_nonempty v₀)
  have hstep : ∀ S : Finset G.edgeSet, S ⊆ incEdges G v₀ →
      ∃ c : G.edgeSet → Fin 10, StrongOn G (S ∪ edgesOutside G {v₀}) c := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      simpa using ⟨c₀, hc₀⟩
    | insert e s _ ih =>
      intro hsub
      obtain ⟨c, hc⟩ := ih ((Finset.subset_insert e s).trans hsub)
      have hv_mem : v₀ ∈ (e : Sym2 V) :=
        (mem_incEdges G).mp (hsub (Finset.mem_insert_self e s))
      obtain ⟨a, hva, hfeq⟩ := exists_adj_of_mem_edge G hv_mem
      have hcnt : ((s ∪ edgesOutside G {v₀}).filter (fun f => EdgesConflict G e f)).card < 10 := by
        -- Every conflict of s(v₀, a) lies in SA (≤ 6) ∪ SV (at most 1 other nbr of v₀, ≤ 3)
        let SA : Finset G.edgeSet :=
          (incEdges G a).erase (mkEdge G hva.symm) ∪
          ((G.neighborFinset a).erase v₀).biUnion (fun w =>
            if haw : G.Adj a w then (incEdges G w).erase (mkEdge G haw) else ∅)
        let SV : Finset G.edgeSet :=
          ((G.neighborFinset v₀).erase a).biUnion (fun w => incEdges G w)
        have hsubC : (s ∪ edgesOutside G {v₀}).filter (fun f => EdgesConflict G e f) ⊆ SA ∪ SV := by
          intro f hf
          have hconf : EdgesConflict G (mkEdge G hva) f := by
            have := (Finset.mem_filter.mp hf).2
            rwa [hfeq] at this
          have hne : f ≠ mkEdge G hva := hconf.1.symm
          have hne' : f ≠ mkEdge G hva.symm := by rwa [← mkEdge_symm G hva]
          obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hva hconf
          rcases hz with hzv | hza | hvz | haz
          · rw [hzv] at hfz
            obtain ⟨w, hvw, hf'⟩ := exists_adj_of_mem_edge G ((mem_incEdges G).mp hfz)
            have hwa : w ≠ a := fun h => hne (h ▸ hf')
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,
              Finset.mem_erase.mpr ⟨hwa, (SimpleGraph.mem_neighborFinset G v₀ w).mpr hvw⟩,
              (mem_incEdges G).mpr (by rw [hf']; simp [mkEdge])⟩)
          · rw [hza] at hfz
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne', hfz⟩))
          · by_cases hza : z = a
            · rw [hza] at hfz
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne', hfz⟩))
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,
                Finset.mem_erase.mpr ⟨hza, (SimpleGraph.mem_neighborFinset G v₀ z).mpr hvz⟩, hfz⟩)
          · by_cases hzv : z = v₀
            · rw [hzv] at hfz
              obtain ⟨w, hvw, hf'⟩ := exists_adj_of_mem_edge G ((mem_incEdges G).mp hfz)
              have hwa : w ≠ a := fun h => hne (h ▸ hf')
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,
                Finset.mem_erase.mpr ⟨hwa, (SimpleGraph.mem_neighborFinset G v₀ w).mpr hvw⟩,
                (mem_incEdges G).mpr (by rw [hf']; simp [mkEdge])⟩)
            · by_cases hf' : f = mkEdge G haz
              · subst hf'
                exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_erase.mpr ⟨hne', (mem_incEdges G).mpr (by simp [mkEdge])⟩))
              · refine Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨z,
                    Finset.mem_erase.mpr ⟨hzv, (SimpleGraph.mem_neighborFinset G a z).mpr haz⟩, ?_⟩))
                rw [dif_pos haz]
                exact Finset.mem_erase.mpr ⟨hf', hfz⟩
        have hSA : SA.card ≤ 6 := by have := card_side_edges_le G hΔ hva.symm; omega
        have hSV : SV.card ≤ 3 := by
          have ha_mem : a ∈ G.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset G v₀ a).mpr hva
          have hnb : ((G.neighborFinset v₀).erase a).card ≤ 1 := by
            rw [Finset.card_erase_of_mem ha_mem, SimpleGraph.card_neighborFinset_eq_degree]
            omega
          calc SV.card ≤ ∑ w ∈ (G.neighborFinset v₀).erase a, (incEdges G w).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _w ∈ (G.neighborFinset v₀).erase a, 3 := by
                refine Finset.sum_le_sum fun w _ => ?_
                rw [card_incEdges]; exact hΔ w
            _ = ((G.neighborFinset v₀).erase a).card * 3 := by simp
            _ ≤ 3 := by omega
        have hle := Finset.card_le_card hsubC
        have hun := Finset.card_union_le SA SV
        omega
      obtain ⟨c', hc', _⟩ := extend_one G hc e hcnt
      exact ⟨c', by simpa only [Finset.insert_union] using hc'⟩
  obtain ⟨c, hc⟩ := hstep (incEdges G v₀) le_rfl
  have huniv : incEdges G v₀ ∪ edgesOutside G {v₀} = Finset.univ := by
    ext e
    simp only [Finset.mem_union, mem_incEdges, mem_edgesOutside, Finset.mem_singleton,
      Finset.mem_univ, iff_true]
    by_cases h : v₀ ∈ (e : Sym2 V)
    · exact Or.inl h
    · exact Or.inr fun x hx hx0 => h (hx0 ▸ hx)
  rw [huniv] at hc
  exact ⟨c, (strongOn_univ_iff G c).mp hc⟩

end ConnectedAndPeeling

-- ============================================================================
-- Section 3: Combinatorial Nullstellensatz engine over ZMod 1009
-- ============================================================================

section CombNull

/-- Prime modulus `P = 1009` for exact divided-difference evaluations. -/
def P : ℕ := 1009

lemma prime_P : Nat.Prime P := by
  unfold P
  norm_num

instance : Fact (Nat.Prime P) := ⟨prime_P⟩

abbrev F := ZMod P

/-- Lagrange weight `1 / ∏_{b ∈ S \ {a}} (a - b)` in `ZMod 1009`. -/
noncomputable def lagWeight (S : Finset F) (a : F) : F :=
  (∏ b ∈ S.erase a, (a - b))⁻¹

/-- 1D divided-difference identity: on any subset `S ⊆ ZMod 1009` of size `d + 1`,
`∑_{a ∈ S} lagWeight S a * a ^ k = δ_{k, d}` for `k ≤ d`. -/
lemma sum_lagWeight_pow {S : Finset F} {d : ℕ} (hcard : S.card = d + 1) {k : ℕ} (hk : k ≤ d) :
    ∑ a ∈ S, lagWeight S a * a ^ k = if k = d then 1 else 0 := by
  classical
  have hinj : Set.InjOn (id : F → F) (S : Set F) := fun _ _ _ _ h => h
  have hdeg : (Polynomial.X ^ k : Polynomial F).degree < (S.card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow, hcard]
    exact_mod_cast (Nat.lt_succ_of_le hk)
  have hinterp : (Polynomial.X ^ k : Polynomial F) =
      Lagrange.interpolate S id (fun a => Polynomial.eval a (Polynomial.X ^ k)) :=
    Lagrange.eq_interpolate hinj hdeg
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff d) hinterp
  rw [Polynomial.coeff_X_pow, Lagrange.interpolate_apply, Polynomial.finset_sum_coeff] at hcoeff
  have hterm : ∀ a ∈ S,
      (Polynomial.C (Polynomial.eval a (Polynomial.X ^ k)) * Lagrange.basis S id a).coeff d
        = lagWeight S a * a ^ k := by
    intro a ha
    rw [Polynomial.coeff_C_mul, Polynomial.eval_pow, Polynomial.eval_X]
    have hnd : (Lagrange.basis S id a).natDegree = d := by
      rw [Lagrange.natDegree_basis hinj ha, hcard]
      omega
    have hlc : (Lagrange.basis S id a).coeff d = lagWeight S a := by
      rw [← hnd, ← Polynomial.leadingCoeff, Lagrange.leadingCoeff_basis hinj ha]
      rfl
    rw [hlc, mul_comm]
  rw [Finset.sum_congr rfl hterm] at hcoeff
  rw [← hcoeff]
  by_cases hkd : k = d
  · subst hkd; simp
  · have hdk : d ≠ k := fun h => hkd h.symm
    simp [hkd, hdk]

/-- Multivariate divided-difference operator on a product grid `∏_i S_i`. -/
noncomputable def divDiff {n : ℕ} (S : Fin n → Finset F) (f : (Fin n → F) → F) : F :=
  ∑ x ∈ Fintype.piFinset S, (∏ i, lagWeight (S i) (x i)) * f x

lemma divDiff_add {n : ℕ} (S : Fin n → Finset F) (f g : (Fin n → F) → F) :
    divDiff S (fun x => f x + g x) = divDiff S f + divDiff S g := by
  simp [divDiff, mul_add, Finset.sum_add_distrib]

lemma divDiff_const_mul {n : ℕ} (S : Fin n → Finset F) (c : F) (f : (Fin n → F) → F) :
    divDiff S (fun x => c * f x) = c * divDiff S f := by
  simp only [divDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma divDiff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (S : Fin n → Finset F) (f : ι → (Fin n → F) → F) :
    divDiff S (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, divDiff S (f j) := by
  simp only [divDiff, Finset.mul_sum]; rw [Finset.sum_comm]

lemma divDiff_monomial {n : ℕ} (S : Fin n → Finset F) (e : Fin n → ℕ) :
    divDiff S (fun x => ∏ i, x i ^ e i) =
      ∏ i, ∑ a ∈ S i, lagWeight (S i) a * a ^ e i := by
  unfold divDiff
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma divDiff_monomial_eq {n : ℕ} {d : Fin n → ℕ} {S : Fin n → Finset F}
    (hS : ∀ i, (S i).card = d i + 1) {e : Fin n → ℕ} (he : ∑ i, e i ≤ ∑ i, d i) :
    divDiff S (fun x => ∏ i, x i ^ e i) = if e = d then 1 else 0 := by
  classical
  rw [divDiff_monomial]
  by_cases hed : e = d
  · subst hed
    rw [if_pos rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [sum_lagWeight_pow (hS i) le_rfl, if_pos rfl]
  · rw [if_neg hed]
    have hex : ∃ i : Fin n, e i < d i := by
      by_contra hall
      push_neg at hall
      have heq : ∀ i : Fin n, e i = d i := by
        have hsum_eq : ∑ i, e i = ∑ i, d i :=
          le_antisymm he (Finset.sum_le_sum fun i _ => hall i)
        intro i
        by_contra hne
        have hlt : d i < e i := lt_of_le_of_ne (hall i) (Ne.symm hne)
        have hstrict : ∑ j, d j < ∑ j, e j :=
          Finset.sum_lt_sum (fun j _ => hall j) ⟨i, Finset.mem_univ i, hlt⟩
        omega
      exact hed (funext heq)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rw [sum_lagWeight_pow (hS i₀) (le_of_lt hi₀), if_neg (ne_of_lt hi₀)]

/-- Inductive characterization of polynomial functions of total degree at most `M`. -/
inductive IsDegLe {n : ℕ} (M : ℕ) : ((Fin n → F) → F) → Prop
  | mono (e : Fin n → ℕ) (h : ∑ i, e i ≤ M) :
      IsDegLe M (fun x => ∏ i, x i ^ e i)
  | cmul (c : F) {f} : IsDegLe M f → IsDegLe M (fun x => c * f x)
  | add {f g} : IsDegLe M f → IsDegLe M g → IsDegLe M (fun x => f x + g x)

lemma divDiff_eq_of_isDegLe {n : ℕ} {d : Fin n → ℕ} {S T : Fin n → Finset F}
    (hS : ∀ i, (S i).card = d i + 1) (hT : ∀ i, (T i).card = d i + 1)
    {f : (Fin n → F) → F} (hf : IsDegLe (∑ i, d i) f) :
    divDiff S f = divDiff T f := by
  induction hf with
  | mono e he =>
    rw [divDiff_monomial_eq hS he, divDiff_monomial_eq hT he]
  | cmul c _ ih =>
    rw [divDiff_const_mul, divDiff_const_mul, ih]
  | add _ _ ih1 ih2 =>
    rw [divDiff_add, divDiff_add, ih1, ih2]

lemma isDegLe_mul {n : ℕ} {M₁ M₂ : ℕ} {f g : (Fin n → F) → F}
    (hf : IsDegLe M₁ f) (hg : IsDegLe M₂ g) :
    IsDegLe (M₁ + M₂) (fun x => f x * g x) := by
  induction hf with
  | mono e₁ he₁ =>
    induction hg with
    | mono e₂ he₂ =>
      have heq : (fun x : Fin n → F => (∏ i, x i ^ e₁ i) * (∏ i, x i ^ e₂ i)) =
          (fun x => ∏ i, x i ^ (e₁ i + e₂ i)) := by
        ext x
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => (pow_add (x i) (e₁ i) (e₂ i)).symm
      rw [heq]
      refine IsDegLe.mono (fun i => e₁ i + e₂ i) ?_
      rw [Finset.sum_add_distrib]
      omega
    | @cmul c g' _ ihg =>
      have heq : (fun x : Fin n → F => (∏ i, x i ^ e₁ i) * (c * g' x)) =
          (fun x => c * ((∏ i, x i ^ e₁ i) * g' x)) := by ext x; ring
      rw [heq]
      exact IsDegLe.cmul c ihg
    | @add g₁ g₂ _ _ ihg1 ihg2 =>
      have heq : (fun x : Fin n → F => (∏ i, x i ^ e₁ i) * (g₁ x + g₂ x)) =
          (fun x => (∏ i, x i ^ e₁ i) * g₁ x + (∏ i, x i ^ e₁ i) * g₂ x) := by ext x; ring
      rw [heq]
      exact IsDegLe.add ihg1 ihg2
  | @cmul c f' _ ihf =>
    have heq : (fun x : Fin n → F => (c * f' x) * g x) = (fun x => c * (f' x * g x)) := by ext x; ring
    rw [heq]
    exact IsDegLe.cmul c ihf
  | @add f₁ f₂ _ _ ihf1 ihf2 =>
    have heq : (fun x : Fin n → F => (f₁ x + f₂ x) * g x) = (fun x => f₁ x * g x + f₂ x * g x) := by
      ext x; ring
    rw [heq]
    exact IsDegLe.add ihf1 ihf2

lemma isDegLe_coord {n : ℕ} (u : Fin n) : IsDegLe 1 (fun x : Fin n → F => x u) := by
  classical
  have heq : (fun x : Fin n → F => x u) =
      (fun x => ∏ i : Fin n, x i ^ (if i = u then 1 else 0)) := by
    ext x
    rw [Finset.prod_eq_single u]
    · simp
    · intro b _ hbu; simp [hbu]
    · intro hu; exact (hu (Finset.mem_univ u)).elim
  rw [heq]
  refine IsDegLe.mono (fun i => if i = u then 1 else 0) ?_
  simp

lemma isDegLe_sub_coord {n : ℕ} (u v : Fin n) : IsDegLe 1 (fun x : Fin n → F => x u - x v) := by
  have heq : (fun x : Fin n → F => x u - x v) = (fun x => x u + (-1 : F) * x v) := by
    ext x; ring
  rw [heq]
  exact IsDegLe.add (isDegLe_coord u) (IsDegLe.cmul (-1) (isDegLe_coord v))

/-- Graph polynomial of a list of directed edges `E`. -/
def graphPoly {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → F) : F :=
  (E.map fun e => x e.1 - x e.2).prod

lemma isDegLe_graphPoly {n : ℕ} (E : List (Fin n × Fin n)) :
    IsDegLe E.length (graphPoly E) := by
  induction E with
  | nil =>
    have heq : graphPoly ([] : List (Fin n × Fin n)) = (fun x => ∏ i : Fin n, x i ^ 0) := by
      ext x; simp [graphPoly]
    rw [heq]
    exact IsDegLe.mono (fun _ => 0) (by simp)
  | cons e rest ih =>
    have heq : graphPoly (e :: rest) = (fun x => (x e.1 - x e.2) * graphPoly rest x) := by
      ext x; simp [graphPoly]
    rw [heq, List.length_cons, Nat.add_comm]
    exact isDegLe_mul (isDegLe_sub_coord e.1 e.2) ih

-- Standard grid T_i = {0, 1, ..., d_i} in ZMod 1009 and fast computable evaluator

/-- Standard grid `{0, ..., d}` inside `ZMod 1009`. -/
def stdGrid (d : ℕ) : Finset F :=
  (Finset.range (d + 1)).image (Nat.cast : ℕ → F)

lemma card_stdGrid {d : ℕ} (hd : d < P) : (stdGrid d).card = d + 1 := by
  rw [stdGrid, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have ha' : a < P := lt_of_le_of_lt (Nat.lt_succ_iff.mp ha) hd
  have hb' : b < P := lt_of_le_of_lt (Nat.lt_succ_iff.mp hb) hd
  have hval := congrArg ZMod.val hab
  rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at hval
  exact hval

/-- Computable signed binomial weight `(-1)^{d - a} * C(d, a) mod P`. -/
def lagWMod (d a : ℕ) : ℕ :=
  let c := Nat.choose d a % P
  if (d - a) % 2 = 0 then c else (P - c) % P

lemma lagWMod_cast {d a : ℕ} :
    (lagWMod d a : F) = (-1 : F) ^ (d - a) * (Nat.choose d a : F) := by
  unfold lagWMod
  split_ifs with h
  · have hev : Even (d - a) := Nat.even_iff.mpr h
    rw [hev.neg_one_pow, one_mul, ZMod.natCast_mod]
  · have hodd : Odd (d - a) := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow, neg_one_mul]
    have hlt : Nat.choose d a % P < P := Nat.mod_lt _ (by decide)
    by_cases h0 : Nat.choose d a % P = 0
    · simp [h0, ← ZMod.natCast_mod]
    · have hle : Nat.choose d a % P ≤ P := le_of_lt hlt
      rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]

/-- Factorial identity on the standard grid `{0, ..., d}`:
`d! * lagWeight (stdGrid d) a = (-1)^(d - a) * C(d, a)` for `a ≤ d < P`. -/
lemma factorial_mul_lagWeight_stdGrid {d a : ℕ} (ha : a ≤ d) (hd : d < P) :
    (d.factorial : F) * lagWeight (stdGrid d) (a : F) = (lagWMod d a : F) := by
  rw [lagWMod_cast, lagWeight]
  have hprod : ∏ b ∈ (stdGrid d).erase (a : F), ((a : F) - b) =
      (-1 : F) ^ (d - a) * (a.factorial : F) * ((d - a).factorial : F) := by
    have hinj : Set.InjOn (Nat.cast : ℕ → F) ((Finset.range (d + 1)).erase a : Set ℕ) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_range] at hx hy
      have hx' : x < P := lt_of_le_of_lt (Nat.lt_succ_iff.mp hx.2) hd
      have hy' : y < P := lt_of_le_of_lt (Nat.lt_succ_iff.mp hy.2) hd
      have hv := congrArg ZMod.val hxy
      rw [ZMod.val_natCast_of_lt hx', ZMod.val_natCast_of_lt hy'] at hv
      exact hv
    have herase : (stdGrid d).erase (a : F) = ((Finset.range (d + 1)).erase a).image (Nat.cast : ℕ → F) := by
      ext y
      simp only [stdGrid, Finset.mem_erase, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hne, b, hb, rfl⟩
        exact ⟨b, ⟨fun h => hne (by rw [h]), hb⟩, rfl⟩
      · rintro ⟨b, ⟨hba, hb⟩, rfl⟩
        refine ⟨?_, b, hb, rfl⟩
        intro heq
        have ha' : a < P := lt_of_le_of_lt ha hd
        have hb' : b < P := lt_of_le_of_lt (Nat.lt_succ_iff.mp hb) hd
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hb', ZMod.val_natCast_of_lt ha'] at hv
        exact hba hv
    rw [herase, Finset.prod_image hinj]
    have hsplit : (Finset.range (d + 1)).erase a =
        Finset.range a ∪ (Finset.Icc (a + 1) d) := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range a) (Finset.Icc (a + 1) d) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rw [Finset.mem_range] at hb1
      rw [Finset.mem_Icc] at hb2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hleft : ∏ b ∈ Finset.range a, ((a : F) - (b : F)) = (a.factorial : F) := by
      have h1 : ∏ b ∈ Finset.range a, ((a : F) - (b : F)) =
          ∏ k ∈ Finset.range a, ((k + 1 : ℕ) : F) := by
        refine Finset.prod_bij (fun b _ => a - 1 - b) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_range] at hb ⊢; omega
        · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_range] at hb₁ hb₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨a - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro b hb; rw [Finset.mem_range] at hb
          have hsub : a - 1 - b + 1 = a - b := by omega
          rw [hsub, Nat.cast_sub (le_of_lt hb)]
      rw [h1]
      clear h1
      generalize a = m
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [Finset.prod_range_succ, ihr, Nat.factorial_succ]
        push_cast; ring
    have hright : ∏ b ∈ Finset.Icc (a + 1) d, ((a : F) - (b : F)) =
        (-1 : F) ^ (d - a) * ((d - a).factorial : F) := by
      have h1 : ∏ b ∈ Finset.Icc (a + 1) d, ((a : F) - (b : F)) =
          ∏ k ∈ Finset.range (d - a), (-((k + 1 : ℕ) : F)) := by
        refine Finset.prod_bij (fun b _ => b - (a + 1)) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega
        · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro b hb; rw [Finset.mem_Icc] at hb
          have hsub : b - (a + 1) + 1 = b - a := by omega
          rw [hsub, Nat.cast_sub (by omega)]
          ring
      rw [h1]
      have h2 : ∏ k ∈ Finset.range (d - a), (-((k + 1 : ℕ) : F)) =
          (-1 : F) ^ (d - a) * ∏ k ∈ Finset.range (d - a), ((k + 1 : ℕ) : F) := by
        have : ∀ k, (-((k + 1 : ℕ) : F)) = (-1 : F) * ((k + 1 : ℕ) : F) := fun k => by ring
        simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [h2]
      congr 1
      generalize d - a = m
      induction m with
      | zero => simp
      | succ r ihr =>
        rw [Finset.prod_range_succ, ihr, Nat.factorial_succ]
        push_cast; ring
    rw [hleft, hright]
    ring
  rw [hprod]
  have hfa : (a.factorial : F) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := (Nat.Prime.dvd_factorial prime_P).mp hdvd
    omega
  have hfda : ((d - a).factorial : F) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hle := (Nat.Prime.dvd_factorial prime_P).mp hdvd
    omega
  have hneg : (-1 : F) ^ (d - a) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden : (-1 : F) ^ (d - a) * (a.factorial : F) * ((d - a).factorial : F) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hneg hfa) hfda
  rw [mul_inv_eq_iff_eq_mul₀ hden]
  have hch : (d.factorial : F) = (Nat.choose d a : F) * (a.factorial : F) * ((d - a).factorial : F) := by
    rw [← Nat.choose_mul_factorial_mul_factorial ha]
    push_cast; ring
  rw [hch]
  have hsq : (-1 : F) ^ (d - a) * (-1 : F) ^ (d - a) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (Nat.choose d a : F) * (a.factorial : F) * ((d - a).factorial : F)
      = ((Nat.choose d a : F) * (a.factorial : F) * ((d - a).factorial : F)) * 1 := (mul_one _).symm
    _ = ((Nat.choose d a : F) * (a.factorial : F) * ((d - a).factorial : F)) *
          ((-1 : F) ^ (d - a) * (-1 : F) ^ (d - a)) := by rw [hsq]
    _ = (-1 : F) ^ (d - a) * (Nat.choose d a : F) *
          ((-1 : F) ^ (d - a) * (a.factorial : F) * ((d - a).factorial : F)) := by ring

-- Fast computable backtracking evaluator for `gridSum` modulo `P = 1009`

/-- Compute `∏_{j ∈ back} (cols[j] - a) mod P`, returning `0` immediately on any equal colour. -/
def stepProd (back : List ℕ) (cols : List ℕ) (a : ℕ) : ℕ :=
  back.foldl (fun p j =>
    let cj := cols.getD j 0
    if cj = a then 0 else (p * ((cj + P - a) % P)) % P) 1

lemma stepProd_cast (back : List ℕ) (cols : List ℕ) (a : ℕ) (ha : a < P) :
    (stepProd back cols a : F) =
      (back.map fun j => ((cols.getD j 0 : F) - (a : F))).prod := by
  unfold stepProd
  have haux : ∀ (L : List ℕ) (init : ℕ),
      ((L.foldl (fun p j =>
        let cj := cols.getD j 0
        if cj = a then 0 else (p * ((cj + P - a) % P)) % P) init : ℕ) : F) =
      (init : F) * (L.map fun j => ((cols.getD j 0 : F) - (a : F))).prod := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons j rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih]
      split_ifs with heq
      · rw [heq]; simp
      · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod,
          Nat.cast_sub (by omega : a ≤ cols.getD j 0 + P), Nat.cast_add, ZMod.natCast_self]
        ring
  have h1 := haux back 1
  simpa using h1

/-- Backtracking sum over `∏_{k < n} {0, ..., d k}` modulo `P`, pruning any `0` edge factor. -/
def gridSumGo (back : ℕ → List ℕ) (d : ℕ → ℕ) :
    ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, prodVal => prodVal % P
  | rem + 1, k, cols, prodVal =>
    (List.range (d k + 1)).foldl (fun acc a =>
      let sp := stepProd (back k) cols a
      if sp = 0 then acc
      else
        let p := (((prodVal * lagWMod (d k) a) % P) * sp) % P
        (acc + gridSumGo back d rem (k + 1) (cols ++ [a]) p) % P) 0

/-- Build `back k` (all `j < k` adjacent to `k`) from a Boolean adjacency matrix. -/
def backList {n : ℕ} (adj : Fin n → Fin n → Bool) (k : ℕ) : List ℕ :=
  if hk : k < n then
    (List.range k).filter fun j =>
      if hj : j < n then adj ⟨j, hj⟩ ⟨k, hk⟩ else false
  else []

/-- Directed edge list `(j, k)` with `j < k` and `adj j k = true`, grouped by `k`. -/
def edgeListOfAdj {n : ℕ} (adj : Fin n → Fin n → Bool) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun k =>
    (List.finRange n).filterMap fun j =>
      if j.1 < k.1 ∧ adj j k = true then some (j, k) else none

lemma list_sum_map_finRange {α : Type*} [AddCommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1
  ext i; simp

lemma list_prod_map_finRange {α : Type*} [CommMonoid α] (n : ℕ) (f : Fin n → α) :
    ((List.finRange n).map f).prod = ∏ i : Fin n, f i := by
  rw [← List.prod_toFinset _ (List.nodup_finRange n)]
  congr 1
  ext i; simp

lemma list_prod_flatMap_eq {α β : Type*} [CommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.prod_append, ih]

lemma list_map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

lemma edgeListOfAdj_length {n : ℕ} (adj : Fin n → Fin n → Bool) :
    (edgeListOfAdj adj).length =
      ((Finset.univ.product Finset.univ).filter
        fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true).card := by
  classical
  have h1 : ∀ k : Fin n,
      ((List.finRange n).filterMap fun j =>
        if j.1 < k.1 ∧ adj j k = true then some (j, k) else none).length =
      (Finset.univ.filter fun j : Fin n => j < k ∧ adj j k = true).card := by
    intro k
    have hmap : ∀ l : List (Fin n),
        (l.filterMap fun j =>
          if j.1 < k.1 ∧ adj j k = true then some (j, k) else none).length =
        (l.filter fun j => decide (j.1 < k.1 ∧ adj j k = true)).length := by
      intro l
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases h : x.1 < k.1 ∧ adj x k = true
        · rw [if_pos h, decide_eq_true h]
          simp only [↓reduceIte, List.length_cons, ih]
        · rw [if_neg h, decide_eq_false h]
          exact ih
    rw [hmap]
    have hnodup : ((List.finRange n).filter fun j => decide (j.1 < k.1 ∧ adj j k = true)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext j
    simp
  rw [edgeListOfAdj, List.length_flatMap]
  simp_rw [h1]
  rw [list_sum_map_finRange]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ k⟩, hp⟩
  · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ heq
    cases heq; rfl
  · intro ⟨j, k⟩ hp
    have hp' := (Finset.mem_filter.mp hp).2
    exact ⟨⟨k, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ k, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp'⟩⟩, rfl⟩

lemma backList_prod_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (k : Fin n)
    (cols : List ℕ) (x : Fin n → F)
    (hcols : ∀ j : Fin n, j.1 < k.1 → (cols.getD j.1 0 : F) = x j) (a : ℕ) (ha : a < P) :
    (stepProd (backList adj k.1) cols a : F) =
      (((List.finRange n).filterMap fun j =>
        if j.1 < k.1 ∧ adj j k = true then some (j, k) else none).map
          fun e => x e.1 - (a : F)).prod := by
  rw [stepProd_cast _ _ _ ha]
  unfold backList
  rw [dif_pos k.2]
  have hlist :
      ((List.range k.1).filter fun j =>
        if hj : j < n then adj ⟨j, hj⟩ k else false).map (fun j => (cols.getD j 0 : F) - (a : F)) =
      (((List.finRange n).filterMap fun j =>
        if j.1 < k.1 ∧ adj j k = true then some (j, k) else none).map fun e => x e.1 - (a : F)) := by
    have hmap : ∀ l : List ℕ, (∀ j ∈ l, j < k.1) →
        (l.filter fun j => if hj : j < n then adj ⟨j, hj⟩ k else false).map
          (fun j => (cols.getD j 0 : F) - (a : F)) =
        (l.filterMap fun j =>
          if hj : j < n then
            if adj ⟨j, hj⟩ k = true then some (x ⟨j, hj⟩ - (a : F)) else none
          else none) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons j js ih =>
        have hjk : j < k.1 := hl j List.mem_cons_self
        have hjn : j < n := lt_trans hjk k.2
        have ih' := ih fun z hz => hl z (List.mem_cons_of_mem j hz)
        simp only [List.filter_cons, List.filterMap_cons, dif_pos hjn]
        by_cases hadj : adj ⟨j, hjn⟩ k = true
        · simp only [hadj, ↓reduceIte, List.map_cons]
          rw [hcols ⟨j, hjn⟩ hjk, ih']
        · simp only [hadj, Bool.false_eq_true, ↓reduceIte]
          exact ih'
    rw [hmap (List.range k.1) (fun j hj => List.mem_range.mp hj)]
    -- Relate List.finRange n filtered by j < k to List.range k.1
    have hfin : (List.finRange n).map Fin.val = List.range n := list_map_val_finRange n
    have hsplit : List.range n = List.range k.1 ++ (List.range (n - k.1)).map (· + k.1) := by
      have haux : ∀ m r : ℕ, m ≤ r → List.range r = List.range m ++ (List.range (r - m)).map (· + m) := by
        intro m r hmr
        have hadd : m + (r - m) = r := Nat.add_sub_of_le hmr
        conv_lhs => rw [← hadd]
        rw [List.range_add]
        congr 1
        refine List.map_congr_left fun t _ => by omega
      exact haux k.1 n (le_of_lt k.2)
    have hfilter_eq :
        (((List.finRange n).filterMap fun j =>
          if j.1 < k.1 ∧ adj j k = true then some (j, k) else none).map fun e => x e.1 - (a : F)) =
        ((List.finRange n).filterMap fun j =>
          if j.1 < k.1 ∧ adj j k = true then some (x j - (a : F)) else none) := by
      have haux : ∀ l : List (Fin n),
          ((l.filterMap fun j =>
            if j.1 < k.1 ∧ adj j k = true then some (j, k) else none).map fun e => x e.1 - (a : F)) =
          (l.filterMap fun j =>
            if j.1 < k.1 ∧ adj j k = true then some (x j - (a : F)) else none) := by
        intro l
        induction l with
        | nil => rfl
        | cons j js ih =>
          simp only [List.filterMap_cons]
          by_cases h : j.1 < k.1 ∧ adj j k = true
          · rw [if_pos h, if_pos h]; simp only [List.map_cons, ih]
          · rw [if_neg h, if_neg h]; exact ih
      exact haux (List.finRange n)
    rw [hfilter_eq]
    have hfin_eq : ∀ l : List (Fin n),
        (l.filterMap fun j => if j.1 < k.1 ∧ adj j k = true then some (x j - (a : F)) else none) =
        ((l.map Fin.val).filterMap fun j =>
          if hj : j < n then
            if j < k.1 ∧ adj ⟨j, hj⟩ k = true then some (x ⟨j, hj⟩ - (a : F)) else none
          else none) := by
      intro l
      induction l with
      | nil => rfl
      | cons j js ih =>
        simp only [List.map_cons, List.filterMap_cons, dif_pos j.2, Fin.eta]
        split_ifs <;> simp [ih]
    rw [hfin_eq, hfin, hsplit, List.filterMap_append]
    have htail : ((List.range (n - k.1)).map (· + k.1)).filterMap (fun j =>
        if hj : j < n then
          if j < k.1 ∧ adj ⟨j, hj⟩ k = true then some (x ⟨j, hj⟩ - (a : F)) else none
        else none) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro j hj
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj
      have hnot : ¬ (r + k.1 < k.1) := by omega
      split_ifs with h1 h2
      · exact (hnot h2.1).elim
      · rfl
      · rfl
    rw [htail, List.append_nil]
    have hhead : ∀ l : List ℕ, (∀ j ∈ l, j < k.1) →
        l.filterMap (fun j =>
          if hj : j < n then
            if adj ⟨j, hj⟩ k = true then some (x ⟨j, hj⟩ - (a : F)) else none
          else none) =
        l.filterMap (fun j =>
          if hj : j < n then
            if j < k.1 ∧ adj ⟨j, hj⟩ k = true then some (x ⟨j, hj⟩ - (a : F)) else none
          else none) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons j js ih =>
        have hjk : j < k.1 := hl j List.mem_cons_self
        have ih' := ih fun z hz => hl z (List.mem_cons_of_mem j hz)
        simp only [List.filterMap_cons, hjk, true_and]
        split_ifs <;> simp [ih']
    exact hhead (List.range k.1) (fun j hj => List.mem_range.mp hj)
  rw [hlist]

/-- Main bridge: `(gridSumGo (backList adj) dFn n 0 [] 1 : F)` equals
`(∏ i, (d i)!) * divDiff (fun i => stdGrid (d i)) (graphPoly (edgeListOfAdj adj))`. -/
lemma gridSumGo_eq_divDiff {n : ℕ} (adj : Fin n → Fin n → Bool) (d : Fin n → ℕ)
    (hd : ∀ i, d i < P) :
    (gridSumGo (backList adj) (fun k => if hk : k < n then d ⟨k, hk⟩ else 0) n 0 [] 1 : F) =
      (∏ i : Fin n, ((d i).factorial : F)) *
        divDiff (fun i => stdGrid (d i)) (graphPoly (edgeListOfAdj adj)) := by
  classical
  let dFn : ℕ → ℕ := fun k => if hk : k < n then d ⟨k, hk⟩ else 0
  let edgeRow (k : Fin n) (x : Fin n → F) : F :=
    (((List.finRange n).filterMap fun j =>
      if j.1 < k.1 ∧ adj j k = true then some (j, k) else none).map
        fun e => x e.1 - x e.2).prod
  have hgraphPoly : ∀ x : Fin n → F,
      graphPoly (edgeListOfAdj adj) x = ∏ k : Fin n, edgeRow k x := by
    intro x
    rw [graphPoly, edgeListOfAdj, List.map_flatMap, list_prod_flatMap_eq]
    exact list_prod_map_finRange n (fun k => edgeRow k x)
  -- Prove by induction on `rem` that `gridSumGo` computes the remaining product sum
  have hind : ∀ (rem k : ℕ) (hk : k + rem = n) (cols : List ℕ) (hlen : cols.length = k)
      (prodVal : ℕ),
      (gridSumGo (backList adj) dFn rem k cols prodVal : F) =
        (prodVal : F) *
          ∑ tail : (r : Fin rem) → Fin (d ⟨k + r.1, by omega⟩ + 1),
            ∏ r : Fin rem,
              (lagWMod (d ⟨k + r.1, by omega⟩) (tail r).1 : F) *
                edgeRow ⟨k + r.1, by omega⟩ (fun j =>
                  if hj : j.1 < k then (cols.getD j.1 0 : F)
                  else ((tail ⟨j.1 - k, by omega⟩).1 : F)) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk cols hlen prodVal
      simp [gridSumGo, ZMod.natCast_mod]
    | succ r ih =>
      intro k hk cols hlen prodVal
      have hkn : k < n := by omega
      have hdFn_k : dFn k = d ⟨k, hkn⟩ := dif_pos hkn
      simp only [gridSumGo, hdFn_k]
      -- Evaluate the foldl over `List.range (d ⟨k, hkn⟩ + 1)`
      have hfold : ∀ (L : List ℕ) (acc0 : ℕ),
          (((L.foldl (fun acc a =>
            let sp := stepProd (backList adj k) cols a
            if sp = 0 then acc
            else
              let p := (((prodVal * lagWMod (d ⟨k, hkn⟩) a) % P) * sp) % P
              (acc + gridSumGo (backList adj) dFn r (k + 1) (cols ++ [a]) p) % P) acc0) : ℕ) : F) =
          (acc0 : F) + (L.map fun a =>
            let sp := stepProd (backList adj k) cols a
            let p := (((prodVal * lagWMod (d ⟨k, hkn⟩) a) % P) * sp) % P
            if sp = 0 then (0 : F)
            else (gridSumGo (backList adj) dFn r (k + 1) (cols ++ [a]) p : F)).sum := by
        intro L
        induction L with
        | nil => intro acc0; simp
        | cons a as ihL =>
          intro acc0
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [ihL]
          split_ifs with hsp
          · ring
          · rw [ZMod.natCast_mod, Nat.cast_add]; ring
      rw [hfold (List.range (d ⟨k, hkn⟩ + 1)) 0, Nat.cast_zero, zero_add]
      -- Simplify each term in the list sum
      have hterm : ∀ a ∈ List.range (d ⟨k, hkn⟩ + 1),
          (let sp := stepProd (backList adj k) cols a
           let p := (((prodVal * lagWMod (d ⟨k, hkn⟩) a) % P) * sp) % P
           if sp = 0 then (0 : F)
           else (gridSumGo (backList adj) dFn r (k + 1) (cols ++ [a]) p : F)) =
          (prodVal : F) * (lagWMod (d ⟨k, hkn⟩) a : F) *
            (stepProd (backList adj k) cols a : F) *
            ∑ tail' : (r' : Fin r) → Fin (d ⟨k + 1 + r'.1, by omega⟩ + 1),
              ∏ r' : Fin r,
                (lagWMod (d ⟨k + 1 + r'.1, by omega⟩) (tail' r').1 : F) *
                  edgeRow ⟨k + 1 + r'.1, by omega⟩ (fun j =>
                    if hj : j.1 < k + 1 then ((cols ++ [a]).getD j.1 0 : F)
                    else ((tail' ⟨j.1 - (k + 1), by omega⟩).1 : F)) := by
        intro a _
        dsimp only
        by_cases hsp : stepProd (backList adj k) cols a = 0
        · rw [if_pos hsp, hsp, Nat.cast_zero, mul_zero, zero_mul]
        · rw [if_neg hsp, ih (k + 1) (by omega) (cols ++ [a]) (by simp [hlen])]
          rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul]
      rw [List.map_congr_left hterm]
      -- Convert List.range sum to Fin (d ⟨k, hkn⟩ + 1) sum
      have hrange : ∀ (m : ℕ) (g : ℕ → F),
          ((List.range m).map g).sum = ∑ a : Fin m, g a.1 := by
        intro m g
        rw [← list_map_val_finRange m, List.map_map]
        exact list_sum_map_finRange m (fun a => g a.1)
      rw [hrange]
      -- Combine sum over `a : Fin (d k + 1)` and `tail'` into sum over `tail : Fin (r + 1) → ...`
      rw [Finset.mul_sum]
      -- Equivalence between `Fin (d k + 1) × (Fin r → ...)` and `Fin (r + 1) → ...`
      let eSplit :
          ((a : Fin (d ⟨k, hkn⟩ + 1)) × ((r' : Fin r) → Fin (d ⟨k + 1 + r'.1, by omega⟩ + 1))) ≃
          ((i : Fin (r + 1)) → Fin (d ⟨k + i.1, by omega⟩ + 1)) :=
        { toFun := fun p i =>
            match i with
            | ⟨0, _⟩ => p.1
            | ⟨r' + 1, hr'⟩ =>
              Fin.cast (congrArg (fun j => d j + 1) (Fin.ext (by dsimp; omega))) (p.2 ⟨r', by omega⟩)
          invFun := fun tail =>
            ⟨tail ⟨0, Nat.zero_lt_succ r⟩, fun r' =>
              Fin.cast (congrArg (fun j => d j + 1) (Fin.ext (by dsimp; omega))) (tail ⟨r'.1 + 1, Nat.succ_lt_succ r'.2⟩)⟩
          left_inv := by
            rintro ⟨a, t⟩
            ext
            · rfl
            · apply heq_of_eq
              funext r'
              simp
          right_inv := by
            intro tail
            funext ⟨i, hi⟩
            cases i with
            | zero => rfl
            | succ r' => simp }
      have hreidx :
          (∑ tail : (i : Fin (r + 1)) → Fin (d ⟨k + i.1, by omega⟩ + 1),
            (prodVal : F) * ∏ i : Fin (r + 1),
              (lagWMod (d ⟨k + i.1, by omega⟩) (tail i).1 : F) *
                edgeRow ⟨k + i.1, by omega⟩ (fun j =>
                  if hj : j.1 < k then (cols.getD j.1 0 : F)
                  else ((tail ⟨j.1 - k, by omega⟩).1 : F))) =
          ∑ p : (a : Fin (d ⟨k, hkn⟩ + 1)) × ((r' : Fin r) → Fin (d ⟨k + 1 + r'.1, by omega⟩ + 1)),
            (prodVal : F) * ∏ i : Fin (r + 1),
              (lagWMod (d ⟨k + i.1, by omega⟩) (eSplit p i).1 : F) *
                edgeRow ⟨k + i.1, by omega⟩ (fun j =>
                  if hj : j.1 < k then (cols.getD j.1 0 : F)
                  else ((eSplit p ⟨j.1 - k, by omega⟩).1 : F)) :=
        (Fintype.sum_equiv eSplit _ _ (fun _ => rfl)).symm
      rw [hreidx, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail' _ => ?_
      rw [Fin.prod_univ_succ]
      have ha_lt : a.1 < P := lt_of_le_of_lt (Nat.lt_succ_iff.mp a.2) (hd ⟨k, hkn⟩)
      let xFull : Fin n → F := fun j =>
        if hj : j.1 < k then (cols.getD j.1 0 : F)
        else ((eSplit ⟨a, tail'⟩ ⟨j.1 - k, by omega⟩).1 : F)
      have hstep0 : (stepProd (backList adj k) cols a.1 : F) = edgeRow ⟨k, hkn⟩ xFull := by
        have hbr := backList_prod_eq adj ⟨k, hkn⟩ cols xFull
          (fun j hj => by simp [xFull, hj]) a.1 ha_lt
        rw [hbr]
        unfold edgeRow
        congr 1
        refine List.map_congr_left fun e he => ?_
        have he2 : e.2 = ⟨k, hkn⟩ := by
          rw [List.mem_filterMap] at he
          obtain ⟨j, _, hj⟩ := he
          split_ifs at hj with h
          · cases hj; rfl
        rw [he2]
        have he0 : ∀ (i : Fin (r + 1)), i.1 = 0 → (eSplit ⟨a, tail'⟩ i).1 = a.1 := by
          rintro ⟨i, hi⟩ hi0; subst hi0; rfl
        have hxk : xFull ⟨k, hkn⟩ = (a.1 : F) := by
          simp only [xFull, lt_irrefl, ↓reduceDIte]
          rw [he0 _ (Nat.sub_self k)]
        rw [hxk]
      rw [hstep0]
      have h0_eq : (eSplit ⟨a, tail'⟩ 0).1 = a.1 := rfl
      have htail_eq : ∀ r' : Fin r,
          (eSplit ⟨a, tail'⟩ r'.succ).1 = (tail' r').1 := by
        intro r'
        simp only [eSplit, Equiv.coe_fn_mk, Fin.succ]
        exact Fin.val_cast _ _
      have hrow_eq : ∀ r' : Fin r,
          edgeRow ⟨k + 1 + r'.1, by omega⟩ (fun j =>
            if hj : j.1 < k + 1 then ((cols ++ [a.1]).getD j.1 0 : F)
            else ((tail' ⟨j.1 - (k + 1), by omega⟩).1 : F)) =
          edgeRow ⟨k + r'.succ.1, by omega⟩ xFull := by
        intro r'
        have hk_eq : (⟨k + 1 + r'.1, by omega⟩ : Fin n) = ⟨k + r'.succ.1, by omega⟩ := by
          ext; simp [Fin.succ]; omega
        rw [hk_eq]
        unfold edgeRow
        congr 1
        refine List.map_congr_left fun e _ => ?_
        have hpt : ∀ j : Fin n,
            (if hj : j.1 < k + 1 then ((cols ++ [a.1]).getD j.1 0 : F)
             else ((tail' ⟨j.1 - (k + 1), by omega⟩).1 : F)) = xFull j := by
          intro j
          by_cases hjk : j.1 < k
          · have hjk1 : j.1 < k + 1 := by omega
            simp only [hjk1, ↓reduceDIte, xFull, hjk]
            have hget : (cols ++ [a.1]).getD j.1 0 = cols.getD j.1 0 := by
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by omega : j.1 < cols.length)]
            rw [hget]
          · by_cases hjeq : j.1 = k
            · have hjk1 : j.1 < k + 1 := by omega
              have hget : (cols ++ [a.1]).getD j.1 0 = a.1 := by
                rw [hjeq]
                simp only [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl,
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
              have he0' : ∀ (i : Fin (r + 1)), i.1 = 0 → (eSplit ⟨a, tail'⟩ i).1 = a.1 := by
                rintro ⟨i, hi⟩ hi0; subst hi0; rfl
              simp only [hjk1, ↓reduceDIte, hget, xFull, hjk]
              rw [he0' _ (by dsimp; omega)]
            · have hnot : ¬ (j.1 < k + 1) := by omega
              simp only [hnot, ↓reduceDIte, xFull, hjk]
              have hval : (eSplit ⟨a, tail'⟩ ⟨j.1 - k, by omega⟩).1 =
                  (tail' ⟨j.1 - (k + 1), by omega⟩).1 := by
                have hfin : (⟨j.1 - k, by omega⟩ : Fin (r + 1)) =
                    (⟨j.1 - (k + 1), by omega⟩ : Fin r).succ := by ext; simp [Fin.succ]; omega
                rw [hfin]
                exact htail_eq ⟨j.1 - (k + 1), by omega⟩
              rw [hval]
        dsimp only
        rw [hpt e.1, hpt e.2]
      have hprod_eq :
          ∏ r' : Fin r,
            (lagWMod (d ⟨k + 1 + r'.1, by omega⟩) (tail' r').1 : F) *
              edgeRow ⟨k + 1 + r'.1, by omega⟩ (fun j =>
                if hj : j.1 < k + 1 then ((cols ++ [a.1]).getD j.1 0 : F)
                else ((tail' ⟨j.1 - (k + 1), by omega⟩).1 : F)) =
          ∏ r' : Fin r,
            (lagWMod (d ⟨k + r'.succ.1, by omega⟩) (eSplit ⟨a, tail'⟩ r'.succ).1 : F) *
              edgeRow ⟨k + r'.succ.1, by omega⟩ xFull := by
        refine Finset.prod_congr rfl fun r' _ => ?_
        have hk_eq : (⟨k + 1 + r'.1, by omega⟩ : Fin n) = ⟨k + r'.succ.1, by omega⟩ := by
          ext; simp [Fin.succ]; omega
        have hd_eq : d ⟨k + 1 + r'.1, by omega⟩ = d ⟨k + r'.succ.1, by omega⟩ :=
          congrArg d hk_eq
        rw [hrow_eq r', htail_eq r']
        exact congrArg (fun m => (lagWMod m (tail' r').1 : F) * _) hd_eq
      rw [hprod_eq]
      have hk0 : (⟨k + (0 : Fin (r + 1)).1, by omega⟩ : Fin n) = ⟨k, hkn⟩ := by ext; simp
      simp only [hk0, h0_eq]
      ring
  -- Specialize `hind` to `rem = n, k = 0, cols = [], prodVal = 1`
  have h0 := hind n 0 (Nat.zero_add n) [] rfl 1
  simp only [Nat.cast_one, one_mul, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.eta] at h0
  rw [h0]
  -- Now equate the sum over `tail : (i : Fin n) → Fin (d i + 1)` with `∏ d_i! * divDiff`
  unfold divDiff
  rw [Finset.mul_sum]
  -- Bijection between `(i : Fin n) → Fin (d i + 1)` and `Fintype.piFinset (fun i => stdGrid (d i))`
  let φ : ((r : Fin n) → Fin (d ⟨0 + r.1, by omega⟩ + 1)) → (Fin n → F) := fun t i => ((t i).1 : F)
  have hzero_add : ∀ i : Fin n, (⟨0 + i.1, by omega⟩ : Fin n) = i := fun i => by ext; simp
  have hd_zero : ∀ i : Fin n, d ⟨0 + i.1, by omega⟩ = d i := fun i => congrArg d (hzero_add i)
  have hφ_mem : ∀ t, φ t ∈ Fintype.piFinset (fun i => stdGrid (d i)) := by
    intro t
    rw [Fintype.mem_piFinset]
    intro i
    refine Finset.mem_image.mpr ⟨(t i).1, Finset.mem_range.mpr ?_, rfl⟩
    have h2 : (t i).1 < d ⟨0 + i.1, by omega⟩ + 1 := (t i).2
    have hdi := hd_zero i
    omega
  have hφ_inj : Function.Injective φ := by
    intro t₁ t₂ h
    funext i
    have hi := congrFun h i
    have hdi := hd_zero i
    have h1 : (t₁ i).1 < P := by
      have hlt := (t₁ i).2; have := hd i; omega
    have h2 : (t₂ i).1 < P := by
      have hlt := (t₂ i).2; have := hd i; omega
    have hv := congrArg ZMod.val hi
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact Fin.ext hv
  have hφ_surj : ∀ x ∈ Fintype.piFinset (fun i => stdGrid (d i)), ∃ t, φ t = x := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hpick : ∀ i : Fin n, ∃ a : Fin (d ⟨0 + i.1, by omega⟩ + 1), (a.1 : F) = x i := by
      intro i
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp (hx i)
      have hlt : a < d i + 1 := Finset.mem_range.mp ha
      have hdi := hd_zero i
      exact ⟨⟨a, by omega⟩, hax⟩
    choose t ht using hpick
    exact ⟨t, funext ht⟩
  refine Finset.sum_bij (fun t _ => φ t) (fun t _ => hφ_mem t)
    (fun t₁ _ t₂ _ h => hφ_inj h) (fun x hx => let ⟨t, ht⟩ := hφ_surj x hx; ⟨t, Finset.mem_univ t, ht⟩) ?_
  intro t _
  have hprod_split :
      (∏ i : Fin n, (lagWMod (d ⟨0 + i.1, by omega⟩) (t i).1 : F) *
          edgeRow ⟨0 + i.1, by omega⟩ (fun j => ((t j).1 : F))) =
      (∏ i : Fin n, (lagWMod (d i) (t i).1 : F)) *
        (∏ i : Fin n, edgeRow i (φ t)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      exact congrArg (fun m => (lagWMod m (t i).1 : F)) (hd_zero i)
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi := hzero_add i
      exact congrArg (fun k => edgeRow k (φ t)) hi
  rw [hprod_split, ← hgraphPoly (φ t), ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hle : (t i).1 ≤ d i := by
    have h2 := (t i).2; have hdi := hd_zero i; omega
  exact (factorial_mul_lagWeight_stdGrid hle (hd i)).symm

/-- Master Combinatorial Nullstellensatz list-colouring theorem for `Fin 10`. -/
theorem list_color_of_gridSum
    {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hadj_irrefl : ∀ i, adj i i = false)
    (hadj_symm : ∀ i j, adj i j = adj j i)
    (d : Fin n → ℕ)
    (hd_lt : ∀ i, d i < 10)
    (hdeg_sum : (∑ i : Fin n, d i) =
      ((Finset.univ.product Finset.univ).filter
        fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true).card)
    (hnonzero : gridSumGo (backList adj) (fun k => if hk : k < n then d ⟨k, hk⟩ else 0) n 0 [] 1 ≠ 0)
    (L : Fin n → Finset (Fin 10))
    (hL : ∀ i, d i < (L i).card) :
    ∃ col : Fin n → Fin 10, (∀ i, col i ∈ L i) ∧ (∀ i j, adj i j = true → col i ≠ col j) := by
  classical
  have hd_P : ∀ i, d i < P := fun i => lt_trans (hd_lt i) (by unfold P; omega)
  have hsub : ∀ i : Fin n, ∃ S₀ : Finset (Fin 10), S₀ ⊆ L i ∧ S₀.card = d i + 1 := by
    intro i
    exact Finset.exists_subset_card_eq (Nat.succ_le_of_lt (hL i))
  choose S₀ hS₀_sub hS₀_card using hsub
  let castF : Fin 10 → F := fun c => (c.1 : F)
  have hcast_inj : Function.Injective castF := by
    intro a b hab
    have ha : a.1 < P := lt_trans a.2 (by unfold P; omega)
    have hb : b.1 < P := lt_trans b.2 (by unfold P; omega)
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
    exact Fin.ext hv
  let S : Fin n → Finset F := fun i => (S₀ i).image castF
  have hS_card : ∀ i, (S i).card = d i + 1 := fun i => by
    rw [Finset.card_image_of_injective _ hcast_inj, hS₀_card i]
  have hT_card : ∀ i, (stdGrid (d i)).card = d i + 1 := fun i => card_stdGrid (hd_P i)
  have hgs_lt : gridSumGo (backList adj) (fun k => if hk : k < n then d ⟨k, hk⟩ else 0) n 0 [] 1 < P := by
    cases n with
    | zero => simp [gridSumGo]; unfold P; omega
    | succ m =>
      simp only [gridSumGo]
      have hfold_lt : ∀ (L : List ℕ) (acc0 : ℕ), acc0 < P →
          L.foldl (fun acc a =>
            let sp := stepProd (backList adj 0) [] a
            if sp = 0 then acc
            else
              let p := (((1 * lagWMod (if hk : 0 < m + 1 then d ⟨0, hk⟩ else 0) a) % P) * sp) % P
              (acc + gridSumGo (backList adj) (fun k => if hk : k < m + 1 then d ⟨k, hk⟩ else 0)
                m 1 [a] p) % P) acc0 < P := by
        intro L
        induction L with
        | nil => intro acc0 h; exact h
        | cons a as ihL =>
          intro acc0 hacc
          simp only [List.foldl_cons]
          apply ihL
          by_cases hsp : stepProd (backList adj 0) [] a = 0
          · simp [hsp, hacc]
          · simp only [hsp, ↓reduceIte]
            exact Nat.mod_lt _ (by unfold P; omega)
      exact hfold_lt _ 0 (by unfold P; omega)
  have hgs_ne : (gridSumGo (backList adj) (fun k => if hk : k < n then d ⟨k, hk⟩ else 0) n 0 [] 1 : F) ≠ 0 := by
    intro h0
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hgs_lt, ZMod.val_zero] at hv
    exact hnonzero hv
  rw [gridSumGo_eq_divDiff adj d hd_P] at hgs_ne
  have hdivT_ne : divDiff (fun i => stdGrid (d i)) (graphPoly (edgeListOfAdj adj)) ≠ 0 :=
    fun h => hgs_ne (by rw [h, mul_zero])
  have hlen : (edgeListOfAdj adj).length = ∑ i : Fin n, d i := by
    rw [edgeListOfAdj_length, hdeg_sum]
  have hdeg : IsDegLe (∑ i : Fin n, d i) (graphPoly (edgeListOfAdj adj)) := by
    rw [← hlen]
    exact isDegLe_graphPoly (edgeListOfAdj adj)
  have hdivS_ne : divDiff S (graphPoly (edgeListOfAdj adj)) ≠ 0 := by
    rw [divDiff_eq_of_isDegLe hS_card hT_card hdeg]
    exact hdivT_ne
  have hex : ∃ x ∈ Fintype.piFinset S, graphPoly (edgeListOfAdj adj) x ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hdivS_ne
    unfold divDiff
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hall x hx, mul_zero]
  obtain ⟨x, hx_mem, hx_ne⟩ := hex
  rw [Fintype.mem_piFinset] at hx_mem
  have hpick : ∀ i : Fin n, ∃ c : Fin 10, c ∈ S₀ i ∧ castF c = x i := fun i =>
    Finset.mem_image.mp (hx_mem i)
  choose col hcol_S hcol_eq using hpick
  refine ⟨col, fun i => hS₀_sub i (hcol_S i), ?_⟩
  intro i j hadj hceq
  have hij : i ≠ j := by
    intro heq
    subst heq
    rw [hadj_irrefl i] at hadj
    exact Bool.false_ne_true hadj
  have hmem_pair : ∀ a b : Fin n, a.1 < b.1 → adj a b = true → (a, b) ∈ edgeListOfAdj adj := by
    intro a b hab h
    rw [edgeListOfAdj, List.mem_flatMap]
    refine ⟨b, List.mem_finRange b, List.mem_filterMap.mpr ⟨a, List.mem_finRange a, ?_⟩⟩
    simp [hab, h]
  have hzero : ∀ a b : Fin n, (a, b) ∈ edgeListOfAdj adj → x a = x b →
      graphPoly (edgeListOfAdj adj) x = 0 := by
    intro a b hmem hxe
    rw [graphPoly]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨(a, b), hmem, by simp [hxe]⟩
  have hxe : x i = x j := by rw [← hcol_eq i, ← hcol_eq j, hceq]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hx_ne (hzero i j (hmem_pair i j hlt hadj) hxe)
  · have hadj' : adj j i = true := by rw [hadj_symm]; exact hadj
    exact hx_ne (hzero j i (hmem_pair j i hgt hadj') hxe.symm)

/-- Computable certificate checker for a permuted adjacency matrix, degree vector, and caps. -/
def checkCNCert {n : ℕ} (adj : Fin n → Fin n → Bool) (caps : Fin n → ℕ)
    (ord ordInv : Fin n → Fin n) (dOrd : Fin n → ℕ) : Bool :=
  let bijOk := (List.finRange n).all fun i =>
    (ordInv (ord i) == i) && (ord (ordInv i) == i)
  let adjOk := (List.finRange n).all fun i =>
    !(adj i i) && ((List.finRange n).all fun j => adj i j == adj j i)
  let adjP : Fin n → Fin n → Bool := fun i j => adj (ord i) (ord j)
  let capOk := (List.finRange n).all fun i => decide (dOrd i < 10) && decide (dOrd i ≤ caps (ord i))
  let sumD := ((List.finRange n).map dOrd).sum
  let edgeCnt := ((List.finRange n).map fun k =>
    ((List.finRange n).filter fun j => decide (j.1 < k.1) && adjP j k).length).sum
  let nzOk := decide (gridSumGo (backList adjP)
    (fun k => if hk : k < n then dOrd ⟨k, hk⟩ else 0) n 0 [] 1 ≠ 0)
  bijOk && adjOk && capOk && (sumD == edgeCnt) && nzOk

/-- Soundness of `checkCNCert`: if `checkCNCert adj caps ord ordInv dOrd = true`, then any list
assignment `L` with `∀ i, caps i < (L i).card` admits a proper `adj`-colouring from `L`. -/
theorem list_color_of_checkCNCert {n : ℕ} (adj : Fin n → Fin n → Bool) (caps : Fin n → ℕ)
    (ord ordInv : Fin n → Fin n) (dOrd : Fin n → ℕ)
    (hcert : checkCNCert adj caps ord ordInv dOrd = true)
    (L : Fin n → Finset (Fin 10))
    (hL : ∀ i, caps i < (L i).card) :
    ∃ col : Fin n → Fin 10, (∀ i, col i ∈ L i) ∧ (∀ i j, adj i j = true → col i ≠ col j) := by
  classical
  unfold checkCNCert at hcert
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨hbij, hadj⟩, hcap⟩, hsum⟩, hnz⟩
  let adjP : Fin n → Fin n → Bool := fun i j => adj (ord i) (ord j)
  have hadjP_irrefl : ∀ i, adjP i i = false := fun i => (hadj (ord i)).1
  have hadjP_symm : ∀ i j, adjP i j = adjP j i := fun i j => (hadj (ord i)).2 (ord j)
  have hd_lt : ∀ i, dOrd i < 10 := fun i => (hcap i).1
  have hsum_eq : (∑ i : Fin n, dOrd i) =
      ((Finset.univ.product Finset.univ).filter
        fun p : Fin n × Fin n => p.1 < p.2 ∧ adjP p.1 p.2 = true).card := by
    have h1 : (∑ i : Fin n, dOrd i) = ((List.finRange n).map dOrd).sum :=
      (list_sum_map_finRange n dOrd).symm
    have h2 : ((Finset.univ.product Finset.univ).filter
        fun p : Fin n × Fin n => p.1 < p.2 ∧ adjP p.1 p.2 = true).card =
        ((List.finRange n).map fun k =>
          ((List.finRange n).filter fun j => decide (j.1 < k.1) && adjP j k).length).sum := by
      rw [← edgeListOfAdj_length adjP, edgeListOfAdj, List.length_flatMap]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      have haux : ∀ l : List (Fin n),
          (l.filterMap fun j =>
            if j.1 < k.1 ∧ adjP j k = true then some (j, k) else none).length =
          (l.filter fun j => decide (j.1 < k.1) && adjP j k).length := by
        intro l
        induction l with
        | nil => rfl
        | cons j js ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases h : j.1 < k.1 ∧ adjP j k = true
          · have hb : (decide (j.1 < k.1) && adjP j k) = true := by simp [h.1, h.2]
            rw [if_pos h, hb]
            simp only [↓reduceIte, List.length_cons, ih]
          · have hb : (decide (j.1 < k.1) && adjP j k) = false := by
              cases hb1 : decide (j.1 < k.1) <;> cases hb2 : adjP j k <;> simp_all
            rw [if_neg h, hb]
            exact ih
      exact haux (List.finRange n)
    rw [h1, h2]
    exact hsum
  have hLP : ∀ i, dOrd i < (L (ord i)).card := fun i =>
    lt_of_le_of_lt (hcap i).2 (hL (ord i))
  obtain ⟨colP, hcolP_mem, hcolP_adj⟩ :=
    list_color_of_gridSum adjP hadjP_irrefl hadjP_symm dOrd hd_lt hsum_eq hnz (fun i => L (ord i)) hLP
  refine ⟨fun i => colP (ordInv i), ?_, ?_⟩
  · intro i
    have := hcolP_mem (ordInv i)
    rwa [(hbij i).2] at this
  · intro i j hij
    apply hcolP_adj (ordInv i) (ordInv j)
    change adj (ord (ordInv i)) (ord (ordInv j)) = true
    rw [(hbij i).2, (hbij j).2]
    exact hij

/-- Bridge from a Combinatorial Nullstellensatz certificate to a full strong `10`-edge-colouring
extending a partial colouring `c₀` on `E_out`. -/
theorem extend_by_cn_cert {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {E_out : Finset G.edgeSet} {c₀ : G.edgeSet → Fin 10} (hc₀ : StrongOn G E_out c₀)
    {n : ℕ} (es : Fin n → G.edgeSet)
    (hes_cov : ∀ e : G.edgeSet, e ∈ E_out ∨ ∃ i : Fin n, e = es i)
    (hes_disj : ∀ i : Fin n, es i ∉ E_out)
    (adj : Fin n → Fin n → Bool) (caps : Fin n → ℕ)
    (ord ordInv : Fin n → Fin n) (dOrd : Fin n → ℕ)
    (hcert : checkCNCert adj caps ord ordInv dOrd = true)
    (hconf : ∀ i j : Fin n, EdgesConflict G (es i) (es j) → adj i j = true)
    (hforb : ∀ i : Fin n,
      (open scoped Classical in E_out.filter (fun f => EdgesConflict G (es i) f)).card + caps i < 10) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  classical
  let L : Fin n → Finset (Fin 10) := fun i =>
    Finset.univ \ ((E_out.filter (fun f => EdgesConflict G (es i) f)).image c₀)
  have hL : ∀ i, caps i < (L i).card := by
    intro i
    have hsub : ((E_out.filter (fun f => EdgesConflict G (es i) f)).image c₀) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub]
    have himg : ((E_out.filter (fun f => EdgesConflict G (es i) f)).image c₀).card ≤
        (E_out.filter (fun f => EdgesConflict G (es i) f)).card := Finset.card_image_le
    have h10 : (Finset.univ : Finset (Fin 10)).card = 10 := by simp
    have hf := hforb i
    omega
  obtain ⟨col, hcol_mem, hcol_adj⟩ :=
    list_color_of_checkCNCert adj caps ord ordInv dOrd hcert L hL
  let c : G.edgeSet → Fin 10 := fun e =>
    if h : ∃ i : Fin n, e = es i then col h.choose else c₀ e
  refine ⟨c, ?_⟩
  rw [isStrongEdgeColouring_iff]
  intro e f hconf_ef
  by_cases he : ∃ i : Fin n, e = es i <;> by_cases hf : ∃ j : Fin n, f = es j
  · simp only [c, dif_pos he, dif_pos hf]
    have he_eq : e = es he.choose := he.choose_spec
    have hf_eq : f = es hf.choose := hf.choose_spec
    rw [he_eq, hf_eq] at hconf_ef
    exact hcol_adj he.choose hf.choose (hconf he.choose hf.choose hconf_ef)
  · simp only [c, dif_pos he, dif_neg hf]
    have hf_out : f ∈ E_out := (hes_cov f).resolve_right hf
    have he_eq : e = es he.choose := he.choose_spec
    rw [he_eq] at hconf_ef
    have hmem := hcol_mem he.choose
    rw [Finset.mem_sdiff] at hmem
    intro hceq
    apply hmem.2
    exact Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨hf_out, hconf_ef⟩, hceq.symm⟩
  · simp only [c, dif_neg he, dif_pos hf]
    have he_out : e ∈ E_out := (hes_cov e).resolve_right he
    have hf_eq : f = es hf.choose := hf.choose_spec
    rw [hf_eq] at hconf_ef
    have hmem := hcol_mem hf.choose
    rw [Finset.mem_sdiff] at hmem
    intro hceq
    apply hmem.2
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he_out, edgesConflict_symm G hconf_ef⟩, hceq⟩
  · simp only [c, dif_neg he, dif_neg hf]
    have he_out : e ∈ E_out := (hes_cov e).resolve_right he
    have hf_out : f ∈ E_out := (hes_cov f).resolve_right hf
    exact hc₀ e he_out f hf_out hconf_ef

end CombNull

-- ============================================================================
-- Section 3B: Alon-Tarsi Theorem from `divDiff_monomial_eq` + C_g^+ (g ≥ 7)
-- ============================================================================

section AlonTarsi

/-- Outdegree of vertex `v` in a directed arc list `arcs`. -/
def outDeg {n : ℕ} (arcs : List (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (arcs.filter fun e => e.1 == v).length

/-- Indegree of vertex `v` in a directed arc list `arcs`. -/
def inDeg {n : ℕ} (arcs : List (Fin n × Fin n)) (v : Fin n) : ℕ :=
  (arcs.filter fun e => e.2 == v).length

/-- Sub-arc list selected by a Boolean indicator `b : Fin arcs.length → Bool`. -/
def subArcs {n : ℕ} (arcs : List (Fin n × Fin n)) (b : Fin arcs.length → Bool) :
    List (Fin n × Fin n) :=
  ((List.finRange arcs.length).filter fun k => b k).map fun k => arcs[k.1]'k.2

/-- Exact integer Eulerian difference `EE(arcs) - EO(arcs) = ∑_{H Eulerian} (-1)^|H|`. -/
def eulerianDiff {n : ℕ} (arcs : List (Fin n × Fin n)) : ℤ :=
  ∑ b : Fin arcs.length → Bool,
    let H := subArcs arcs b
    if (∀ v : Fin n, inDeg H v = outDeg H v) then (-1 : ℤ) ^ H.length else 0

/-- Expansion of `graphPoly arcs x` as a sum over all subgraphs `b : Fin arcs.length → Bool`. -/
lemma graphPoly_eq_sum_subgraphs {n : ℕ} (arcs : List (Fin n × Fin n)) (x : Fin n → F) :
    graphPoly arcs x =
      ∑ b : Fin arcs.length → Bool,
        ((-1 : F) ^ (subArcs arcs b).length) *
          ∏ v : Fin n, x v ^ (outDeg (subArcs arcs (fun k => !b k)) v + inDeg (subArcs arcs b) v) := by
  classical
  -- First express `graphPoly arcs x = ∏ k : Fin arcs.length, (x (arcs[k]).1 - x (arcs[k]).2)`
  have hprod : graphPoly arcs x =
      ∏ k : Fin arcs.length, (x (arcs[k.1]'k.2).1 + (-1 : F) * x (arcs[k.1]'k.2).2) := by
    unfold graphPoly
    have h1 : ∀ (l : List (Fin n × Fin n)),
        (l.map fun e => x e.1 - x e.2).prod =
        ∏ k : Fin l.length, (x (l[k.1]'k.2).1 + (-1 : F) * x (l[k.1]'k.2).2) := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        rw [List.map_cons, List.prod_cons, ih]
        have hsucc : (∏ k : Fin (e :: es).length,
            (x ((e :: es)[k.1]'k.2).1 + (-1 : F) * x ((e :: es)[k.1]'k.2).2)) =
            (x e.1 + (-1 : F) * x e.2) *
              ∏ k : Fin es.length, (x (es[k.1]'k.2).1 + (-1 : F) * x (es[k.1]'k.2).2) :=
          Fin.prod_univ_succ (fun k : Fin (es.length + 1) =>
            x ((e :: es)[k.1]'k.2).1 + (-1 : F) * x ((e :: es)[k.1]'k.2).2)
        rw [hsucc]; ring
    exact h1 arcs
  rw [hprod]
  -- Expand `∏ k, (a k + c k)` over `b : Fin arcs.length → Bool`
  have hexp : ∀ (m : ℕ) (f g : Fin m → F),
      (∏ k : Fin m, (f k + g k)) =
        ∑ b : Fin m → Bool, ∏ k : Fin m, if b k then g k else f k := by
    intro m f g
    have h1 : (∏ k : Fin m, (f k + g k)) =
        ∏ k : Fin m, ∑ c : Bool, if c then g k else f k := by
      refine Finset.prod_congr rfl fun k _ => ?_
      simp [add_comm]
    rw [h1, Fintype.prod_sum]
  rw [hexp]
  refine Finset.sum_congr rfl fun b _ => ?_
  -- Count factors for each `k`
  have hterm :
      (∏ k : Fin arcs.length, if b k then (-1 : F) * x (arcs[k.1]'k.2).2 else x (arcs[k.1]'k.2).1) =
      (∏ k : Fin arcs.length, if b k then (-1 : F) else 1) *
        (∏ k : Fin arcs.length, if b k then x (arcs[k.1]'k.2).2 else x (arcs[k.1]'k.2).1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => by cases b k <;> simp
  rw [hterm]
  congr 1
  · -- Sign factor `(-1) ^ (subArcs arcs b).length`
    have hlen : (subArcs arcs b).length = (Finset.univ.filter fun k : Fin arcs.length => b k = true).card := by
      rw [subArcs, List.length_map]
      have hnodup : ((List.finRange arcs.length).filter fun k => b k).Nodup :=
        (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1; ext k; simp
    rw [hlen, ← Finset.prod_const, ← Finset.prod_filter]
  · -- Monomial product `∏ v, x v ^ (out(!b) + in(b))`
    have hpow : ∀ v : Fin n,
        outDeg (subArcs arcs (fun k => !b k)) v + inDeg (subArcs arcs b) v =
        (Finset.univ.filter fun k : Fin arcs.length =>
          (if b k then (arcs[k.1]'k.2).2 else (arcs[k.1]'k.2).1) = v).card := by
      intro v
      have hout : outDeg (subArcs arcs (fun k => !b k)) v =
          (Finset.univ.filter fun k : Fin arcs.length => b k = false ∧ (arcs[k.1]'k.2).1 = v).card := by
        rw [outDeg, subArcs, List.filter_map, List.length_map]
        have hnodup : (((List.finRange arcs.length).filter fun k => !b k).filter
            ((fun e : Fin n × Fin n => e.1 == v) ∘ fun k => arcs[k.1]'k.2)).Nodup :=
          ((List.nodup_finRange _).filter _).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1; ext k; simp [Bool.not_eq_true', and_comm]
      have hin : inDeg (subArcs arcs b) v =
          (Finset.univ.filter fun k : Fin arcs.length => b k = true ∧ (arcs[k.1]'k.2).2 = v).card := by
        rw [inDeg, subArcs, List.filter_map, List.length_map]
        have hnodup : (((List.finRange arcs.length).filter fun k => b k).filter
            ((fun e : Fin n × Fin n => e.2 == v) ∘ fun k => arcs[k.1]'k.2)).Nodup :=
          ((List.nodup_finRange _).filter _).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        congr 1; ext k; simp [and_comm]
      rw [hout, hin, ← Finset.card_union_of_disjoint]
      · congr 1; ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases b k <;> simp
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        rw [hk1.1] at hk2; exact Bool.false_ne_true hk2.1
    simp_rw [hpow]
    have hif : ∀ k : Fin arcs.length,
        (if b k then x (arcs[k.1]'k.2).2 else x (arcs[k.1]'k.2).1) =
        x (if b k then (arcs[k.1]'k.2).2 else (arcs[k.1]'k.2).1) := fun k => by cases b k <;> rfl
    simp_rw [hif]
    have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin arcs.length)))
      (t := (Finset.univ : Finset (Fin n)))
      (g := fun k : Fin arcs.length => if b k then (arcs[k.1]'k.2).2 else (arcs[k.1]'k.2).1)
      (f := fun k : Fin arcs.length => x (if b k then (arcs[k.1]'k.2).2 else (arcs[k.1]'k.2).1))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have heq : ∀ k ∈ Finset.univ.filter (fun k : Fin arcs.length =>
        (if b k then (arcs[k.1]'k.2).2 else (arcs[k.1]'k.2).1) = v),
        x (if b k then (arcs[k.1]'k.2).2 else (arcs[k.1]'k.2).1) = x v := by
      intro k hk; rw [(Finset.mem_filter.mp hk).2]
    rw [Finset.prod_congr rfl heq, Finset.prod_const]

/-- Outdegree partition identity: `outDeg (subArcs arcs (!b)) v + outDeg (subArcs arcs b) v = outDeg arcs v`. -/
lemma outDeg_compl_add {n : ℕ} (arcs : List (Fin n × Fin n)) (b : Fin arcs.length → Bool) (v : Fin n) :
    outDeg (subArcs arcs (fun k => !b k)) v + outDeg (subArcs arcs b) v = outDeg arcs v := by
  classical
  have h1 : outDeg (subArcs arcs (fun k => !b k)) v =
      (Finset.univ.filter fun k : Fin arcs.length => b k = false ∧ (arcs[k.1]'k.2).1 = v).card := by
    rw [outDeg, subArcs, List.filter_map, List.length_map]
    have hnodup : (((List.finRange arcs.length).filter fun k => !b k).filter
        ((fun e : Fin n × Fin n => e.1 == v) ∘ fun k => arcs[k.1]'k.2)).Nodup :=
      ((List.nodup_finRange _).filter _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext k; simp [Bool.not_eq_true', and_comm]
  have h2 : outDeg (subArcs arcs b) v =
      (Finset.univ.filter fun k : Fin arcs.length => b k = true ∧ (arcs[k.1]'k.2).1 = v).card := by
    rw [outDeg, subArcs, List.filter_map, List.length_map]
    have hnodup : (((List.finRange arcs.length).filter fun k => b k).filter
        ((fun e : Fin n × Fin n => e.1 == v) ∘ fun k => arcs[k.1]'k.2)).Nodup :=
      ((List.nodup_finRange _).filter _).filter _
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext k; simp [and_comm]
  have h3 : outDeg arcs v =
      (Finset.univ.filter fun k : Fin arcs.length => (arcs[k.1]'k.2).1 = v).card := by
    rw [outDeg]
    have hbij : (arcs.filter fun e => e.1 == v).length =
        ((List.finRange arcs.length).filter ((fun e : Fin n × Fin n => e.1 == v) ∘ fun k => arcs[k.1]'k.2)).length := by
      have hmap : arcs = (List.finRange arcs.length).map (fun k => arcs[k.1]'k.2) := by
        apply List.ext_getElem <;> simp
      conv_lhs => rw [hmap]
      rw [List.filter_map, List.length_map]
    rw [hbij, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext k; simp
  rw [h1, h2, h3, ← Finset.card_union_of_disjoint]
  · congr 1; ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases b k <;> simp
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    rw [hk1.1] at hk2; exact Bool.false_ne_true hk2.1

lemma sum_outDeg {n : ℕ} (arcs : List (Fin n × Fin n)) :
    ∑ v : Fin n, outDeg arcs v = arcs.length := by
  classical
  have h1 : ∀ v : Fin n, outDeg arcs v =
      (Finset.univ.filter fun k : Fin arcs.length => (arcs[k.1]'k.2).1 = v).card := by
    intro v
    rw [outDeg]
    have hmap : arcs = (List.finRange arcs.length).map (fun k => arcs[k.1]'k.2) := by
      apply List.ext_getElem <;> simp
    conv_lhs => rw [hmap]
    rw [List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext k; simp
  simp_rw [h1]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun k : Fin arcs.length => (arcs[k.1]'k.2).1)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp

lemma sum_inDeg {n : ℕ} (arcs : List (Fin n × Fin n)) :
    ∑ v : Fin n, inDeg arcs v = arcs.length := by
  classical
  have h1 : ∀ v : Fin n, inDeg arcs v =
      (Finset.univ.filter fun k : Fin arcs.length => (arcs[k.1]'k.2).2 = v).card := by
    intro v
    rw [inDeg]
    have hmap : arcs = (List.finRange arcs.length).map (fun k => arcs[k.1]'k.2) := by
      apply List.ext_getElem <;> simp
    conv_lhs => rw [hmap]
    rw [List.filter_map, List.length_map]
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext k; simp
  simp_rw [h1]
  rw [← Finset.card_eq_sum_card_fiberwise (f := fun k : Fin arcs.length => (arcs[k.1]'k.2).2)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  simp

/-- **Alon–Tarsi Theorem** over `ZMod 1009`: if `(eulerianDiff arcs : ZMod 1009) ≠ 0`, then any
list assignment `L : Fin n → Finset (Fin 10)` with `outDeg arcs i < (L i).card` admits a proper
colouring avoiding all arcs in `arcs`. -/
theorem list_color_of_alon_tarsi {n : ℕ} (arcs : List (Fin n × Fin n))
    (hdiff : (eulerianDiff arcs : F) ≠ 0)
    (L : Fin n → Finset (Fin 10))
    (hL : ∀ i : Fin n, outDeg arcs i < (L i).card) :
    ∃ col : Fin n → Fin 10, (∀ i, col i ∈ L i) ∧ (∀ e ∈ arcs, col e.1 ≠ col e.2) := by
  classical
  have hsub : ∀ i : Fin n, ∃ S₀ : Finset (Fin 10), S₀ ⊆ L i ∧ S₀.card = outDeg arcs i + 1 :=
    fun i => Finset.exists_subset_card_eq (Nat.succ_le_of_lt (hL i))
  choose S₀ hS₀_sub hS₀_card using hsub
  let castF : Fin 10 → F := fun c => (c.1 : F)
  have hcast_inj : Function.Injective castF := by
    intro a b hab
    have ha : a.1 < P := lt_trans a.2 (by unfold P; omega)
    have hb : b.1 < P := lt_trans b.2 (by unfold P; omega)
    have hv := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
    exact Fin.ext hv
  let S : Fin n → Finset F := fun i => (S₀ i).image castF
  have hS_card : ∀ i, (S i).card = outDeg arcs i + 1 := fun i => by
    rw [Finset.card_image_of_injective _ hcast_inj, hS₀_card i]
  -- Compute `divDiff S (graphPoly arcs) = (eulerianDiff arcs : F)`
  have hdiv_eq : divDiff S (graphPoly arcs) = (eulerianDiff arcs : F) := by
    have heq_fn : graphPoly arcs = fun x =>
        ∑ b : Fin arcs.length → Bool,
          ((-1 : F) ^ (subArcs arcs b).length) *
            ∏ v : Fin n, x v ^ (outDeg (subArcs arcs (fun k => !b k)) v + inDeg (subArcs arcs b) v) :=
      funext (graphPoly_eq_sum_subgraphs arcs)
    rw [heq_fn, divDiff_sum]
    unfold eulerianDiff
    push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [divDiff_const_mul]
    have hsum_le : ∑ v : Fin n, (outDeg (subArcs arcs (fun k => !b k)) v + inDeg (subArcs arcs b) v) ≤
        ∑ v : Fin n, outDeg arcs v := by
      rw [Finset.sum_add_distrib, sum_outDeg, sum_inDeg, sum_outDeg]
      have hlen_sum : (subArcs arcs (fun k => !b k)).length + (subArcs arcs b).length = arcs.length := by
        have h1 : (subArcs arcs (fun k => !b k)).length =
            (Finset.univ.filter fun k : Fin arcs.length => b k = false).card := by
          rw [subArcs, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          congr 1; ext k; simp [Bool.not_eq_true']
        have h2 : (subArcs arcs b).length =
            (Finset.univ.filter fun k : Fin arcs.length => b k = true).card := by
          rw [subArcs, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
          congr 1; ext k; simp
        rw [h1, h2, ← Finset.card_union_of_disjoint]
        · have huniv : (Finset.univ.filter fun k : Fin arcs.length => b k = false) ∪
              (Finset.univ.filter fun k : Fin arcs.length => b k = true) = Finset.univ := by
            ext k; simp
          rw [huniv]; simp
        · rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
          rw [hk1] at hk2; exact Bool.false_ne_true hk2
      omega
    rw [divDiff_monomial_eq hS_card hsum_le]
    have hiff : (fun v => outDeg (subArcs arcs (fun k => !b k)) v + inDeg (subArcs arcs b) v) =
        outDeg arcs ↔ ∀ v : Fin n, inDeg (subArcs arcs b) v = outDeg (subArcs arcs b) v := by
      constructor
      · intro heq v
        have hv := congrFun heq v
        have hpart := outDeg_compl_add arcs b v
        omega
      · intro hall
        funext v
        have hpart := outDeg_compl_add arcs b v
        have := hall v
        omega
    by_cases heul : ∀ v : Fin n, inDeg (subArcs arcs b) v = outDeg (subArcs arcs b) v
    · rw [if_pos (hiff.mpr heul), if_pos heul, mul_one]
    · rw [if_neg (fun h => heul (hiff.mp h)), if_neg heul, mul_zero]
  have hdiv_ne : divDiff S (graphPoly arcs) ≠ 0 := by rw [hdiv_eq]; exact hdiff
  have hex : ∃ x ∈ Fintype.piFinset S, graphPoly arcs x ≠ 0 := by
    by_contra hall; push Not at hall
    apply hdiv_ne
    unfold divDiff
    refine Finset.sum_eq_zero fun x hx => by rw [hall x hx, mul_zero]
  obtain ⟨x, hx_mem, hx_ne⟩ := hex
  rw [Fintype.mem_piFinset] at hx_mem
  have hpick : ∀ i : Fin n, ∃ c : Fin 10, c ∈ S₀ i ∧ castF c = x i :=
    fun i => Finset.mem_image.mp (hx_mem i)
  choose col hcol_S hcol_eq using hpick
  refine ⟨col, fun i => hS₀_sub i (hcol_S i), ?_⟩
  intro e he hceq
  apply hx_ne
  rw [graphPoly]
  apply List.prod_eq_zero
  exact List.mem_map.mpr ⟨e, he, by rw [← hcol_eq e.1, ← hcol_eq e.2, hceq, sub_self]⟩

-- ============================================================================
-- Section 3C: C_g^+ (g ≥ 7) via 120-state sparse transfer matrix & period-6
-- ============================================================================

def encS (d0 d1 d2 d3 : ℕ) : ℕ := d0 * 24 + d1 * 6 + d2 * 2 + d3
def decS (s : ℕ) : ℕ × ℕ × ℕ × ℕ := (s / 24, (s / 6) % 4, (s / 2) % 3, s % 2)

lemma decS_encS {d0 d1 d2 d3 : ℕ} (h0 : d0 < 5) (h1 : d1 < 4) (h2 : d2 < 3) (h3 : d3 < 2) :
    decS (encS d0 d1 d2 d3) = (d0, d1, d2, d3) := by
  unfold decS encS
  refine Prod.ext (by omega) (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega)))

lemma encS_lt {d0 d1 d2 d3 : ℕ} (h0 : d0 < 5) (h1 : d1 < 4) (h2 : d2 < 3) (h3 : d3 < 2) :
    encS d0 d1 d2 d3 < 120 := by
  unfold encS; omega

lemma encS_decS {s : ℕ} (hs : s < 120) :
    let t := decS s; encS t.1 t.2.1 t.2.2.1 t.2.2.2 = s := by
  unfold decS encS; dsimp; omega

def insertSparse (k : ℕ) (v : ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: rest =>
    if k == k' then
      let nv := v' + v
      if nv == 0 then rest else (k', nv) :: rest
    else if k < k' then
      if v == 0 then (k', v') :: rest else (k, v) :: (k', v') :: rest
    else (k', v') :: insertSparse k v rest

def addSparse (l1 l2 : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l2.foldl (fun acc p => insertSparse p.1 p.2 acc) l1

def negSparse (l : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  l.map fun p => (p.1, -p.2)

def getSparse (l : List (ℕ × ℤ)) (k : ℕ) : ℤ :=
  l.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) 0

def subTuples : List ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [] => [(0, 0, 0, 0, 0)]
  | [1] => [(0,0,0,0,0), (1,1,0,0,0)]
  | [1, 2] => [(0,0,0,0,0), (1,1,0,0,0), (1,0,1,0,0), (2,1,1,0,0)]
  | [1, 2, 3] =>
      [(0,0,0,0,0), (1,1,0,0,0), (1,0,1,0,0), (1,0,0,1,0),
       (2,1,1,0,0), (2,1,0,1,0), (2,0,1,1,0), (3,1,1,1,0)]
  | [1, 2, 3, 4] =>
      [(0,0,0,0,0), (1,1,0,0,0), (1,0,1,0,0), (1,0,0,1,0), (1,0,0,0,1),
       (2,1,1,0,0), (2,1,0,1,0), (2,1,0,0,1), (2,0,1,1,0), (2,0,1,0,1), (2,0,0,1,1),
       (3,1,1,1,0), (3,1,1,0,1), (3,1,0,1,1), (3,0,1,1,1), (4,1,1,1,1)]
  | _ => []

def stepSparse (steps : List ℕ) (ex : ℤ) (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  let subs := subTuples steps
  v.foldl (fun acc p =>
    let (d0, d1, d2, d3) := decS p.1
    let need : ℤ := (d0 : ℤ) + ex
    if need < 0 then acc
    else
      let needN := need.toNat
      subs.foldl (fun acc2 t =>
        let (len, i1, i2, i3, i4) := t
        if len == needN then
          let e0 := d1 + i1; let e1 := d2 + i2; let e2 := d3 + i3; let e3 := i4
          let nv := if len % 2 == 0 then p.2 else -p.2
          insertSparse (encS e0 e1 e2 e3) nv acc2
        else acc2) acc) []

def stepPairSparse (v : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  stepSparse [1, 2, 3, 4] 0 (stepSparse [1, 2, 3] 0 v)

def iterPairS : ℕ → List (ℕ × ℤ) → List (ℕ × ℤ)
  | 0, v => v
  | k + 1, v => iterPairS k (stepPairSparse v)

def wrapInfo (fl : Bool) (k : ℕ) : Bool × ℕ × ℕ :=
  match k with
  | 0 => (false, 0, 0) | 1 => (false, 0, 1) | 2 => (false, 1, 0) | 3 => (fl, 1, 1)
  | 4 => (false, 2, 0) | 5 => (!fl, 2, 1)   | 6 => (false, 2, 2) | _ => (true, 2, 3)

def bitOn (m k : ℕ) : Bool := (m / (2 ^ k)) % 2 == 1

def maskSign (m : ℕ) : ℤ :=
  if (((List.range 8).filter fun k => bitOn m k).length) % 2 == 0 then 1 else -1

def startEx (fl : Bool) (m p : ℕ) : ℤ :=
  (List.range 8).foldl (fun acc k =>
    if bitOn m k then
      let (isFl, _, vp) := wrapInfo fl k
      if vp == p then (if isFl then acc - 1 else acc + 1) else acc
    else acc) 0

def endEx (fl : Bool) (m u : ℕ) : ℤ :=
  (List.range 8).foldl (fun acc k =>
    if bitOn m k then
      let (isFl, up, _) := wrapInfo fl k
      if up == u then (if isFl then acc + 1 else acc - 1) else acc
    else acc) 0

def vStartMaskS (fl : Bool) (m : ℕ) : List (ℕ × ℤ) :=
  let v0 := [(0, maskSign m)]
  let v1 := stepSparse [1, 2, 3] (startEx fl m 0) v0
  let v2 := stepSparse [1, 2, 3, 4] (startEx fl m 1) v1
  let v3 := stepSparse [1, 2, 3] (startEx fl m 2) v2
  stepSparse [1, 2, 3, 4] (startEx fl m 3) v3

def applyEndS (e0 e1 e2 : ℤ) (v : List (ℕ × ℤ)) : ℤ :=
  let v1 := stepSparse [1, 2, 3] 0 v
  let v2 := stepSparse [1, 2] e0 v1
  let v3 := stepSparse [1] e1 v2
  let v4 := stepSparse [] e2 v3
  getSparse v4 0

def insertGroup (ek : ℤ × ℤ × ℤ) (v : List (ℕ × ℤ)) :
    List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) → List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ))
  | [] => if v.isEmpty then [] else [(ek, v)]
  | (ek', v') :: rest =>
    if ek == ek' then
      let nv := addSparse v' v
      if nv.isEmpty then rest else (ek', nv) :: rest
    else (ek', v') :: insertGroup ek v rest

def mergeGroups (g1 g2 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ))) :
    List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) :=
  g2.foldl (fun acc p => insertGroup p.1 p.2 acc) g1

def groupedTree (fl : Bool) : ℕ → ℕ → List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ))
  | 0, lo =>
    let ek := (endEx fl lo 0, endEx fl lo 1, endEx fl lo 2)
    insertGroup ek (vStartMaskS fl lo) []
  | d + 1, lo =>
    mergeGroups (groupedTree fl d lo) (groupedTree fl d (lo + 2 ^ d))

def groupedStarts (fl : Bool) : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) :=
  groupedTree fl 8 0

def dpEvalList (gs : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ))) (g : ℕ) : ℤ :=
  gs.foldl (fun acc p =>
    acc + applyEndS p.1.1 p.1.2.1 p.1.2.2 (iterPairS (g - 4) p.2)) 0

def dpEvalS (g : ℕ) (fl : Bool) : ℤ :=
  dpEvalList (groupedStarts fl) g

def gTreeF0 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((-1, 0, 0), [(6, -1), (24, -1)]), ((0, -1, 0), [(6, -1), (24, -1)]), ((-1, -1, 0), [(12, 2), (30, 2), (48, 2)]), ((-2, -1, 0), [(9, 1), (18, -1), (27, 1), (36, -1), (54, -1), (72, -1)]), ((-1, -2, 0), [(9, 1), (18, -1), (27, 1), (36, -1), (54, -1), (72, -1)]), ((-2, -2, 0), [(15, -1), (33, -1), (51, -1)]), ((0, 0, -1), [(6, -1), (24, -1)]), ((-1, 0, -1), [(12, 1), (30, 1), (48, 1)]), ((0, -1, -1), [(12, 1), (30, 1), (48, 1)]), ((-1, -1, -1), [(9, 1), (18, -1), (27, 1), (36, -1), (54, -1), (72, -1)]), ((-2, -1, -1), [(15, -1), (33, -1), (51, -1)]), ((-1, -2, -1), [(15, -1), (33, -1), (51, -1)]), ((-2, -2, -1), [(21, 1), (39, 1), (57, 1), (75, 1)]), ((-2, 0, 1), [(6, -1), (24, -1)]), ((-2, -1, 1), [(12, 1), (30, 1), (48, 1)]), ((-1, -1, 1), [(6, -1), (24, -1)]), ((0, -2, 1), [(6, -1), (24, -1)]), ((-1, -2, 1), [(12, 1), (30, 1), (48, 1)]), ((-2, 0, 0), [(12, 1), (30, 1), (48, 1)]), ((0, -2, 0), [(12, 1), (30, 1), (48, 1)])]
def gTreeF1 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((-1, 0, -1), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, 0, -1), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((0, -1, -1), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, -1, -1), [(9, -2), (13, -2), (14, -2), (27, -2), (31, -2), (32, -2), (49, -2), (50, -2)]), ((-2, -1, -1), [(15, 2), (19, 1), (20, 1), (33, 2), (37, 1), (38, 1), (51, 2), (55, 1), (56, 1), (73, 1), (74, 1)]), ((0, -2, -1), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, -2, -1), [(15, 2), (19, 1), (20, 1), (33, 2), (37, 1), (38, 1), (51, 2), (55, 1), (56, 1), (73, 1), (74, 1)]), ((0, 0, -2), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, 0, -2), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-2, 0, -2), [(15, 1), (33, 1), (51, 1)]), ((0, -1, -2), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, -1, -2), [(15, 2), (19, 1), (20, 1), (33, 2), (37, 1), (38, 1), (51, 2), (55, 1), (56, 1), (73, 1), (74, 1)]), ((-2, -1, -2), [(21, -1), (39, -1), (57, -1), (75, -1)]), ((0, -2, -2), [(15, 1), (33, 1), (51, 1)]), ((-1, -2, -2), [(21, -1), (39, -1), (57, -1), (75, -1)]), ((-2, 0, 0), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, -1, 0), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, -1, 0), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((0, -2, 0), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, -2, 0), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-2, -2, 0), [(15, 1), (33, 1), (51, 1)]), ((-2, -2, -1), [(21, -1), (39, -1), (57, -1), (75, -1)])]
def gTreeF2 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((-2, -1, 1), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, -2, 1), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, -2, 1), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, -1, 0), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, -1, 0), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, -2, 0), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-2, -2, 0), [(15, 1), (19, 1), (20, 1), (33, 1), (37, 1), (38, 1), (51, 1), (55, 1), (56, 1), (73, 1), (74, 1)])]
def gTreeF3 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((-1, 0, 0), [(6, 1), (24, 1)]), ((-2, 0, 0), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((0, -1, 0), [(6, 1), (24, 1)]), ((-1, -1, 0), [(7, -2), (8, -2), (12, -2), (25, -2), (26, -2), (30, -2), (48, -2)]), ((-2, -1, 0), [(9, 1), (13, 2), (14, 2), (18, 1), (27, 1), (31, 2), (32, 2), (36, 1), (49, 2), (50, 2), (54, 1), (72, 1)]), ((0, -2, 0), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((-1, -2, 0), [(9, 1), (13, 2), (14, 2), (18, 1), (27, 1), (31, 2), (32, 2), (36, 1), (49, 2), (50, 2), (54, 1), (72, 1)]), ((0, 0, -1), [(6, 1), (24, 1)]), ((-1, 0, -1), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((-2, 0, -1), [(9, 1), (13, 1), (14, 1), (27, 1), (31, 1), (32, 1), (49, 1), (50, 1)]), ((0, -1, -1), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((-1, -1, -1), [(9, 1), (13, 2), (14, 2), (18, 1), (27, 1), (31, 2), (32, 2), (36, 1), (49, 2), (50, 2), (54, 1), (72, 1)]), ((-2, -1, -1), [(15, -1), (19, -1), (20, -1), (33, -1), (37, -1), (38, -1), (51, -1), (55, -1), (56, -1), (73, -1), (74, -1)]), ((0, -2, -1), [(9, 1), (13, 1), (14, 1), (27, 1), (31, 1), (32, 1), (49, 1), (50, 1)]), ((-1, -2, -1), [(15, -1), (19, -1), (20, -1), (33, -1), (37, -1), (38, -1), (51, -1), (55, -1), (56, -1), (73, -1), (74, -1)]), ((-2, 0, 1), [(6, 1), (24, 1)]), ((-1, -1, 1), [(6, 1), (24, 1)]), ((-2, -1, 1), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((0, -2, 1), [(6, 1), (24, 1)]), ((-1, -2, 1), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((-2, -2, 1), [(9, 1), (13, 1), (14, 1), (27, 1), (31, 1), (32, 1), (49, 1), (50, 1)]), ((-2, -2, 0), [(15, -1), (19, -1), (20, -1), (33, -1), (37, -1), (38, -1), (51, -1), (55, -1), (56, -1), (73, -1), (74, -1)])]
def exactStartsF : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((0, 0, -2), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, 0, -2), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-2, 0, -2), [(15, 1), (33, 1), (51, 1)]), ((0, -1, -2), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, -1, -2), [(15, 2), (19, 1), (20, 1), (33, 2), (37, 1), (38, 1), (51, 2), (55, 1), (56, 1), (73, 1), (74, 1)]), ((-2, -1, -2), [(21, -1), (39, -1), (57, -1), (75, -1)]), ((0, -2, -2), [(15, 1), (33, 1), (51, 1)]), ((-1, -2, -2), [(21, -1), (39, -1), (57, -1), (75, -1)])]
lemma gTreeF0_eq : groupedTree false 6 0 = gTreeF0 := by decide
lemma gTreeF1_eq : groupedTree false 6 64 = gTreeF1 := by decide
lemma gTreeF2_eq : groupedTree false 6 128 = gTreeF2 := by decide
lemma gTreeF3_eq : groupedTree false 6 192 = gTreeF3 := by decide
lemma groupedStartsF_eq : groupedStarts false = exactStartsF := by
  have h : groupedStarts false =
      mergeGroups (mergeGroups (groupedTree false 6 0) (groupedTree false 6 64))
                  (mergeGroups (groupedTree false 6 128) (groupedTree false 6 192)) := rfl
  rw [h, gTreeF0_eq, gTreeF1_eq, gTreeF2_eq, gTreeF3_eq]; decide
def gTreeT0 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((-1, 0, 0), [(6, -1), (24, -1)]), ((0, -1, 0), [(6, -1), (24, -1)]), ((-1, -1, 0), [(12, 1), (30, 1), (48, 1)]), ((-2, 1, 0), [(6, -1), (24, -1)]), ((-2, 0, 0), [(12, 1), (30, 1), (48, 1)]), ((-1, 0, -1), [(12, 2), (30, 2), (48, 2)]), ((0, -1, -1), [(12, 1), (30, 1), (48, 1)]), ((-1, -1, -1), [(9, 1), (18, -1), (27, 1), (36, -1), (54, -1), (72, -1)]), ((-2, 1, -1), [(12, 1), (30, 1), (48, 1)]), ((-2, 0, -1), [(9, 1), (18, -1), (27, 1), (36, -1), (54, -1), (72, -1)]), ((-2, -1, -1), [(15, -1), (33, -1), (51, -1)]), ((-1, 1, -1), [(6, -1), (24, -1)]), ((0, 0, -1), [(6, -1), (24, -1)]), ((-1, 0, -2), [(9, 1), (18, -1), (27, 1), (36, -1), (54, -1), (72, -1)]), ((-2, 0, -2), [(15, -1), (33, -1), (51, -1)]), ((-1, -1, -2), [(15, -1), (33, -1), (51, -1)]), ((-2, -1, -2), [(21, 1), (39, 1), (57, 1), (75, 1)]), ((0, 1, -2), [(6, -1), (24, -1)]), ((-1, 1, -2), [(12, 1), (30, 1), (48, 1)]), ((0, 0, -2), [(12, 1), (30, 1), (48, 1)])]
def gTreeT1 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((-1, 0, -1), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, 0, -1), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((0, -1, -1), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, -1, -1), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-2, -1, -1), [(15, 1), (33, 1), (51, 1)]), ((-2, 1, -1), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((0, 0, -2), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, 0, -2), [(9, -2), (13, -2), (14, -2), (27, -2), (31, -2), (32, -2), (49, -2), (50, -2)]), ((-2, 0, -2), [(15, 2), (19, 1), (20, 1), (33, 2), (37, 1), (38, 1), (51, 2), (55, 1), (56, 1), (73, 1), (74, 1)]), ((0, -1, -2), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, -1, -2), [(15, 2), (19, 1), (20, 1), (33, 2), (37, 1), (38, 1), (51, 2), (55, 1), (56, 1), (73, 1), (74, 1)]), ((-2, -1, -2), [(21, -1), (39, -1), (57, -1), (75, -1)]), ((-1, 1, -2), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, 1, -2), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((0, 0, -3), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, 0, -3), [(15, 2), (19, 1), (20, 1), (33, 2), (37, 1), (38, 1), (51, 2), (55, 1), (56, 1), (73, 1), (74, 1)]), ((0, -1, -3), [(15, 1), (33, 1), (51, 1)]), ((-1, -1, -3), [(21, -1), (39, -1), (57, -1), (75, -1)]), ((0, 1, -3), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, 1, -3), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-2, 1, -3), [(15, 1), (33, 1), (51, 1)]), ((-2, 0, -3), [(21, -1), (39, -1), (57, -1), (75, -1)])]
def gTreeT2 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((-1, -1, 0), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, 0, 0), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, -1, 0), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, 0, -1), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-2, 0, -1), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, -1, -1), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-2, -1, -1), [(15, 1), (19, 1), (20, 1), (33, 1), (37, 1), (38, 1), (51, 1), (55, 1), (56, 1), (73, 1), (74, 1)])]
def gTreeT3 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((-1, 0, 0), [(6, 1), (24, 1)]), ((-2, 0, 0), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((0, -1, 0), [(6, 1), (24, 1)]), ((-1, -1, 0), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((-2, -1, 0), [(9, 1), (13, 1), (14, 1), (27, 1), (31, 1), (32, 1), (49, 1), (50, 1)]), ((-2, 1, 0), [(6, 1), (24, 1)]), ((0, 0, -1), [(6, 1), (24, 1)]), ((-1, 0, -1), [(7, -2), (8, -2), (12, -2), (25, -2), (26, -2), (30, -2), (48, -2)]), ((-2, 0, -1), [(9, 1), (13, 2), (14, 2), (18, 1), (27, 1), (31, 2), (32, 2), (36, 1), (49, 2), (50, 2), (54, 1), (72, 1)]), ((0, -1, -1), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((-1, -1, -1), [(9, 1), (13, 2), (14, 2), (18, 1), (27, 1), (31, 2), (32, 2), (36, 1), (49, 2), (50, 2), (54, 1), (72, 1)]), ((-2, -1, -1), [(15, -1), (19, -1), (20, -1), (33, -1), (37, -1), (38, -1), (51, -1), (55, -1), (56, -1), (73, -1), (74, -1)]), ((-1, 1, -1), [(6, 1), (24, 1)]), ((-2, 1, -1), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((0, 0, -2), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((-1, 0, -2), [(9, 1), (13, 2), (14, 2), (18, 1), (27, 1), (31, 2), (32, 2), (36, 1), (49, 2), (50, 2), (54, 1), (72, 1)]), ((0, -1, -2), [(9, 1), (13, 1), (14, 1), (27, 1), (31, 1), (32, 1), (49, 1), (50, 1)]), ((-1, -1, -2), [(15, -1), (19, -1), (20, -1), (33, -1), (37, -1), (38, -1), (51, -1), (55, -1), (56, -1), (73, -1), (74, -1)]), ((0, 1, -2), [(6, 1), (24, 1)]), ((-1, 1, -2), [(7, -1), (8, -1), (12, -1), (25, -1), (26, -1), (30, -1), (48, -1)]), ((-2, 1, -2), [(9, 1), (13, 1), (14, 1), (27, 1), (31, 1), (32, 1), (49, 1), (50, 1)]), ((-2, 0, -2), [(15, -1), (19, -1), (20, -1), (33, -1), (37, -1), (38, -1), (51, -1), (55, -1), (56, -1), (73, -1), (74, -1)])]
def exactStartsT : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)) := [((0, 0, -3), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-1, 0, -3), [(15, 2), (19, 1), (20, 1), (33, 2), (37, 1), (38, 1), (51, 2), (55, 1), (56, 1), (73, 1), (74, 1)]), ((0, -1, -3), [(15, 1), (33, 1), (51, 1)]), ((-1, -1, -3), [(21, -1), (39, -1), (57, -1), (75, -1)]), ((0, 1, -3), [(7, 1), (8, 1), (25, 1), (26, 1)]), ((-1, 1, -3), [(9, -1), (13, -1), (14, -1), (27, -1), (31, -1), (32, -1), (49, -1), (50, -1)]), ((-2, 1, -3), [(15, 1), (33, 1), (51, 1)]), ((-2, 0, -3), [(21, -1), (39, -1), (57, -1), (75, -1)])]
lemma gTreeT0_eq : groupedTree true 6 0 = gTreeT0 := by decide
lemma gTreeT1_eq : groupedTree true 6 64 = gTreeT1 := by decide
lemma gTreeT2_eq : groupedTree true 6 128 = gTreeT2 := by decide
lemma gTreeT3_eq : groupedTree true 6 192 = gTreeT3 := by decide
lemma groupedStartsT_eq : groupedStarts true = exactStartsT := by
  have h : groupedStarts true =
      mergeGroups (mergeGroups (groupedTree true 6 0) (groupedTree true 6 64))
                  (mergeGroups (groupedTree true 6 128) (groupedTree true 6 192)) := rfl
  rw [h, gTreeT0_eq, gTreeT1_eq, gTreeT2_eq, gTreeT3_eq]; decide


lemma period_exact_F : exactStartsF.all (fun p =>
    iterPairS 7 p.2 == negSparse (iterPairS 4 p.2)) = true := by decide

lemma period_exact_T : exactStartsT.all (fun p =>
    iterPairS 7 p.2 == negSparse (iterPairS 4 p.2)) = true := by decide

lemma dp7_val : dpEvalList exactStartsF 7 = -1 := by decide
lemma dp8_val : dpEvalList exactStartsF 8 = -1 := by decide
lemma dp9_val : dpEvalList exactStartsT 9 = -1 := by decide
lemma dp10_val : dpEvalList exactStartsF 10 = 1 := by decide

-- Semantic interpretation of sparse vectors as functions `ℕ → ℤ`
lemma getSparse_foldl_add (l : List (ℕ × ℤ)) (k : ℕ) (init : ℤ) :
    l.foldl (fun acc p => if p.1 == k then acc + p.2 else acc) init =
      init + getSparse l k := by
  unfold getSparse
  induction l generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (if p.1 == k then 0 + p.2 else 0)]
    split_ifs <;> ring

lemma getSparse_cons (p : ℕ × ℤ) (ps : List (ℕ × ℤ)) (k : ℕ) :
    getSparse (p :: ps) k = (if p.1 == k then p.2 else 0) + getSparse ps k := by
  unfold getSparse
  simp only [List.foldl_cons]
  rw [getSparse_foldl_add]
  by_cases h : p.1 = k
  · simp [h, getSparse]
  · have hb : (p.1 == k) = false := beq_false_of_ne h
    simp [hb, getSparse]

lemma getSparse_insertSparse (k : ℕ) (v : ℤ) (l : List (ℕ × ℤ)) (s : ℕ) :
    getSparse (insertSparse k v l) s = getSparse l s + if k == s then v else 0 := by
  induction l with
  | nil =>
    unfold insertSparse
    by_cases hv : v = 0
    · simp [hv, getSparse]
    · simp [hv, getSparse_cons, getSparse]
  | cons p ps ih =>
    rcases p with ⟨k', v'⟩
    unfold insertSparse
    by_cases hkk' : k = k'
    · subst hkk'
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hsum : v' + v = 0
      · simp only [hsum, beq_self_eq_true, ↓reduceIte, getSparse_cons]
        by_cases hks : k = s <;> simp [hks] <;> omega
      · have hb : ((v' + v) == 0) = false := beq_false_of_ne hsum
        simp only [hb, Bool.false_eq_true, ↓reduceIte, getSparse_cons]
        by_cases hks : k = s <;> simp [hks] <;> ring
    · have hbf : (k == k') = false := beq_false_of_ne hkk'
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : k < k'
      · simp only [hlt, ↓reduceIte]
        by_cases hv : v = 0
        · simp [hv, getSparse_cons]
        · have hvf : (v == 0) = false := beq_false_of_ne hv
          simp only [hvf, Bool.false_eq_true, ↓reduceIte, getSparse_cons]
          ring
      · simp only [hlt, ↓reduceIte, getSparse_cons, ih]
        ring

lemma getSparse_addSparse (l1 l2 : List (ℕ × ℤ)) (s : ℕ) :
    getSparse (addSparse l1 l2) s = getSparse l1 s + getSparse l2 s := by
  unfold addSparse
  induction l2 generalizing l1 with
  | nil => simp [getSparse]
  | cons p ps ih =>
    simp only [List.foldl_cons, getSparse_cons]
    rw [ih, getSparse_insertSparse]
    ring

lemma getSparse_negSparse (l : List (ℕ × ℤ)) (s : ℕ) :
    getSparse (negSparse l) s = - getSparse l s := by
  unfold negSparse
  induction l with
  | nil => simp [getSparse]
  | cons p ps ih =>
    simp only [List.map_cons, getSparse_cons, ih]
    split_ifs <;> ring

-- Semantic step function on `ℕ → ℤ`
def stepFn (steps : List ℕ) (ex : ℤ) (f : ℕ → ℤ) (s : ℕ) : ℤ :=
  ∑ t : Fin 120,
    let (d0, d1, d2, d3) := decS t.1
    let need : ℤ := (d0 : ℤ) + ex
    if need < 0 then 0
    else
      ((subTuples steps).map fun u =>
        let (len, i1, i2, i3, i4) := u
        if len == need.toNat && encS (d1 + i1) (d2 + i2) (d3 + i3) i4 == s then
          (if len % 2 == 0 then f t.1 else -f t.1)
        else 0).sum

def stepPairFn (f : ℕ → ℤ) : ℕ → ℤ :=
  stepFn [1, 2, 3, 4] 0 (stepFn [1, 2, 3] 0 f)

lemma stepFn_add (steps : List ℕ) (ex : ℤ) (f g : ℕ → ℤ) :
    stepFn steps ex (fun s => f s + g s) = fun s => stepFn steps ex f s + stepFn steps ex g s := by
  funext s
  unfold stepFn
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  split_ifs
  · simp
  · clear * -
    induction subTuples steps with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs <;> ring

lemma stepFn_neg (steps : List ℕ) (ex : ℤ) (f : ℕ → ℤ) :
    stepFn steps ex (fun s => -f s) = fun s => -stepFn steps ex f s := by
  funext s
  unfold stepFn
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  split_ifs
  · simp
  · clear * -
    induction subTuples steps with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      split_ifs <;> ring

lemma stepPairFn_add (f g : ℕ → ℤ) :
    stepPairFn (fun s => f s + g s) = fun s => stepPairFn f s + stepPairFn g s := by
  unfold stepPairFn
  rw [stepFn_add, stepFn_add]

lemma stepPairFn_neg (f : ℕ → ℤ) :
    stepPairFn (fun s => -f s) = fun s => -stepPairFn f s := by
  unfold stepPairFn
  rw [stepFn_neg, stepFn_neg]

lemma stepPairFn_iter_neg (k : ℕ) (f : ℕ → ℤ) :
    stepPairFn^[k] (fun s => -f s) = fun s => -(stepPairFn^[k] f s) := by
  induction k generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [stepPairFn_neg, ih]

lemma stepSparse_foldl_eq (steps : List ℕ) (ex : ℤ) (v : List (ℕ × ℤ))
    (hv : ∀ p ∈ v, p.1 < 120) (s : ℕ) :
    getSparse (stepSparse steps ex v) s = stepFn steps ex (getSparse v) s := by
  -- Prove by induction on `v` using linearity of `stepFn`
  have hpush : ∀ (l acc : List (ℕ × ℤ)), (∀ p ∈ l, p.1 < 120) →
      getSparse (l.foldl (fun acc p =>
        let (d0, d1, d2, d3) := decS p.1
        let need : ℤ := (d0 : ℤ) + ex
        if need < 0 then acc
        else
          let needN := need.toNat
          (subTuples steps).foldl (fun acc2 t =>
            let (len, i1, i2, i3, i4) := t
            if len == needN then
              let e0 := d1 + i1; let e1 := d2 + i2; let e2 := d3 + i3; let e3 := i4
              let nv := if len % 2 == 0 then p.2 else -p.2
              insertSparse (encS e0 e1 e2 e3) nv acc2
            else acc2) acc) acc) s =
      getSparse acc s + stepFn steps ex (getSparse l) s := by
    intro l
    induction l with
    | nil =>
      intro acc _
      have h0 : stepFn steps ex (getSparse []) s = 0 := by
        unfold stepFn
        refine Finset.sum_eq_zero fun t _ => ?_
        dsimp only
        split_ifs
        · rfl
        · refine List.sum_eq_zero ?_
          intro x hx
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
          rcases u with ⟨len, i1, i2, i3, i4⟩
          simp [getSparse]
      rw [List.foldl_nil, h0, add_zero]
    | cons p ps ih =>
      intro acc hlt
      have hp_lt : p.1 < 120 := hlt p List.mem_cons_self
      have hps_lt : ∀ q ∈ ps, q.1 < 120 := fun q hq => hlt q (List.mem_cons_of_mem p hq)
      simp only [List.foldl_cons]
      rw [ih _ hps_lt]
      have hsplit : getSparse (p :: ps) = fun k => (if p.1 == k then p.2 else 0) + getSparse ps k :=
        funext (getSparse_cons p ps)
      rw [hsplit, stepFn_add]
      dsimp only
      have hsingle : stepFn steps ex (fun k => if p.1 == k then p.2 else 0) s =
          let (d0, d1, d2, d3) := decS p.1
          let need : ℤ := (d0 : ℤ) + ex
          if need < 0 then 0
          else
            ((subTuples steps).map fun u =>
              let (len, i1, i2, i3, i4) := u
              if len == need.toNat && encS (d1 + i1) (d2 + i2) (d3 + i3) i4 == s then
                (if len % 2 == 0 then p.2 else -p.2)
              else 0).sum := by
        unfold stepFn
        rw [Finset.sum_eq_single ⟨p.1, hp_lt⟩]
        · dsimp only
          by_cases hneg : ((decS p.1).1 : ℤ) + ex < 0
          · rw [if_pos hneg, if_pos hneg]
          · rw [if_neg hneg, if_neg hneg]
            congr 1
            refine List.map_congr_left fun u _ => ?_
            rcases u with ⟨len, i1, i2, i3, i4⟩
            dsimp only
            by_cases hc1 : (len == ((decS p.1).1 + ex).toNat &&
                encS ((decS p.1).2.1 + i1) ((decS p.1).2.2.1 + i2) ((decS p.1).2.2.2 + i3) i4 == s) = true
            · by_cases hc2 : (len % 2 == 0) = true <;> simp [hc1, hc2]
            · simp [hc1]
        · intro t _ hne
          have hbf : (p.1 == t.1) = false := beq_false_of_ne (fun h => hne (Fin.ext h.symm))
          dsimp only
          by_cases hneg : ((decS t.1).1 : ℤ) + ex < 0
          · rw [if_pos hneg]
          · rw [if_neg hneg]
            refine List.sum_eq_zero ?_
            intro x hx
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
            rcases u with ⟨len, i1, i2, i3, i4⟩
            simp [hbf]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hsingle]
      -- Now evaluate the inner foldl over `subTuples steps`
      dsimp only
      split_ifs with hneg
      · ring
      · have hinner : ∀ (subs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (a0 : List (ℕ × ℤ)),
            getSparse (subs.foldl (fun acc2 t =>
              let (len, i1, i2, i3, i4) := t
              if len == ((decS p.1).1 + ex).toNat then
                let nv := if len % 2 == 0 then p.2 else -p.2
                insertSparse (encS ((decS p.1).2.1 + i1) ((decS p.1).2.2.1 + i2) ((decS p.1).2.2.2 + i3) i4) nv acc2
              else acc2) a0) s =
            getSparse a0 s + (subs.map fun u =>
              let (len, i1, i2, i3, i4) := u
              if len == ((decS p.1).1 + ex).toNat &&
                  encS ((decS p.1).2.1 + i1) ((decS p.1).2.2.1 + i2) ((decS p.1).2.2.2 + i3) i4 == s then
                if len % 2 == 0 then p.2 else -p.2
              else 0).sum := by
          intro subs
          induction subs with
          | nil => intro a0; simp
          | cons u us ihu =>
            intro a0
            rcases u with ⟨len, i1, i2, i3, i4⟩
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ihu]
            by_cases hl : len = ((decS p.1).1 + ex).toNat
            · subst hl
              simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, getSparse_insertSparse]
              by_cases hs : encS ((decS p.1).2.1 + i1) ((decS p.1).2.2.1 + i2) ((decS p.1).2.2.2 + i3) i4 = s
              · simp [hs]; ring
              · have hbf : (encS ((decS p.1).2.1 + i1) ((decS p.1).2.2.1 + i2) ((decS p.1).2.2.2 + i3) i4 == s) = false :=
                  beq_false_of_ne hs
                simp [hbf]
            · have hbf : (len == ((decS p.1).1 + ex).toNat) = false := beq_false_of_ne hl
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
              ring
        rw [hinner]
        ring
  have h := hpush v [] hv
  simpa [stepSparse, getSparse] using h

-- Preserve key bound `p.1 < 120` under `insertSparse`, `addSparse`, `stepSparse`

lemma insertSparse_lt_120 {k : ℕ} {v : ℤ} {l : List (ℕ × ℤ)}
    (hk : k < 120) (hl : ∀ p ∈ l, p.1 < 120) :
    ∀ p ∈ insertSparse k v l, p.1 < 120 := by
  induction l with
  | nil =>
    intro p hp; unfold insertSparse at hp; split_ifs at hp
    · cases hp
    · simp only [List.mem_singleton] at hp; rw [hp]; exact hk
  | cons q qs ih =>
    rcases q with ⟨k', v'⟩
    have hk' : k' < 120 := hl (k', v') List.mem_cons_self
    have hqs : ∀ p ∈ qs, p.1 < 120 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    intro p hp
    unfold insertSparse at hp
    by_cases h1 : (k == k') = true
    · simp only [h1, ↓reduceIte] at hp
      by_cases h2 : (v' + v == 0) = true
      · simp only [h2, ↓reduceIte] at hp; exact hqs p hp
      · simp only [h2, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hk'
        · exact hqs p hp'
    · simp only [h1, ↓reduceIte] at hp
      by_cases h3 : k < k'
      · simp only [h3, ↓reduceIte] at hp
        by_cases h4 : (v == 0) = true
        · simp only [h4, ↓reduceIte] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hk'
          · exact hqs p hp'
        · simp only [h4, ↓reduceIte] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hk
          · rcases List.mem_cons.mp hp' with rfl | hp''
            · exact hk'
            · exact hqs p hp''
      · simp only [h3, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hk'
        · exact ih hqs p hp'

lemma addSparse_lt_120 {l1 l2 : List (ℕ × ℤ)}
    (h1 : ∀ p ∈ l1, p.1 < 120) (h2 : ∀ p ∈ l2, p.1 < 120) :
    ∀ p ∈ addSparse l1 l2, p.1 < 120 := by
  unfold addSparse
  induction l2 generalizing l1 with
  | nil => exact h1
  | cons q qs ih =>
    simp only [List.foldl_cons]
    exact ih (insertSparse_lt_120 (h2 q List.mem_cons_self) h1)
      (fun p hp => h2 p (List.mem_cons_of_mem q hp))

lemma subTuples_bounds (steps : List ℕ) :
    ∀ u ∈ subTuples steps, u.2.1 ≤ 1 ∧ u.2.2.1 ≤ 1 ∧ u.2.2.2.1 ≤ 1 ∧ u.2.2.2.2 ≤ 1 := by
  intro u hu
  unfold subTuples at hu
  split at hu <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

lemma stepSparse_lt_120 (steps : List ℕ) (ex : ℤ) (v : List (ℕ × ℤ)) :
    ∀ p ∈ stepSparse steps ex v, p.1 < 120 := by
  unfold stepSparse
  have haux : ∀ (l acc : List (ℕ × ℤ)), (∀ p ∈ acc, p.1 < 120) →
      ∀ p ∈ l.foldl (fun acc p =>
        let (d0, d1, d2, d3) := decS p.1
        let need : ℤ := (d0 : ℤ) + ex
        if need < 0 then acc
        else
          let needN := need.toNat
          (subTuples steps).foldl (fun acc2 t =>
            let (len, i1, i2, i3, i4) := t
            if len == needN then
              let e0 := d1 + i1; let e1 := d2 + i2; let e2 := d3 + i3; let e3 := i4
              let nv := if len % 2 == 0 then p.2 else -p.2
              insertSparse (encS e0 e1 e2 e3) nv acc2
            else acc2) acc) acc, p.1 < 120 := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons q qs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact hacc
      · have hinner : ∀ (subs : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
            (∀ u ∈ subs, u.2.1 ≤ 1 ∧ u.2.2.1 ≤ 1 ∧ u.2.2.2.1 ≤ 1 ∧ u.2.2.2.2 ≤ 1) →
            ∀ a0 : List (ℕ × ℤ), (∀ p ∈ a0, p.1 < 120) →
            ∀ p ∈ subs.foldl (fun acc2 t =>
              let (len, i1, i2, i3, i4) := t
              if len == ((decS q.1).1 + ex).toNat then
                let nv := if len % 2 == 0 then q.2 else -q.2
                insertSparse (encS ((decS q.1).2.1 + i1) ((decS q.1).2.2.1 + i2) ((decS q.1).2.2.2 + i3) i4) nv acc2
              else acc2) a0, p.1 < 120 := by
          intro subs
          induction subs with
          | nil => intro _ a0 ha0; exact ha0
          | cons u us ihu =>
            intro hsub a0 ha0
            simp only [List.foldl_cons]
            apply ihu (fun x hx => hsub x (List.mem_cons_of_mem u hx))
            rcases u with ⟨len, i1, i2, i3, i4⟩
            rcases hsub (len, i1, i2, i3, i4) List.mem_cons_self with ⟨hb1, hb2, hb3, hb4⟩
            dsimp only at hb1 hb2 hb3 hb4 ⊢
            by_cases hc : (len == ((decS q.1).1 + ex).toNat) = true
            · simp only [hc, ↓reduceIte]
              refine insertSparse_lt_120 ?_ ha0
              unfold encS decS; dsimp; omega
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]
              exact ha0
        exact hinner (subTuples steps) (subTuples_bounds steps) acc hacc
  exact haux v [] (fun _ h => nomatch h)

lemma stepPairSparse_getSparse (v : List (ℕ × ℤ)) (hv : ∀ p ∈ v, p.1 < 120) :
    getSparse (stepPairSparse v) = stepPairFn (getSparse v) := by
  funext s
  unfold stepPairSparse stepPairFn
  rw [stepSparse_foldl_eq _ _ _ (stepSparse_lt_120 [1, 2, 3] 0 v) s]
  have h1 : getSparse (stepSparse [1, 2, 3] 0 v) = stepFn [1, 2, 3] 0 (getSparse v) :=
    funext (stepSparse_foldl_eq _ _ _ hv)
  rw [h1]

lemma iterPairS_lt_120 (k : ℕ) (v : List (ℕ × ℤ)) (hv : ∀ p ∈ v, p.1 < 120) :
    ∀ p ∈ iterPairS k v, p.1 < 120 := by
  induction k generalizing v with
  | zero => exact hv
  | succ m ih =>
    simp only [iterPairS]
    exact ih _ (stepSparse_lt_120 _ _ _)

lemma stepPairSparse_lt_120 (v : List (ℕ × ℤ)) :
    ∀ p ∈ stepPairSparse v, p.1 < 120 := stepSparse_lt_120 _ _ _

lemma iterPairS_getSparse (k : ℕ) (v : List (ℕ × ℤ)) (hv : ∀ p ∈ v, p.1 < 120) :
    getSparse (iterPairS k v) = stepPairFn^[k] (getSparse v) := by
  induction k generalizing v with
  | zero => rfl
  | succ m ih =>
    simp only [iterPairS]
    rw [Function.iterate_succ_apply, ih _ (stepPairSparse_lt_120 v), stepPairSparse_getSparse v hv]

def applyEndFn (e0 e1 e2 : ℤ) (f : ℕ → ℤ) : ℤ :=
  stepFn [] e2 (stepFn [1] e1 (stepFn [1, 2] e0 (stepFn [1, 2, 3] 0 f))) 0

lemma applyEndFn_add (e0 e1 e2 : ℤ) (f g : ℕ → ℤ) :
    applyEndFn e0 e1 e2 (fun s => f s + g s) = applyEndFn e0 e1 e2 f + applyEndFn e0 e1 e2 g := by
  unfold applyEndFn
  rw [stepFn_add, stepFn_add, stepFn_add, stepFn_add]

lemma applyEndFn_neg (e0 e1 e2 : ℤ) (f : ℕ → ℤ) :
    applyEndFn e0 e1 e2 (fun s => -f s) = -applyEndFn e0 e1 e2 f := by
  unfold applyEndFn
  rw [stepFn_neg, stepFn_neg, stepFn_neg, stepFn_neg]

lemma applyEndS_eq_fn (e0 e1 e2 : ℤ) (v : List (ℕ × ℤ)) (hv : ∀ p ∈ v, p.1 < 120) :
    applyEndS e0 e1 e2 v = applyEndFn e0 e1 e2 (getSparse v) := by
  unfold applyEndS applyEndFn
  have h1 : getSparse (stepSparse [1, 2, 3] 0 v) = stepFn [1, 2, 3] 0 (getSparse v) :=
    funext (stepSparse_foldl_eq _ _ _ hv)
  have h2 : getSparse (stepSparse [1, 2] e0 (stepSparse [1, 2, 3] 0 v)) =
      stepFn [1, 2] e0 (stepFn [1, 2, 3] 0 (getSparse v)) := by
    rw [← h1]; exact funext (stepSparse_foldl_eq _ _ _ (stepSparse_lt_120 _ _ _))
  have h3 : getSparse (stepSparse [1] e1 (stepSparse [1, 2] e0 (stepSparse [1, 2, 3] 0 v))) =
      stepFn [1] e1 (stepFn [1, 2] e0 (stepFn [1, 2, 3] 0 (getSparse v))) := by
    rw [← h2]; exact funext (stepSparse_foldl_eq _ _ _ (stepSparse_lt_120 _ _ _))
  rw [stepSparse_foldl_eq _ _ _ (stepSparse_lt_120 _ _ _) 0, h3]

lemma dpEvalList_foldl_add (gs : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ))) (g : ℕ) (init : ℤ) :
    gs.foldl (fun acc p => acc + applyEndS p.1.1 p.1.2.1 p.1.2.2 (iterPairS (g - 4) p.2)) init =
      init + dpEvalList gs g := by
  unfold dpEvalList
  induction gs generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (0 + applyEndS p.1.1 p.1.2.1 p.1.2.2 (iterPairS (g - 4) p.2))]
    ring

lemma dpEvalList_period (gs : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)))
    (h120 : ∀ q ∈ gs, ∀ p ∈ q.2, p.1 < 120)
    (hper : gs.all (fun p => iterPairS 7 p.2 == negSparse (iterPairS 4 p.2)) = true)
    (g : ℕ) (hg : 8 ≤ g) :
    dpEvalList gs (g + 3) = - dpEvalList gs g := by
  rw [List.all_eq_true] at hper
  induction gs with
  | nil => simp [dpEvalList]
  | cons q qs ih =>
    have hq120 : ∀ p ∈ q.2, p.1 < 120 := h120 q List.mem_cons_self
    have hqper : iterPairS 7 q.2 = negSparse (iterPairS 4 q.2) :=
      beq_iff_eq.mp (hper q List.mem_cons_self)
    have hhead : applyEndS q.1.1 q.1.2.1 q.1.2.2 (iterPairS (g + 3 - 4) q.2) =
        - applyEndS q.1.1 q.1.2.1 q.1.2.2 (iterPairS (g - 4) q.2) := by
      rw [applyEndS_eq_fn _ _ _ _ (iterPairS_lt_120 _ _ hq120),
          applyEndS_eq_fn _ _ _ _ (iterPairS_lt_120 _ _ hq120),
          iterPairS_getSparse _ _ hq120, iterPairS_getSparse _ _ hq120]
      have hsub1 : g + 3 - 4 = (g - 8) + 7 := by omega
      have hsub2 : g - 4 = (g - 8) + 4 := by omega
      rw [hsub1, hsub2, Function.iterate_add_apply, Function.iterate_add_apply]
      have h7 : stepPairFn^[7] (getSparse q.2) = fun s => -(stepPairFn^[4] (getSparse q.2) s) := by
        rw [← iterPairS_getSparse 7 _ hq120, ← iterPairS_getSparse 4 _ hq120, hqper]
        exact funext (getSparse_negSparse _)
      rw [h7, stepPairFn_iter_neg, applyEndFn_neg]
    have htail := ih (fun x hx => h120 x (List.mem_cons_of_mem q hx))
      (fun x hx => hper x (List.mem_cons_of_mem q hx))
    unfold dpEvalList
    simp only [List.foldl_cons, zero_add]
    rw [dpEvalList_foldl_add, dpEvalList_foldl_add, hhead, htail]
    ring

lemma exactStartsF_lt_120 : exactStartsF.all (fun q => q.2.all fun p => decide (p.1 < 120)) = true := by
  decide

lemma exactStartsT_lt_120 : exactStartsT.all (fun q => q.2.all fun p => decide (p.1 < 120)) = true := by
  decide

lemma dpEvalS_exists_pm_one (g : ℕ) (hg : 7 ≤ g) :
    ∃ fl : Bool, dpEvalS g fl = 1 ∨ dpEvalS g fl = -1 := by
  have hF120 : ∀ q ∈ exactStartsF, ∀ p ∈ q.2, p.1 < 120 := by
    intro q hq p hp
    have h1 := List.all_eq_true.mp exactStartsF_lt_120 q hq
    exact decide_eq_true_eq.mp (List.all_eq_true.mp h1 p hp)
  have hT120 : ∀ q ∈ exactStartsT, ∀ p ∈ q.2, p.1 < 120 := by
    intro q hq p hp
    have h1 := List.all_eq_true.mp exactStartsT_lt_120 q hq
    exact decide_eq_true_eq.mp (List.all_eq_true.mp h1 p hp)
  by_cases hg7 : g = 7
  · subst hg7
    exact ⟨false, Or.inr (by rw [dpEvalS, groupedStartsF_eq, dp7_val])⟩
  · have hg8 : 8 ≤ g := by omega
    suffices ∀ m : ℕ, ∃ fl : Bool, dpEvalS (m + 8) fl = 1 ∨ dpEvalS (m + 8) fl = -1 by
      have h := this (g - 8)
      rwa [show g - 8 + 8 = g by omega] at h
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨false, Or.inr (by rw [dpEvalS, groupedStartsF_eq, dp8_val])⟩
      · by_cases hm1 : m = 1
        · subst hm1; exact ⟨true, Or.inr (by rw [dpEvalS, groupedStartsT_eq, dp9_val])⟩
        · by_cases hm2 : m = 2
          · subst hm2; exact ⟨false, Or.inl (by rw [dpEvalS, groupedStartsF_eq, dp10_val])⟩
          · obtain ⟨fl, hfl⟩ := ih (m - 3) (by omega)
            refine ⟨fl, ?_⟩
            have hstep : dpEvalS (m + 8) fl = - dpEvalS (m - 3 + 8) fl := by
              have heq : m + 8 = (m - 3 + 8) + 3 := by omega
              rw [heq]
              cases fl
              · rw [dpEvalS, dpEvalS, groupedStartsF_eq]
                exact dpEvalList_period exactStartsF hF120 period_exact_F (m - 3 + 8) (by omega)
              · rw [dpEvalS, dpEvalS, groupedStartsT_eq]
                exact dpEvalList_period exactStartsT hT120 period_exact_T (m - 3 + 8) (by omega)
            rw [hstep]
            rcases hfl with h1 | hm1'
            · exact Or.inr (by rw [h1])
            · exact Or.inl (by rw [hm1']; ring)

-- ============================================================================
-- Exact correspondence: `eulerianDiff (arcsC g hg fl) = dpEvalS g fl`
-- ============================================================================

/-- Forward step lengths allowed at position `p < 2 * g`. -/
def stepsAt (g p : ℕ) : List ℕ :=
  (if p % 2 = 0 then [1, 2, 3] else [1, 2, 3, 4]).filter fun st => decide (p + st < 2 * g)

lemma wrapInfo_bounds (fl : Bool) (k : ℕ) :
    (wrapInfo fl k).2.1 ≤ 2 ∧ (wrapInfo fl k).2.2 ≤ 3 := by
  match k with
  | 0 => simp [wrapInfo]
  | 1 => simp [wrapInfo]
  | 2 => simp [wrapInfo]
  | 3 => simp [wrapInfo]
  | 4 => simp [wrapInfo]
  | 5 => simp [wrapInfo]
  | 6 => simp [wrapInfo]
  | _ + 7 => simp [wrapInfo]

/-- The 8 wrap-around arcs at the seam for `g ≥ 7`. -/
def wrapArcs (g : ℕ) (hg : 7 ≤ g) (fl : Bool) : List (Fin (2 * g) × Fin (2 * g)) :=
  (List.finRange 8).map fun k =>
    let info := wrapInfo fl k.1
    let u : Fin (2 * g) := ⟨2 * g - 3 + info.2.1, by have h := (wrapInfo_bounds fl k.1).1; dsimp only [info]; omega⟩
    let v : Fin (2 * g) := ⟨info.2.2, by have h := (wrapInfo_bounds fl k.1).2; dsimp only [info]; omega⟩
    if info.1 then (v, u) else (u, v)

/-- Forward arcs leaving position `p < 2 * g`. -/
def fwdArcsAt (g p : ℕ) : List (Fin (2 * g) × Fin (2 * g)) :=
  (stepsAt g p).filterMap fun st =>
    if h : p < 2 * g ∧ p + st < 2 * g then some (⟨p, h.1⟩, ⟨p + st, h.2⟩) else none

/-- Forward arcs leaving positions `0, 1, ..., p - 1`. -/
def fwdArcsPrefix (g p : ℕ) : List (Fin (2 * g) × Fin (2 * g)) :=
  (List.range p).flatMap (fwdArcsAt g)

/-- Complete oriented arc list of `C_g^+` for `g ≥ 7`. -/
def arcsC (g : ℕ) (hg : 7 ≤ g) (fl : Bool) : List (Fin (2 * g) × Fin (2 * g)) :=
  wrapArcs g hg fl ++ fwdArcsPrefix g (2 * g)

lemma stepsAt_eq (g p : ℕ) (hg : 7 ≤ g) (hp : p < 2 * g) :
    stepsAt g p =
      if p = 2 * g - 1 then []
      else if p = 2 * g - 2 then [1]
      else if p = 2 * g - 3 then [1, 2]
      else if p % 2 = 0 then [1, 2, 3]
      else [1, 2, 3, 4] := by
  unfold stepsAt
  by_cases h1 : p = 2 * g - 1
  · subst h1
    have hmod : (2 * g - 1) % 2 = 1 := by omega
    simp [hmod]; omega
  · by_cases h2 : p = 2 * g - 2
    · subst h2
      have hmod : (2 * g - 2) % 2 = 0 := by omega
      have hlt1 : 2 * g - 2 + 1 < 2 * g := by omega
      have hlt2 : ¬ (2 * g - 2 + 2 < 2 * g) := by omega
      have hlt3 : ¬ (2 * g - 2 + 3 < 2 * g) := by omega
      simp [h1, hmod, hlt1, hlt2, hlt3]
    · by_cases h3 : p = 2 * g - 3
      · subst h3
        have hmod : (2 * g - 3) % 2 = 1 := by omega
        have hlt1 : 2 * g - 3 + 1 < 2 * g := by omega
        have hlt2 : 2 * g - 3 + 2 < 2 * g := by omega
        have hlt3 : ¬ (2 * g - 3 + 3 < 2 * g) := by omega
        have hlt4 : ¬ (2 * g - 3 + 4 < 2 * g) := by omega
        simp [h1, h2, hmod, hlt1, hlt2, hlt3, hlt4]
      · by_cases hev : p % 2 = 0
        · simp [h1, h2, h3, hev]; omega
        · simp [h1, h2, h3, hev]; omega

lemma outDeg_append {n : ℕ} (l1 l2 : List (Fin n × Fin n)) (v : Fin n) :
    outDeg (l1 ++ l2) v = outDeg l1 v + outDeg l2 v := by
  simp [outDeg, List.filter_append]

lemma inDeg_append {n : ℕ} (l1 l2 : List (Fin n × Fin n)) (v : Fin n) :
    inDeg (l1 ++ l2) v = inDeg l1 v + inDeg l2 v := by
  simp [inDeg, List.filter_append]

lemma outDeg_fwdArcsAt (g p : ℕ) (v : Fin (2 * g)) :
    outDeg (fwdArcsAt g p) v = if v.1 = p then (stepsAt g p).length else 0 := by
  unfold outDeg fwdArcsAt
  have h1 : ∀ l : List ℕ, (∀ st ∈ l, p + st < 2 * g) →
      ((l.filterMap fun st =>
        if h : p < 2 * g ∧ p + st < 2 * g then some ((⟨p, h.1⟩ : Fin (2 * g)), (⟨p + st, h.2⟩ : Fin (2 * g))) else none).filter
        fun e => e.1 == v).length = if v.1 = p then l.length else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons st sts ih =>
      intro hl
      have hst : p + st < 2 * g := hl st List.mem_cons_self
      have hp : p < 2 * g := by omega
      have hboth : p < 2 * g ∧ p + st < 2 * g := ⟨hp, hst⟩
      simp only [List.filterMap_cons, dif_pos hboth, List.filter_cons]
      by_cases hv : v.1 = p
      · have hbeq : ((⟨p, hp⟩ : Fin (2 * g)) == v) = true := beq_iff_eq.mpr (Fin.ext hv.symm)
        simp only [hbeq, ↓reduceIte, List.length_cons, ih (fun x hx => hl x (List.mem_cons_of_mem st hx)), hv]
      · have hbeq : ((⟨p, hp⟩ : Fin (2 * g)) == v) = false := beq_false_of_ne (fun h => hv (congrArg Fin.val h).symm)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih (fun x hx => hl x (List.mem_cons_of_mem st hx)), hv]
  exact h1 (stepsAt g p) (fun st hst => by
    unfold stepsAt at hst; exact decide_eq_true_eq.mp (List.mem_filter.mp hst).2)

lemma outDeg_fwdArcsPrefix (g : ℕ) (v : Fin (2 * g)) :
    outDeg (fwdArcsPrefix g (2 * g)) v = (stepsAt g v.1).length := by
  unfold fwdArcsPrefix
  have haux : ∀ m : ℕ, m ≤ 2 * g →
      outDeg ((List.range m).flatMap (fwdArcsAt g)) v =
        if v.1 < m then (stepsAt g v.1).length else 0 := by
    intro m
    induction m with
    | zero => intro _; simp [outDeg]
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, outDeg_append,
        ih (by omega), outDeg_fwdArcsAt]
      by_cases hlt : v.1 < r
      · have hne : v.1 ≠ r := by omega
        have hlt' : v.1 < r + 1 := by omega
        simp [hlt, hne, hlt']
      · by_cases heq : v.1 = r
        · have hlt' : v.1 < r + 1 := by omega
          simp [hlt, heq, hlt']
        · have hlt' : ¬ (v.1 < r + 1) := by omega
          simp [hlt, heq, hlt']
  have h := haux (2 * g) le_rfl
  simpa [v.2] using h

lemma outDeg_arcsC_le (g : ℕ) (hg : 7 ≤ g) (fl : Bool) (v : Fin (2 * g)) :
    outDeg (arcsC g hg fl) v ≤ if v.1 % 2 = 0 then 3 else 5 := by
  rw [arcsC, outDeg_append, outDeg_fwdArcsPrefix, stepsAt_eq g v.1 hg v.2]
  -- Evaluate `outDeg (wrapArcs g hg fl) v` explicitly for the 8 wrap arcs
  have hwrap : outDeg (wrapArcs g hg fl) v =
      (if v.1 = 2 * g - 3 then 2 else 0) +
      (if v.1 = 2 * g - 2 then (if fl then 1 else 2) else 0) +
      (if v.1 = 2 * g - 1 then (if fl then 3 else 2) else 0) +
      (if v.1 = 1 then 1 else 0) +
      (if v.1 = 3 then 1 else 0) := by
    let wArc (k : Fin 8) : Fin (2 * g) × Fin (2 * g) :=
      let info := wrapInfo fl k.1
      let u : Fin (2 * g) := ⟨2 * g - 3 + info.2.1, by have h := (wrapInfo_bounds fl k.1).1; dsimp only [info]; omega⟩
      let w : Fin (2 * g) := ⟨info.2.2, by have h := (wrapInfo_bounds fl k.1).2; dsimp only [info]; omega⟩
      if info.1 then (w, u) else (u, w)
    have hout_cons : ∀ (e : Fin (2 * g) × Fin (2 * g)) (l : List (Fin (2 * g) × Fin (2 * g))),
        outDeg (e :: l) v = (if e.1.1 = v.1 then 1 else 0) + outDeg l v := by
      intro e l; unfold outDeg; simp only [List.filter_cons]
      by_cases h : e.1.1 = v.1
      · have hb : (e.1 == v) = true := beq_iff_eq.mpr (Fin.ext h)
        simp [h, hb, add_comm]
      · have hb : (e.1 == v) = false := beq_false_of_ne (fun heq => h (congrArg Fin.val heq))
        simp [h, hb]
    have hfr8 : List.finRange 8 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
        ⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩] := rfl
    have hw_eq : wrapArcs g hg fl = (List.finRange 8).map wArc := rfl
    rw [hw_eq, hfr8]
    simp only [List.map_cons, List.map_nil, hout_cons]
    have hnil : outDeg ([] : List (Fin (2 * g) × Fin (2 * g))) v = 0 := rfl
    rw [hnil, add_zero]
    have h0 : (wArc ⟨0, by omega⟩).1.1 = 2 * g - 3 := by simp [wArc, wrapInfo]
    have h1 : (wArc ⟨1, by omega⟩).1.1 = 2 * g - 3 := by simp [wArc, wrapInfo]
    have h2 : (wArc ⟨2, by omega⟩).1.1 = 2 * g - 2 := by simp [wArc, wrapInfo]; omega
    have h3 : (wArc ⟨3, by omega⟩).1.1 = if fl then 1 else 2 * g - 2 := by cases fl <;> simp [wArc, wrapInfo] <;> omega
    have h4 : (wArc ⟨4, by omega⟩).1.1 = 2 * g - 1 := by simp [wArc, wrapInfo]; omega
    have h5 : (wArc ⟨5, by omega⟩).1.1 = if fl then 2 * g - 1 else 1 := by cases fl <;> simp [wArc, wrapInfo] <;> omega
    have h6 : (wArc ⟨6, by omega⟩).1.1 = 2 * g - 1 := by simp [wArc, wrapInfo]; omega
    have h7 : (wArc ⟨7, by omega⟩).1.1 = 3 := by simp [wArc, wrapInfo]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    have h2if : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) + (if P then 1 else 0) = if P then 2 else 0 :=
      fun P _ => by split_ifs <;> rfl
    have h3if : ∀ (P : Prop) [Decidable P], (if P then 1 else 0) + (if P then 1 else 0) + (if P then 1 else 0) = if P then 3 else 0 :=
      fun P _ => by split_ifs <;> rfl
    rcases v with ⟨k, hk⟩
    cases fl
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha : (2 * g - 3 = k) ↔ (k = 2 * g - 3) := eq_comm
      have hb : (2 * g - 2 = k) ↔ (k = 2 * g - 2) := eq_comm
      have hc : (2 * g - 1 = k) ↔ (k = 2 * g - 1) := eq_comm
      have hd : (1 = k) ↔ (k = 1) := eq_comm
      have he : (3 = k) ↔ (k = 3) := eq_comm
      simp only [ha, hb, hc, hd, he]
      rw [← h2if (k = 2 * g - 3), ← h2if (k = 2 * g - 2), ← h2if (k = 2 * g - 1)]; ring
    · simp only [↓reduceIte]
      have ha : (2 * g - 3 = k) ↔ (k = 2 * g - 3) := eq_comm
      have hb : (2 * g - 2 = k) ↔ (k = 2 * g - 2) := eq_comm
      have hc : (2 * g - 1 = k) ↔ (k = 2 * g - 1) := eq_comm
      have hd : (1 = k) ↔ (k = 1) := eq_comm
      have he : (3 = k) ↔ (k = 3) := eq_comm
      simp only [ha, hb, hc, hd, he]
      rw [← h2if (k = 2 * g - 3), ← h3if (k = 2 * g - 1)]; ring
  rw [hwrap]
  rcases v with ⟨k, hk⟩
  dsimp only
  cases fl <;> split_ifs <;> simp <;> omega

lemma arcsC_covers_step (g : ℕ) (hg : 7 ≤ g) (fl : Bool) (a : Fin (2 * g)) (st : ℕ)
    (hst : (a.1 % 2 = 0 ∧ st ∈ ([1, 2, 3] : List ℕ)) ∨ (a.1 % 2 = 1 ∧ st ∈ ([1, 2, 3, 4] : List ℕ))) :
    let b : Fin (2 * g) := ⟨(a.1 + st) % (2 * g), Nat.mod_lt _ (by omega)⟩
    (a, b) ∈ arcsC g hg fl ∨ (b, a) ∈ arcsC g hg fl := by
  intro b
  by_cases hlt : a.1 + st < 2 * g
  · left
    rw [arcsC, List.mem_append]
    right
    rw [fwdArcsPrefix, List.mem_flatMap]
    refine ⟨a.1, List.mem_range.mpr a.2, ?_⟩
    rw [fwdArcsAt, List.mem_filterMap]
    refine ⟨st, ?_, ?_⟩
    · unfold stepsAt
      rw [List.mem_filter]
      refine ⟨?_, decide_eq_true hlt⟩
      rcases hst with ⟨he, hm⟩ | ⟨ho, hm⟩
      · simp [he, hm]
      · simp [show a.1 % 2 ≠ 0 by omega, hm]
    · rw [dif_pos ⟨a.2, hlt⟩]
      congr 1; exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt hlt).symm)
  · -- Wrap-around case: `a.1 + st ≥ 2 * g`, so `(a, b)` or `(b, a)` is one of the 8 `wrapArcs`!
    have hwrap_mem : ∀ k : Fin 8,
        let info := wrapInfo fl k.1
        let u : Fin (2 * g) := ⟨2 * g - 3 + info.2.1, by have h := (wrapInfo_bounds fl k.1).1; dsimp only [info]; omega⟩
        let v : Fin (2 * g) := ⟨info.2.2, by have h := (wrapInfo_bounds fl k.1).2; dsimp only [info]; omega⟩
        (u, v) ∈ wrapArcs g hg fl ∨ (v, u) ∈ wrapArcs g hg fl := by
      intro k
      have hm : (let info := wrapInfo fl k.1
          let u : Fin (2 * g) := ⟨2 * g - 3 + info.2.1, by have h := (wrapInfo_bounds fl k.1).1; dsimp only [info]; omega⟩
          let v : Fin (2 * g) := ⟨info.2.2, by have h := (wrapInfo_bounds fl k.1).2; dsimp only [info]; omega⟩
          if info.1 then (v, u) else (u, v)) ∈ wrapArcs g hg fl :=
        List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
      dsimp only at hm ⊢
      split_ifs at hm
      · exact Or.inr hm
      · exact Or.inl hm
    have hcases : (a.1 = 2 * g - 3 ∧ b.1 = 0) ∨ (a.1 = 2 * g - 3 ∧ b.1 = 1) ∨
        (a.1 = 2 * g - 2 ∧ b.1 = 0) ∨ (a.1 = 2 * g - 2 ∧ b.1 = 1) ∨
        (a.1 = 2 * g - 1 ∧ b.1 = 0) ∨ (a.1 = 2 * g - 1 ∧ b.1 = 1) ∨
        (a.1 = 2 * g - 1 ∧ b.1 = 2) ∨ (a.1 = 2 * g - 1 ∧ b.1 = 3) := by
      have hb_val : b.1 = a.1 + st - 2 * g := by
        show (a.1 + st) % (2 * g) = a.1 + st - 2 * g
        have hst4 : st ≤ 4 := by
          rcases hst with ⟨_, hm⟩ | ⟨_, hm⟩ <;> simp at hm <;> omega
        rw [Nat.mod_eq_sub_mod (by omega : 2 * g ≤ a.1 + st), Nat.mod_eq_of_lt (by omega)]
      rcases hst with ⟨he, hm⟩ | ⟨ho, hm⟩ <;> simp at hm <;> rcases hm with rfl | rfl | rfl | rfl <;> omega
    have hto_arcs : ∀ p : Fin (2 * g) × Fin (2 * g), p ∈ wrapArcs g hg fl → p ∈ arcsC g hg fl :=
      fun p hp => List.mem_append_left _ hp
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
        ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h := hwrap_mem ⟨0, by omega⟩; simp only [wrapInfo] at h
      have hau : a = ⟨2 * g - 3 + 0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hbv : b = ⟨0, by omega⟩ := Fin.ext hb
      rw [hau, hbv]; exact h.imp (hto_arcs _) (hto_arcs _)
    · have h := hwrap_mem ⟨1, by omega⟩; simp only [wrapInfo] at h
      have hau : a = ⟨2 * g - 3 + 0, by omega⟩ := Fin.ext (by dsimp; omega)
      have hbv : b = ⟨1, by omega⟩ := Fin.ext hb
      rw [hau, hbv]; exact h.imp (hto_arcs _) (hto_arcs _)
    · have h := hwrap_mem ⟨2, by omega⟩; simp only [wrapInfo] at h
      have hau : a = ⟨2 * g - 3 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hbv : b = ⟨0, by omega⟩ := Fin.ext hb
      rw [hau, hbv]; exact h.imp (hto_arcs _) (hto_arcs _)
    · have h := hwrap_mem ⟨3, by omega⟩; simp only [wrapInfo] at h
      have hau : a = ⟨2 * g - 3 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hbv : b = ⟨1, by omega⟩ := Fin.ext hb
      rw [hau, hbv]; exact h.imp (hto_arcs _) (hto_arcs _)
    · have h := hwrap_mem ⟨4, by omega⟩; simp only [wrapInfo] at h
      have hau : a = ⟨2 * g - 3 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hbv : b = ⟨0, by omega⟩ := Fin.ext hb
      rw [hau, hbv]; exact h.imp (hto_arcs _) (hto_arcs _)
    · have h := hwrap_mem ⟨5, by omega⟩; simp only [wrapInfo] at h
      have hau : a = ⟨2 * g - 3 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hbv : b = ⟨1, by omega⟩ := Fin.ext hb
      rw [hau, hbv]; exact h.imp (hto_arcs _) (hto_arcs _)
    · have h := hwrap_mem ⟨6, by omega⟩; simp only [wrapInfo] at h
      have hau : a = ⟨2 * g - 3 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hbv : b = ⟨2, by omega⟩ := Fin.ext hb
      rw [hau, hbv]; exact h.imp (hto_arcs _) (hto_arcs _)
    · have h := hwrap_mem ⟨7, by omega⟩; simp only [wrapInfo] at h
      have hau : a = ⟨2 * g - 3 + 2, by omega⟩ := Fin.ext (by dsimp; omega)
      have hbv : b = ⟨3, by omega⟩ := Fin.ext hb
      rw [hau, hbv]; exact h.imp (hto_arcs _) (hto_arcs _)

-- Linearity of `dpEvalList` over `insertGroup`, `mergeGroups`, and `groupedTree`

lemma stepPairFn_iter_add (k : ℕ) (f g : ℕ → ℤ) :
    stepPairFn^[k] (fun s => f s + g s) = fun s => stepPairFn^[k] f s + stepPairFn^[k] g s := by
  induction k generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [stepPairFn_add, ih]

lemma stepFn_zero (steps : List ℕ) (ex : ℤ) :
    stepFn steps ex (fun _ => 0) = fun _ => 0 := by
  funext s
  unfold stepFn
  refine Finset.sum_eq_zero fun t _ => ?_
  dsimp only
  split_ifs
  · rfl
  · refine List.sum_eq_zero ?_
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    rcases u with ⟨len, i1, i2, i3, i4⟩
    simp

lemma stepPairFn_iter_zero (k : ℕ) : stepPairFn^[k] (fun _ => 0) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    have h0 : stepPairFn (fun _ => 0) = fun _ => 0 := by
      unfold stepPairFn; rw [stepFn_zero, stepFn_zero]
    rw [h0, ih]

lemma applyEndFn_zero (e0 e1 e2 : ℤ) : applyEndFn e0 e1 e2 (fun _ => 0) = 0 := by
  unfold applyEndFn
  rw [stepFn_zero, stepFn_zero, stepFn_zero, stepFn_zero]

lemma insertGroup_lt_120 (ek : ℤ × ℤ × ℤ) (v : List (ℕ × ℤ))
    (gs : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)))
    (hv : ∀ p ∈ v, p.1 < 120) (hgs : ∀ q ∈ gs, ∀ p ∈ q.2, p.1 < 120) :
    ∀ q ∈ insertGroup ek v gs, ∀ p ∈ q.2, p.1 < 120 := by
  induction gs with
  | nil =>
    intro q hq
    unfold insertGroup at hq
    split_ifs at hq
    · cases hq
    · simp only [List.mem_singleton] at hq; rw [hq]; exact hv
  | cons r rs ih =>
    rcases r with ⟨ek', v'⟩
    have hr : ∀ p ∈ v', p.1 < 120 := hgs (ek', v') List.mem_cons_self
    have hrs : ∀ q ∈ rs, ∀ p ∈ q.2, p.1 < 120 := fun q hq => hgs q (List.mem_cons_of_mem _ hq)
    intro q hq
    unfold insertGroup at hq
    by_cases h1 : (ek == ek') = true
    · simp only [h1, ↓reduceIte] at hq
      by_cases h2 : (addSparse v' v).isEmpty = true
      · simp only [h2, ↓reduceIte] at hq; exact hrs q hq
      · simp only [h2, ↓reduceIte] at hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact addSparse_lt_120 hr hv
        · exact hrs q hq'
    · simp only [h1, ↓reduceIte] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hr
      · exact ih hrs q hq'

lemma mergeGroups_lt_120 (g1 g2 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ)))
    (h1 : ∀ q ∈ g1, ∀ p ∈ q.2, p.1 < 120) (h2 : ∀ q ∈ g2, ∀ p ∈ q.2, p.1 < 120) :
    ∀ q ∈ mergeGroups g1 g2, ∀ p ∈ q.2, p.1 < 120 := by
  unfold mergeGroups
  induction g2 generalizing g1 with
  | nil => exact h1
  | cons r rs ih =>
    simp only [List.foldl_cons]
    exact ih _ (insertGroup_lt_120 r.1 r.2 g1 (h2 r List.mem_cons_self) h1)
      (fun q hq => h2 q (List.mem_cons_of_mem r hq))

lemma groupedTree_lt_120 (fl : Bool) (d lo : ℕ) :
    ∀ q ∈ groupedTree fl d lo, ∀ p ∈ q.2, p.1 < 120 := by
  induction d generalizing lo with
  | zero =>
    unfold groupedTree
    exact insertGroup_lt_120 _ _ [] (stepSparse_lt_120 _ _ _) (fun _ h => nomatch h)
  | succ r ih =>
    unfold groupedTree
    exact mergeGroups_lt_120 _ _ (ih lo) (ih (lo + 2 ^ r))

lemma dpEvalList_insertGroup (ek : ℤ × ℤ × ℤ) (v : List (ℕ × ℤ))
    (gs : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ))) (g : ℕ)
    (hv : ∀ p ∈ v, p.1 < 120) (hgs : ∀ q ∈ gs, ∀ p ∈ q.2, p.1 < 120) :
    dpEvalList (insertGroup ek v gs) g =
      dpEvalList gs g + applyEndFn ek.1 ek.2.1 ek.2.2 (stepPairFn^[g - 4] (getSparse v)) := by
  have heval : ∀ (e : ℤ × ℤ × ℤ) (w : List (ℕ × ℤ)), (∀ p ∈ w, p.1 < 120) →
      applyEndS e.1 e.2.1 e.2.2 (iterPairS (g - 4) w) =
        applyEndFn e.1 e.2.1 e.2.2 (stepPairFn^[g - 4] (getSparse w)) := by
    intro e w hw
    rw [applyEndS_eq_fn _ _ _ _ (iterPairS_lt_120 _ _ hw), iterPairS_getSparse _ _ hw]
  induction gs with
  | nil =>
    unfold insertGroup
    by_cases hemp : v.isEmpty = true
    · simp only [hemp, ↓reduceIte, dpEvalList, List.foldl_nil]
      have hvnil : v = [] := List.isEmpty_iff.mp hemp
      subst hvnil
      have h0 : getSparse [] = fun _ => 0 := rfl
      rw [h0, stepPairFn_iter_zero, applyEndFn_zero, zero_add]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte, dpEvalList, List.foldl_cons, List.foldl_nil,
        zero_add, heval ek v hv]
  | cons r rs ih =>
    rcases r with ⟨ek', v'⟩
    have hr : ∀ p ∈ v', p.1 < 120 := hgs (ek', v') List.mem_cons_self
    have hrs : ∀ q ∈ rs, ∀ p ∈ q.2, p.1 < 120 := fun q hq => hgs q (List.mem_cons_of_mem _ hq)
    have hcons : ∀ (x : (ℤ × ℤ × ℤ) × List (ℕ × ℤ)) (xs : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ))),
        dpEvalList (x :: xs) g =
          applyEndS x.1.1 x.1.2.1 x.1.2.2 (iterPairS (g - 4) x.2) + dpEvalList xs g := by
      intro x xs
      conv_lhs => unfold dpEvalList
      simp only [List.foldl_cons, zero_add]
      exact dpEvalList_foldl_add xs g _
    unfold insertGroup
    by_cases h1 : (ek == ek') = true
    · have heq : ek = ek' := beq_iff_eq.mp h1
      subst heq
      simp only [h1, ↓reduceIte]
      by_cases h2 : (addSparse v' v).isEmpty = true
      · simp only [h2, ↓reduceIte, hcons]
        have hnil : addSparse v' v = [] := List.isEmpty_iff.mp h2
        have hsum0 : (fun s => getSparse v' s + getSparse v s) = fun _ => 0 := by
          funext s; rw [← getSparse_addSparse, hnil]; rfl
        have hadd := applyEndFn_add ek.1 ek.2.1 ek.2.2 (stepPairFn^[g - 4] (getSparse v'))
          (stepPairFn^[g - 4] (getSparse v))
        rw [← stepPairFn_iter_add, hsum0, stepPairFn_iter_zero, applyEndFn_zero] at hadd
        rw [heval ek v' hr]
        omega
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, hcons]
        rw [heval ek (addSparse v' v) (addSparse_lt_120 hr hv), heval ek v' hr]
        have hget : getSparse (addSparse v' v) = fun s => getSparse v' s + getSparse v s :=
          funext (getSparse_addSparse v' v)
        rw [hget, stepPairFn_iter_add, applyEndFn_add]
        ring
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, hcons, ih hrs]
      ring

lemma dpEvalList_mergeGroups (g1 g2 : List ((ℤ × ℤ × ℤ) × List (ℕ × ℤ))) (g : ℕ)
    (h1 : ∀ q ∈ g1, ∀ p ∈ q.2, p.1 < 120) (h2 : ∀ q ∈ g2, ∀ p ∈ q.2, p.1 < 120) :
    dpEvalList (mergeGroups g1 g2) g = dpEvalList g1 g + dpEvalList g2 g := by
  unfold mergeGroups
  induction g2 generalizing g1 with
  | nil => simp [dpEvalList]
  | cons r rs ih =>
    have hr : ∀ p ∈ r.2, p.1 < 120 := h2 r List.mem_cons_self
    have hrs : ∀ q ∈ rs, ∀ p ∈ q.2, p.1 < 120 := fun q hq => h2 q (List.mem_cons_of_mem r hq)
    have hcons : dpEvalList (r :: rs) g =
        applyEndS r.1.1 r.1.2.1 r.1.2.2 (iterPairS (g - 4) r.2) + dpEvalList rs g := by
      conv_lhs => unfold dpEvalList
      simp only [List.foldl_cons, zero_add]
      exact dpEvalList_foldl_add rs g _
    simp only [List.foldl_cons]
    rw [ih _ (insertGroup_lt_120 r.1 r.2 g1 hr h1) hrs,
        dpEvalList_insertGroup r.1 r.2 g1 g hr h1, hcons,
        applyEndS_eq_fn _ _ _ _ (iterPairS_lt_120 _ _ hr), iterPairS_getSparse _ _ hr]
    ring

lemma vStartMaskS_lt_120 (fl : Bool) (m : ℕ) : ∀ p ∈ vStartMaskS fl m, p.1 < 120 :=
  stepSparse_lt_120 _ _ _

lemma dpEvalList_groupedTree (fl : Bool) (d lo g : ℕ) :
    dpEvalList (groupedTree fl d lo) g =
      ∑ j ∈ Finset.range (2 ^ d),
        let m := lo + j
        applyEndFn (endEx fl m 0) (endEx fl m 1) (endEx fl m 2)
          (stepPairFn^[g - 4] (getSparse (vStartMaskS fl m))) := by
  induction d generalizing lo with
  | zero =>
    simp only [groupedTree, pow_zero, Finset.range_one, Finset.sum_singleton, add_zero]
    rw [dpEvalList_insertGroup _ _ [] g (vStartMaskS_lt_120 fl lo) (fun _ h => nomatch h)]
    simp [dpEvalList]
  | succ r ih =>
    rw [groupedTree, dpEvalList_mergeGroups _ _ g (groupedTree_lt_120 fl r lo)
        (groupedTree_lt_120 fl r (lo + 2 ^ r)), ih lo, ih (lo + 2 ^ r)]
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    rw [hpow, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [add_assoc]

lemma dpEvalS_eq_sum_masks (g : ℕ) (fl : Bool) :
    dpEvalS g fl =
      ∑ m : Fin 256,
        applyEndFn (endEx fl m.1 0) (endEx fl m.1 1) (endEx fl m.1 2)
          (stepPairFn^[g - 4] (getSparse (vStartMaskS fl m.1))) := by
  unfold dpEvalS groupedStarts
  rw [dpEvalList_groupedTree]
  have h256 : (2 ^ 8 : ℕ) = 256 := by norm_num
  rw [h256]
  refine Finset.sum_bij (fun j hj => (⟨j, Finset.mem_range.mp hj⟩ : Fin 256))
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => congrArg Fin.val h)
    (fun m _ => ⟨m.1, Finset.mem_range.mpr m.2, Fin.ext rfl⟩)
    (fun j _ => by simp)

-- Helper: splitting `subArcs (l1 ++ l2) b`
lemma eulerianDiff_append {n : ℕ} (l1 l2 : List (Fin n × Fin n)) :
    eulerianDiff (l1 ++ l2) =
      ∑ b1 : Fin l1.length → Bool,
        (-1 : ℤ) ^ (subArcs l1 b1).length *
          ∑ b2 : Fin l2.length → Bool,
            if (∀ v : Fin n,
                inDeg (subArcs l2 b2) v + inDeg (subArcs l1 b1) v =
                outDeg (subArcs l2 b2) v + outDeg (subArcs l1 b1) v)
            then (-1 : ℤ) ^ (subArcs l2 b2).length else 0 := by
  classical
  let e : ((Fin l1.length → Bool) × (Fin l2.length → Bool)) ≃ (Fin (l1 ++ l2).length → Bool) :=
    { toFun := fun p k =>
        if hk : k.1 < l1.length then p.1 ⟨k.1, hk⟩
        else p.2 ⟨k.1 - l1.length, by
          have hk2 : k.1 < l1.length + l2.length := by simpa [List.length_append] using k.2
          omega⟩
      invFun := fun b =>
        (fun i => b ⟨i.1, by rw [List.length_append]; omega⟩,
         fun j => b ⟨l1.length + j.1, by rw [List.length_append]; omega⟩)
      left_inv := by
        rintro ⟨b1, b2⟩
        apply Prod.ext
        · funext i; simp [i.2]
        · funext j; simp
      right_inv := by
        intro b
        funext k
        by_cases hk : k.1 < l1.length
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  unfold eulerianDiff
  rw [← Fintype.sum_equiv e (fun p =>
      let H := subArcs (l1 ++ l2) (e p)
      if (∀ v : Fin n, inDeg H v = outDeg H v) then (-1 : ℤ) ^ H.length else 0)
    _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b2 _ => ?_
  have hsub_eq : subArcs (l1 ++ l2) (e (b1, b2)) = subArcs l1 b1 ++ subArcs l2 b2 := by
    unfold subArcs
    have hsplit : List.finRange (l1 ++ l2).length =
        (List.finRange l1.length).map (fun i => ⟨i.1, by rw [List.length_append]; omega⟩) ++
        (List.finRange l2.length).map (fun j => ⟨l1.length + j.1, by rw [List.length_append]; omega⟩) := by
      apply List.ext_getElem
      · simp [List.length_append]
      · intro r h1 h2
        rw [List.getElem_finRange]
        by_cases hr : r < l1.length
        · rw [List.getElem_append_left (by simp [hr])]; simp [hr]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
          ext; dsimp; omega
    rw [hsplit, List.filter_append, List.map_append]
    congr 1
    · rw [List.filter_map, List.map_map]
      have hfilt : ((fun k : Fin (l1 ++ l2).length => e (b1, b2) k) ∘
          fun i : Fin l1.length => (⟨i.1, by rw [List.length_append]; omega⟩ : Fin (l1 ++ l2).length)) = b1 := by
        funext i; simp [e, i.2]
      rw [hfilt]
      refine List.map_congr_left fun i _ => ?_
      simp [List.getElem_append_left i.2]
    · rw [List.filter_map, List.map_map]
      have hfilt : ((fun k : Fin (l1 ++ l2).length => e (b1, b2) k) ∘
          fun j : Fin l2.length => (⟨l1.length + j.1, by rw [List.length_append]; omega⟩ : Fin (l1 ++ l2).length)) = b2 := by
        funext j; simp [e]
      rw [hfilt]
      refine List.map_congr_left fun j _ => ?_
      simp [List.getElem_append_right (Nat.le_add_right l1.length j.1)]
  dsimp only
  rw [hsub_eq, List.length_append, pow_add]
  have hiff : (∀ v : Fin n, inDeg (subArcs l1 b1 ++ subArcs l2 b2) v =
      outDeg (subArcs l1 b1 ++ subArcs l2 b2) v) ↔
      (∀ v : Fin n, inDeg (subArcs l2 b2) v + inDeg (subArcs l1 b1) v =
        outDeg (subArcs l2 b2) v + outDeg (subArcs l1 b1) v) := by
    simp only [inDeg_append, outDeg_append, add_comm]
  by_cases h : ∀ v : Fin n, inDeg (subArcs l2 b2) v + inDeg (subArcs l1 b1) v =
      outDeg (subArcs l2 b2) v + outDeg (subArcs l1 b1) v
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hh => h (hiff.mp hh)), if_neg h, mul_zero]

-- Exact prefix DP function `dpPrefix g ex p` and balance invariant for `fwdArcsPrefix g p`
def dpPrefix (g : ℕ) (ex : ℕ → ℤ) : ℕ → (ℕ → ℤ)
  | 0 => fun s => if s == 0 then 1 else 0
  | p + 1 => stepFn (stepsAt g p) (ex p) (dpPrefix g ex p)

lemma stepFn_scale (steps : List ℕ) (ex : ℤ) (c : ℤ) (f : ℕ → ℤ) :
    stepFn steps ex (fun s => c * f s) = fun s => c * stepFn steps ex f s := by
  funext s
  unfold stepFn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  dsimp only
  split_ifs
  · simp
  · clear * -
    induction subTuples steps with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
      split_ifs <;> ring

lemma inDeg_fwdArcsPrefix_bounds (g p : ℕ) (hp : p ≤ 2 * g)
    (b : Fin (fwdArcsPrefix g p).length → Bool) :
    let H := subArcs (fwdArcsPrefix g p) b
    let inAt (r : ℕ) : ℕ := if hr : r < 2 * g then inDeg H ⟨r, hr⟩ else 0
    (∀ r, p + 4 ≤ r → inAt r = 0) ∧
    (inAt p ≤ 4 ∧ inAt (p + 1) ≤ 3 ∧ inAt (p + 2) ≤ 2 ∧ inAt (p + 3) ≤ 1) ∧
    (∀ q : Fin (2 * g), p ≤ q.1 → outDeg H q = 0) := by
  -- Every arc `(u, v)` in `fwdArcsPrefix g p` has `u.1 < p`, `v.1 ≤ u.1 + 4`, and is unique per `(u, v)`!
  -- Actually `H` is a sublist of `fwdArcsPrefix g p`, so `inDeg H v ≤ inDeg (fwdArcsPrefix g p) v`
  -- and `outDeg H v ≤ outDeg (fwdArcsPrefix g p) v`!
  have hsub_le_in : ∀ (l : List (Fin (2 * g) × Fin (2 * g))) (b : Fin l.length → Bool) (v : Fin (2 * g)),
      inDeg (subArcs l b) v ≤ inDeg l v := by
    intro l b v
    unfold inDeg subArcs
    have hmap : l = (List.finRange l.length).map (fun k => l[k.1]'k.2) := by
      apply List.ext_getElem <;> simp
    conv_rhs => rw [hmap]
    rw [List.filter_map, List.length_map, List.filter_map, List.length_map]
    have hsub : (((List.finRange l.length).filter fun k => b k).filter
        ((fun e : Fin (2 * g) × Fin (2 * g) => e.2 == v) ∘ fun k => l[k.1]'k.2)).Sublist
        ((List.finRange l.length).filter
        ((fun e : Fin (2 * g) × Fin (2 * g) => e.2 == v) ∘ fun k => l[k.1]'k.2)) :=
      (List.filter_sublist).filter _
    exact hsub.length_le
  have hsub_le_out : ∀ (l : List (Fin (2 * g) × Fin (2 * g))) (b : Fin l.length → Bool) (v : Fin (2 * g)),
      outDeg (subArcs l b) v ≤ outDeg l v := by
    intro l b v
    unfold outDeg subArcs
    have hmap : l = (List.finRange l.length).map (fun k => l[k.1]'k.2) := by
      apply List.ext_getElem <;> simp
    conv_rhs => rw [hmap]
    rw [List.filter_map, List.length_map, List.filter_map, List.length_map]
    have hsub : (((List.finRange l.length).filter fun k => b k).filter
        ((fun e : Fin (2 * g) × Fin (2 * g) => e.1 == v) ∘ fun k => l[k.1]'k.2)).Sublist
        ((List.finRange l.length).filter
        ((fun e : Fin (2 * g) × Fin (2 * g) => e.1 == v) ∘ fun k => l[k.1]'k.2)) :=
      (List.filter_sublist).filter _
    exact hsub.length_le
  have hin_at : ∀ (q : ℕ) (v : Fin (2 * g)),
      inDeg (fwdArcsAt g q) v ≤ if q < v.1 ∧ v.1 ≤ q + 4 then 1 else 0 := by
    intro q v
    unfold inDeg fwdArcsAt
    by_cases hrange : q < v.1 ∧ v.1 ≤ q + 4
    · rw [if_pos hrange]
      have hsub : (stepsAt g q).Nodup := by
        unfold stepsAt
        refine List.Nodup.filter _ ?_
        split_ifs <;> decide
      have hle1 : ∀ l : List ℕ, l.Nodup →
          ((l.filterMap fun st =>
            if h : q < 2 * g ∧ q + st < 2 * g then
              some ((⟨q, h.1⟩ : Fin (2 * g)), (⟨q + st, h.2⟩ : Fin (2 * g)))
            else none).filter
            fun e => e.2 == v).length ≤ 1 := by
        intro l hnd
        induction l with
        | nil => simp
        | cons a as iha =>
          have hnd_cons := List.nodup_cons.mp hnd
          simp only [List.filterMap_cons]
          split_ifs with h1
          · simp only [List.filter_cons]
            by_cases hv : q + a = v.1
            · have hbeq : ((⟨q + a, h1.2⟩ : Fin (2 * g)) == v) = true := beq_iff_eq.mpr (Fin.ext hv)
              rw [if_pos hbeq]
              have hzero : ((as.filterMap fun st =>
                  if h : q < 2 * g ∧ q + st < 2 * g then
                    some ((⟨q, h.1⟩ : Fin (2 * g)), (⟨q + st, h.2⟩ : Fin (2 * g)))
                  else none).filter
                  fun e => e.2 == v).length = 0 := by
                rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                intro e he
                rw [List.mem_filterMap] at he
                obtain ⟨st, hst_mem, hst_eq⟩ := he
                split_ifs at hst_eq
                · cases hst_eq
                  simp only [beq_iff_eq, Fin.ext_iff]
                  intro heq
                  exact hnd_cons.1 ((show a = st by omega) ▸ hst_mem)
              simp [hzero]
            · have hbeq : ((⟨q + a, h1.2⟩ : Fin (2 * g)) == v) = false :=
                beq_false_of_ne (fun h => hv (congrArg Fin.val h))
              rw [if_neg (by simp [hbeq])]
              exact iha hnd_cons.2
          · exact iha hnd_cons.2
      exact hle1 (stepsAt g q) hsub
    · rw [if_neg hrange, Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he
      rw [List.mem_filterMap] at he
      obtain ⟨st, hst_mem, hst_eq⟩ := he
      have hst_bd : 1 ≤ st ∧ st ≤ 4 := by
        unfold stepsAt at hst_mem
        have hm := (List.mem_filter.mp hst_mem).1
        split_ifs at hm <;> simp at hm <;> omega
      split_ifs at hst_eq
      · cases hst_eq
        simp only [beq_iff_eq, Fin.ext_iff]
        omega
  have hin_pref : ∀ (m : ℕ) (v : Fin (2 * g)),
      inDeg (fwdArcsPrefix g m) v ≤
        ((Finset.range m).filter fun q => q < v.1 ∧ v.1 ≤ q + 4).card := by
    intro m v
    unfold fwdArcsPrefix
    induction m with
    | zero => simp [inDeg]
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, inDeg_append,
          Finset.range_add_one, Finset.filter_insert]
      have hstep := hin_at r v
      by_cases h : r < v.1 ∧ v.1 ≤ r + 4
      · rw [if_pos h] at hstep ⊢
        rw [Finset.card_insert_of_notMem (by simp)]
        omega
      · rw [if_neg h] at hstep ⊢
        omega
  have hout_pref : ∀ (m : ℕ) (v : Fin (2 * g)), m ≤ v.1 → outDeg (fwdArcsPrefix g m) v = 0 := by
    intro m v hmv
    unfold fwdArcsPrefix
    induction m with
    | zero => simp [outDeg]
    | succ r ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, outDeg_append,
          ih (by omega), outDeg_fwdArcsAt]
      have hne : v.1 ≠ r := by omega
      simp [hne]
  dsimp only
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    split_ifs with hrg
    · have h1 := hsub_le_in (fwdArcsPrefix g p) b ⟨r, hrg⟩
      have h2 := hin_pref p ⟨r, hrg⟩
      have hemp : ((Finset.range p).filter fun q => q < r ∧ r ≤ q + 4) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_range] at hq
        omega
      rw [hemp, Finset.card_empty] at h2
      omega
    · rfl
  · split_ifs with hrg
    · have h1 := (hsub_le_in (fwdArcsPrefix g p) b ⟨p, hrg⟩).trans (hin_pref p ⟨p, hrg⟩)
      dsimp only at h1
      have hsub : (Finset.range p).filter (fun q => q < p ∧ p ≤ q + 4) ⊆ Finset.Ico (p - 4) p := by
        intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq
        rw [Finset.mem_Ico]; omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hle; omega
    · omega
  · split_ifs with hrg
    · have h1 := (hsub_le_in (fwdArcsPrefix g p) b ⟨p + 1, hrg⟩).trans (hin_pref p ⟨p + 1, hrg⟩)
      dsimp only at h1
      have hsub : (Finset.range p).filter (fun q => q < p + 1 ∧ p + 1 ≤ q + 4) ⊆ Finset.Ico (p - 3) p := by
        intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq
        rw [Finset.mem_Ico]; omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hle; omega
    · omega
  · split_ifs with hrg
    · have h1 := (hsub_le_in (fwdArcsPrefix g p) b ⟨p + 2, hrg⟩).trans (hin_pref p ⟨p + 2, hrg⟩)
      dsimp only at h1
      have hsub : (Finset.range p).filter (fun q => q < p + 2 ∧ p + 2 ≤ q + 4) ⊆ Finset.Ico (p - 2) p := by
        intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq
        rw [Finset.mem_Ico]; omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hle; omega
    · omega
  · split_ifs with hrg
    · have h1 := (hsub_le_in (fwdArcsPrefix g p) b ⟨p + 3, hrg⟩).trans (hin_pref p ⟨p + 3, hrg⟩)
      dsimp only at h1
      have hsub : (Finset.range p).filter (fun q => q < p + 3 ∧ p + 3 ≤ q + 4) ⊆ Finset.Ico (p - 1) p := by
        intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq
        rw [Finset.mem_Ico]; omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Ico] at hle; omega
    · omega
  · intro q hq
    have h1 := hsub_le_out (fwdArcsPrefix g p) b q
    have h2 := hout_pref p q hq
    omega

-- Exact prefix invariant: `dpPrefix g ex p s` = sum over balanced sub-selections of `fwdArcsPrefix g p`
lemma dpPrefix_eq_sum (g : ℕ) (hg : 7 ≤ g) (ex : ℕ → ℤ) (p : ℕ) (hp : p ≤ 2 * g) (s : ℕ) :
    dpPrefix g ex p s =
      ∑ b : Fin (fwdArcsPrefix g p).length → Bool,
        let H := subArcs (fwdArcsPrefix g p) b
        let inAt (r : ℕ) : ℕ := if hr : r < 2 * g then inDeg H ⟨r, hr⟩ else 0
        if (∀ q : Fin (2 * g), q.1 < p → (inDeg H q : ℤ) + ex q.1 = (outDeg H q : ℤ)) ∧
           encS (inAt p) (inAt (p + 1)) (inAt (p + 2)) (inAt (p + 3)) = s
        then (-1 : ℤ) ^ H.length else 0 := by
  classical
  induction p generalizing s with
  | zero =>
    unfold dpPrefix
    have hnil : fwdArcsPrefix g 0 = [] := rfl
    have hlen : (fwdArcsPrefix g 0).length = 0 := rfl
    have huniq : ∀ b : Fin (fwdArcsPrefix g 0).length → Bool,
        subArcs (fwdArcsPrefix g 0) b = [] := fun b =>
      List.eq_nil_of_length_eq_zero (by
        have hle : (subArcs (fwdArcsPrefix g 0) b).length ≤ (fwdArcsPrefix g 0).length := by
          unfold subArcs; rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
        omega)
    rw [Fintype.sum_eq_single (fun i => (Nat.not_lt_zero i.1 (by simpa [hlen] using i.2)).elim)]
    · simp only [huniq, inDeg, List.filter_nil, List.length_nil, dite_eq_ite, ite_self,
        Nat.not_lt_zero, false_implies, implies_true, true_and, encS, mul_zero, add_zero, pow_zero]
      by_cases hs : s = 0
      · subst hs; simp
      · have hbf : (s == 0) = false := beq_false_of_ne hs
        have hns : ¬ (0 = s) := Ne.symm hs
        simp [hbf, hns]
    · intro b _
      exfalso; apply ‹b ≠ _›
      funext i; exact (Nat.not_lt_zero i.1 (by simpa [hlen] using i.2)).elim
  | succ r ih =>
    have hr : r < 2 * g := by omega
    rw [dpPrefix]
    -- Split `fwdArcsPrefix g (r + 1) = fwdArcsPrefix g r ++ fwdArcsAt g r`
    have happ : fwdArcsPrefix g (r + 1) = fwdArcsPrefix g r ++ fwdArcsAt g r := by
      unfold fwdArcsPrefix; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    -- Reindex RHS sum by `(b_prev, b_now)` where `b_now : Fin (fwdArcsAt g r).length → Bool`
    let l1 := fwdArcsPrefix g r
    let l2 := fwdArcsAt g r
    have hlen_app : (fwdArcsPrefix g (r + 1)).length = (l1 ++ l2).length := by rw [happ]
    let e : ((Fin l1.length → Bool) × (Fin l2.length → Bool)) ≃
        (Fin (fwdArcsPrefix g (r + 1)).length → Bool) :=
      { toFun := fun p k =>
          if hk : k.1 < l1.length then p.1 ⟨k.1, hk⟩
          else p.2 ⟨k.1 - l1.length, by
            have hk2 : k.1 < (l1 ++ l2).length := hlen_app ▸ k.2
            rw [List.length_append] at hk2
            omega⟩
        invFun := fun b =>
          (fun i => b ⟨i.1, by rw [hlen_app, List.length_append]; omega⟩,
           fun j => b ⟨l1.length + j.1, by rw [hlen_app, List.length_append]; omega⟩)
        left_inv := by rintro ⟨b1, b2⟩; apply Prod.ext <;> (funext i; simp [i.2])
        right_inv := by
          intro b; funext k
          by_cases hk : k.1 < l1.length
          · simp [hk]
          · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp; omega }
    have hsub_eq : ∀ b1 b2, subArcs (fwdArcsPrefix g (r + 1)) (e (b1, b2)) =
        subArcs l1 b1 ++ subArcs l2 b2 := by
      intro b1 b2
      -- Proof identical to `eulerianDiff_append`
      have hcast : ∀ (la lb : List (Fin (2 * g) × Fin (2 * g))) (hab : la = lb)
          (ba : Fin la.length → Bool),
          subArcs la ba = subArcs lb (fun k => ba ⟨k.1, by rw [hab]; exact k.2⟩) := by
        rintro la _ rfl ba; rfl
      rw [hcast (fwdArcsPrefix g (r + 1)) (l1 ++ l2) happ]
      unfold subArcs
      have hsplit : List.finRange (l1 ++ l2).length =
          (List.finRange l1.length).map (fun i => ⟨i.1, by rw [List.length_append]; omega⟩) ++
          (List.finRange l2.length).map (fun j => ⟨l1.length + j.1, by rw [List.length_append]; omega⟩) := by
        apply List.ext_getElem
        · simp [List.length_append]
        · intro k h1 h2
          rw [List.getElem_finRange]
          by_cases hk : k < l1.length
          · rw [List.getElem_append_left (by simp [hk])]; simp [hk]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange]
            ext; dsimp; omega
      rw [hsplit, List.filter_append, List.map_append]
      congr 1
      · rw [List.filter_map, List.map_map]
        have hfilt : ((fun k : Fin (l1 ++ l2).length => e (b1, b2) ⟨k.1, by rw [happ]; exact k.2⟩) ∘
            fun i : Fin l1.length => (⟨i.1, by rw [List.length_append]; omega⟩ : Fin (l1 ++ l2).length)) = b1 := by
          funext i; simp [e, i.2]
        rw [hfilt]
        refine List.map_congr_left fun i _ => ?_
        simp [List.getElem_append_left i.2]
      · rw [List.filter_map, List.map_map]
        have hfilt : ((fun k : Fin (l1 ++ l2).length => e (b1, b2) ⟨k.1, by rw [happ]; exact k.2⟩) ∘
            fun j : Fin l2.length => (⟨l1.length + j.1, by rw [List.length_append]; omega⟩ : Fin (l1 ++ l2).length)) = b2 := by
          funext j; simp [e]
        rw [hfilt]
        refine List.map_congr_left fun j _ => ?_
        simp [List.getElem_append_right (Nat.le_add_right l1.length j.1)]
    -- Helper: sum over `Fin (e :: l).length → Bool` splits into `e` excluded + `e` included
    have hsum_cons : ∀ {m : ℕ} (e0 : Fin m × Fin m) (l : List (Fin m × Fin m))
        (G : List (Fin m × Fin m) → ℤ),
        (∑ b : Fin (e0 :: l).length → Bool, G (subArcs (e0 :: l) b)) =
          ∑ b : Fin l.length → Bool, (G (subArcs l b) + G (e0 :: subArcs l b)) := by
      intro m e0 l G
      let eqv : (Bool × (Fin l.length → Bool)) ≃ (Fin (e0 :: l).length → Bool) :=
        { toFun := fun p k =>
            match k with
            | ⟨0, _⟩ => p.1
            | ⟨j + 1, hj⟩ => p.2 ⟨j, by simpa using hj⟩
          invFun := fun b => (b ⟨0, by simp⟩, fun j => b ⟨j.1 + 1, by simpa using j.2⟩)
          left_inv := by rintro ⟨b0, bl⟩; apply Prod.ext rfl; funext j; rfl
          right_inv := by intro b; funext ⟨k, hk⟩; cases k <;> rfl }
      rw [← Fintype.sum_equiv eqv (fun p => G (subArcs (e0 :: l) (eqv p))) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun bl _ => ?_
      rw [Fintype.sum_bool, add_comm]
      have hsub_cons : ∀ b0 : Bool,
          subArcs (e0 :: l) (eqv (b0, bl)) = if b0 then e0 :: subArcs l bl else subArcs l bl := by
        intro b0
        unfold subArcs
        simp only [List.length_cons, List.finRange_succ, List.filter_cons, List.map_cons]
        have htail :
            (((List.finRange l.length).map Fin.succ).filter fun k => eqv (b0, bl) k).map
              (fun k => (e0 :: l)[k.1]'k.2) =
            ((List.finRange l.length).filter fun j => bl j).map (fun j => l[j.1]'j.2) := by
          rw [List.filter_map, List.map_map]
          rfl
        cases b0
        · simp only [eqv, Bool.false_eq_true, ↓reduceIte]; exact htail
        · simp only [eqv, ↓reduceIte, List.map_cons]; exact congrArg (e0 :: ·) htail
      rw [hsub_cons false, hsub_cons true]
      simp
    have hsum_nil : ∀ {m : ℕ} (G : List (Fin m × Fin m) → ℤ),
        (∑ b : Fin ([] : List (Fin m × Fin m)).length → Bool, G (subArcs [] b)) = G [] := by
      intro m G
      rw [Fintype.sum_eq_single (fun i => (Nat.not_lt_zero i.1 i.2).elim)]
      · rfl
      · intro b _; exfalso; apply ‹b ≠ _›; funext i; exact (Nat.not_lt_zero i.1 i.2).elim
    have hsum_1 : ∀ {m : ℕ} (e0 : Fin m × Fin m) (G : List (Fin m × Fin m) → ℤ),
        (∑ b : Fin ([e0] : List (Fin m × Fin m)).length → Bool, G (subArcs [e0] b)) =
          G [] + G [e0] := fun e0 G => by
      rw [hsum_cons e0 [] G, hsum_nil (fun H => G H + G (e0 :: H))]
    have hsum_2 : ∀ {m : ℕ} (e0 e1 : Fin m × Fin m) (G : List (Fin m × Fin m) → ℤ),
        (∑ b : Fin ([e0, e1] : List (Fin m × Fin m)).length → Bool, G (subArcs [e0, e1] b)) =
          G [] + G [e0] + G [e1] + G [e0, e1] := fun e0 e1 G => by
      rw [hsum_cons e0 [e1] G, hsum_1 e1 (fun H => G H + G (e0 :: H))]; ring
    have hsum_3 : ∀ {m : ℕ} (e0 e1 e2 : Fin m × Fin m) (G : List (Fin m × Fin m) → ℤ),
        (∑ b : Fin ([e0, e1, e2] : List (Fin m × Fin m)).length → Bool, G (subArcs [e0, e1, e2] b)) =
          G [] + G [e0] + G [e1] + G [e2] +
          G [e0, e1] + G [e0, e2] + G [e1, e2] + G [e0, e1, e2] := fun e0 e1 e2 G => by
      rw [hsum_cons e0 [e1, e2] G, hsum_2 e1 e2 (fun H => G H + G (e0 :: H))]; ring
    have hsum_4 : ∀ {m : ℕ} (e0 e1 e2 e3 : Fin m × Fin m) (G : List (Fin m × Fin m) → ℤ),
        (∑ b : Fin ([e0, e1, e2, e3] : List (Fin m × Fin m)).length → Bool, G (subArcs [e0, e1, e2, e3] b)) =
          G [] + G [e0] + G [e1] + G [e2] + G [e3] +
          G [e0, e1] + G [e0, e2] + G [e0, e3] + G [e1, e2] + G [e1, e3] + G [e2, e3] +
          G [e0, e1, e2] + G [e0, e1, e3] + G [e0, e2, e3] + G [e1, e2, e3] + G [e0, e1, e2, e3] :=
      fun e0 e1 e2 e3 G => by
      rw [hsum_cons e0 [e1, e2, e3] G, hsum_3 e1 e2 e3 (fun H => G H + G (e0 :: H))]; ring
    -- Evaluate `sum` over `b2 : Fin l2.length → Bool` of any function of `(H2.length, inAt2 (r+1..r+4))`
    have hsum_l2 : ∀ (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ),
        (∑ b2 : Fin l2.length → Bool,
          let H2 := subArcs l2 b2
          let inAt2 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H2 ⟨j, hj⟩ else 0
          F H2.length (inAt2 (r + 1)) (inAt2 (r + 2)) (inAt2 (r + 3)) (inAt2 (r + 4))) =
        ((subTuples (stepsAt g r)).map fun u => F u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2).sum := by
      intro F
      have hcast_sum : ∀ {la lb : List (Fin (2 * g) × Fin (2 * g))} (hab : la = lb)
          (G : List (Fin (2 * g) × Fin (2 * g)) → ℤ),
          (∑ b : Fin la.length → Bool, G (subArcs la b)) =
            ∑ b : Fin lb.length → Bool, G (subArcs lb b) := by
        rintro la _ rfl G; rfl
      have hst_eq := stepsAt_eq g r hg hr
      dsimp only [l2]
      let G : List (Fin (2 * g) × Fin (2 * g)) → ℤ := fun H2 =>
        let inAt2 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H2 ⟨j, hj⟩ else 0
        F H2.length (inAt2 (r + 1)) (inAt2 (r + 2)) (inAt2 (r + 3)) (inAt2 (r + 4))
      change (∑ b2 : Fin (fwdArcsAt g r).length → Bool, G (subArcs (fwdArcsAt g r) b2)) = _
      by_cases h1 : r = 2 * g - 1
      · have hst : stepsAt g r = [] := by rw [hst_eq, if_pos h1]
        have hl : fwdArcsAt g r = [] := by unfold fwdArcsAt; rw [hst]; rfl
        rw [hst, hcast_sum hl G, hsum_nil G]
        simp [G, subTuples, inDeg]
      · by_cases h2 : r = 2 * g - 2
        · have hst : stepsAt g r = [1] := by rw [hst_eq, if_neg h1, if_pos h2]
          have hr1 : r + 1 < 2 * g := by omega
          have hl : fwdArcsAt g r = [(⟨r, hr⟩, ⟨r + 1, hr1⟩)] := by
            unfold fwdArcsAt; rw [hst]; simp [hr, hr1]
          rw [hst, hcast_sum hl G, hsum_1 _ G]
          simp only [G, subTuples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have hne2 : ¬ (r + 2 < 2 * g) := by omega
          have hne3 : ¬ (r + 3 < 2 * g) := by omega
          have hne4 : ¬ (r + 4 < 2 * g) := by omega
          simp [inDeg, hr1, hne2, hne3, hne4]
        · by_cases h3 : r = 2 * g - 3
          · have hst : stepsAt g r = [1, 2] := by rw [hst_eq, if_neg h1, if_neg h2, if_pos h3]
            have hr1 : r + 1 < 2 * g := by omega
            have hr2 : r + 2 < 2 * g := by omega
            have hl : fwdArcsAt g r = [(⟨r, hr⟩, ⟨r + 1, hr1⟩), (⟨r, hr⟩, ⟨r + 2, hr2⟩)] := by
              unfold fwdArcsAt; rw [hst]; simp [hr, hr1, hr2]
            rw [hst, hcast_sum hl G, hsum_2 _ _ G]
            simp only [G, subTuples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hne3 : ¬ (r + 3 < 2 * g) := by omega
            have hne4 : ¬ (r + 4 < 2 * g) := by omega
            have h12 : (⟨r + 1, hr1⟩ : Fin (2 * g)) ≠ ⟨r + 2, hr2⟩ := by intro h; simp [Fin.ext_iff] at h
            simp only [inDeg, hr1, hr2, hne3, hne4, ↓reduceDIte, List.filter_cons, List.filter_nil,
              List.length_cons, List.length_nil, beq_self_eq_true, beq_false_of_ne h12,
              beq_false_of_ne h12.symm, Bool.false_eq_true, ↓reduceIte]
            ring
          · by_cases hev : r % 2 = 0
            · have hst : stepsAt g r = [1, 2, 3] := by
                rw [hst_eq, if_neg h1, if_neg h2, if_neg h3, if_pos hev]
              have hr1 : r + 1 < 2 * g := by omega
              have hr2 : r + 2 < 2 * g := by omega
              have hr3 : r + 3 < 2 * g := by omega
              have hl : fwdArcsAt g r =
                  [(⟨r, hr⟩, ⟨r + 1, hr1⟩), (⟨r, hr⟩, ⟨r + 2, hr2⟩), (⟨r, hr⟩, ⟨r + 3, hr3⟩)] := by
                unfold fwdArcsAt; rw [hst]; simp [hr, hr1, hr2, hr3]
              rw [hst, hcast_sum hl G, hsum_3 _ _ _ G]
              simp only [G, subTuples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have h12 : (⟨r + 1, hr1⟩ : Fin (2 * g)) ≠ ⟨r + 2, hr2⟩ := by intro h; simp [Fin.ext_iff] at h
              have h13 : (⟨r + 1, hr1⟩ : Fin (2 * g)) ≠ ⟨r + 3, hr3⟩ := by intro h; simp [Fin.ext_iff] at h
              have h23 : (⟨r + 2, hr2⟩ : Fin (2 * g)) ≠ ⟨r + 3, hr3⟩ := by intro h; simp [Fin.ext_iff] at h
              have h4 : ∀ (H : List (Fin (2 * g) × Fin (2 * g))),
                  (∀ e ∈ H, e.2.1 ≤ r + 3) →
                  (if hj : r + 4 < 2 * g then inDeg H ⟨r + 4, hj⟩ else 0) = 0 := by
                intro H hH; split_ifs with hlt
                · unfold inDeg; rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                  intro e he; simp only [beq_iff_eq, Fin.ext_iff]; have := hH e he; omega
                · rfl
              have h4_0 : (if hj : r + 4 < 2 * g then inDeg ([] : List (Fin (2 * g) × Fin (2 * g))) ⟨r + 4, hj⟩ else 0) = 0 :=
                h4 _ (by simp)
              have h4_1 : (if hj : r + 4 < 2 * g then inDeg [(⟨r, hr⟩, ⟨r + 1, hr1⟩)] ⟨r + 4, hj⟩ else 0) = 0 :=
                h4 _ (by simp)
              have h4_2 : (if hj : r + 4 < 2 * g then inDeg [(⟨r, hr⟩, ⟨r + 2, hr2⟩)] ⟨r + 4, hj⟩ else 0) = 0 :=
                h4 _ (by simp)
              have h4_3 : (if hj : r + 4 < 2 * g then inDeg [(⟨r, hr⟩, ⟨r + 3, hr3⟩)] ⟨r + 4, hj⟩ else 0) = 0 :=
                h4 _ (by simp)
              have h4_12 : (if hj : r + 4 < 2 * g then inDeg [(⟨r, hr⟩, ⟨r + 1, hr1⟩), (⟨r, hr⟩, ⟨r + 2, hr2⟩)] ⟨r + 4, hj⟩ else 0) = 0 :=
                h4 _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> dsimp <;> omega)
              have h4_13 : (if hj : r + 4 < 2 * g then inDeg [(⟨r, hr⟩, ⟨r + 1, hr1⟩), (⟨r, hr⟩, ⟨r + 3, hr3⟩)] ⟨r + 4, hj⟩ else 0) = 0 :=
                h4 _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> dsimp <;> omega)
              have h4_23 : (if hj : r + 4 < 2 * g then inDeg [(⟨r, hr⟩, ⟨r + 2, hr2⟩), (⟨r, hr⟩, ⟨r + 3, hr3⟩)] ⟨r + 4, hj⟩ else 0) = 0 :=
                h4 _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> dsimp <;> omega)
              have h4_123 : (if hj : r + 4 < 2 * g then inDeg [(⟨r, hr⟩, ⟨r + 1, hr1⟩), (⟨r, hr⟩, ⟨r + 2, hr2⟩), (⟨r, hr⟩, ⟨r + 3, hr3⟩)] ⟨r + 4, hj⟩ else 0) = 0 :=
                h4 _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl <;> dsimp <;> omega)
              simp only [h4_0, h4_1, h4_2, h4_3, h4_12, h4_13, h4_23, h4_123]
              simp only [inDeg, hr1, hr2, hr3, ↓reduceDIte, List.filter_cons,
                List.filter_nil, List.length_cons, List.length_nil, beq_self_eq_true,
                beq_false_of_ne h12, beq_false_of_ne h12.symm, beq_false_of_ne h13,
                beq_false_of_ne h13.symm, beq_false_of_ne h23, beq_false_of_ne h23.symm,
                Bool.false_eq_true, ↓reduceIte]
              ring
            · have hst : stepsAt g r = [1, 2, 3, 4] := by
                rw [hst_eq, if_neg h1, if_neg h2, if_neg h3, if_neg hev]
              -- Since `r % 2 = 1` and `r < 2 * g - 3`, `r ≤ 2 * g - 5`, so `r + 4 < 2 * g`!
              have hr1 : r + 1 < 2 * g := by omega
              have hr2 : r + 2 < 2 * g := by omega
              have hr3 : r + 3 < 2 * g := by omega
              have hr4 : r + 4 < 2 * g := by omega
              have hl : fwdArcsAt g r =
                  [(⟨r, hr⟩, ⟨r + 1, hr1⟩), (⟨r, hr⟩, ⟨r + 2, hr2⟩),
                   (⟨r, hr⟩, ⟨r + 3, hr3⟩), (⟨r, hr⟩, ⟨r + 4, hr4⟩)] := by
                unfold fwdArcsAt; rw [hst]; simp [hr, hr1, hr2, hr3, hr4]
              rw [hst, hcast_sum hl G, hsum_4 _ _ _ _ G]
              simp only [G, subTuples, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
              have h12 : (⟨r + 1, hr1⟩ : Fin (2 * g)) ≠ ⟨r + 2, hr2⟩ := by intro h; simp [Fin.ext_iff] at h
              have h13 : (⟨r + 1, hr1⟩ : Fin (2 * g)) ≠ ⟨r + 3, hr3⟩ := by intro h; simp [Fin.ext_iff] at h
              have h14 : (⟨r + 1, hr1⟩ : Fin (2 * g)) ≠ ⟨r + 4, hr4⟩ := by intro h; simp [Fin.ext_iff] at h
              have h23 : (⟨r + 2, hr2⟩ : Fin (2 * g)) ≠ ⟨r + 3, hr3⟩ := by intro h; simp [Fin.ext_iff] at h
              have h24 : (⟨r + 2, hr2⟩ : Fin (2 * g)) ≠ ⟨r + 4, hr4⟩ := by intro h; simp [Fin.ext_iff] at h
              have h34 : (⟨r + 3, hr3⟩ : Fin (2 * g)) ≠ ⟨r + 4, hr4⟩ := by intro h; simp [Fin.ext_iff] at h
              simp only [inDeg, hr1, hr2, hr3, hr4, ↓reduceDIte, List.filter_cons, List.filter_nil,
                List.length_cons, List.length_nil, beq_self_eq_true,
                beq_false_of_ne h12, beq_false_of_ne h12.symm, beq_false_of_ne h13,
                beq_false_of_ne h13.symm, beq_false_of_ne h14, beq_false_of_ne h14.symm,
                beq_false_of_ne h23, beq_false_of_ne h23.symm, beq_false_of_ne h24,
                beq_false_of_ne h24.symm, beq_false_of_ne h34, beq_false_of_ne h34.symm,
                Bool.false_eq_true, ↓reduceIte]
              ring
    -- Degree properties of `H2 = subArcs l2 b2`
    have hl2_mem : ∀ e ∈ l2, e.1 = ⟨r, hr⟩ ∧ r < e.2.1 ∧ e.2.1 ≤ r + 4 := by
      intro e he
      dsimp only [l2] at he
      unfold fwdArcsAt at he
      rw [List.mem_filterMap] at he
      obtain ⟨st, hst, heq⟩ := he
      have hst_bd : 1 ≤ st ∧ st ≤ 4 := by
        unfold stepsAt at hst
        have hm := (List.mem_filter.mp hst).1
        split_ifs at hm <;> simp at hm <;> omega
      split_ifs at heq
      · cases heq; exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
    have hH2_mem : ∀ (b2 : Fin l2.length → Bool) (e : Fin (2 * g) × Fin (2 * g)),
        e ∈ subArcs l2 b2 → e.1 = ⟨r, hr⟩ ∧ r < e.2.1 ∧ e.2.1 ≤ r + 4 := by
      intro b2 e he
      unfold subArcs at he
      rw [List.mem_map] at he
      obtain ⟨k, _, rfl⟩ := he
      exact hl2_mem _ (List.getElem_mem k.2)
    have hH2_out_r : ∀ b2 : Fin l2.length → Bool, outDeg (subArcs l2 b2) ⟨r, hr⟩ = (subArcs l2 b2).length := by
      intro b2; unfold outDeg
      rw [List.filter_eq_self.mpr]
      intro e he; exact beq_iff_eq.mpr (hH2_mem b2 e he).1
    have hH2_out_ne : ∀ (b2 : Fin l2.length → Bool) (q : Fin (2 * g)), q.1 ≠ r → outDeg (subArcs l2 b2) q = 0 := by
      intro b2 q hq; unfold outDeg
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; simp only [beq_iff_eq, Fin.ext_iff]; rw [(hH2_mem b2 e he).1]; exact hq.symm
    have hH2_in_le : ∀ (b2 : Fin l2.length → Bool) (q : Fin (2 * g)), q.1 ≤ r → inDeg (subArcs l2 b2) q = 0 := by
      intro b2 q hq; unfold inDeg
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he; simp only [beq_iff_eq, Fin.ext_iff]; have := (hH2_mem b2 e he).2.1; omega
    -- Now expand LHS `stepFn (stepsAt g r) (ex r) (dpPrefix g ex r) s` using `ih`!
    unfold stepFn
    simp_rw [ih (by omega)]
    -- Rewrite LHS as a double sum over `b1 : Fin l1.length → Bool` and `u ∈ subTuples (stepsAt g r)`!
    have hlhs_swap :
        (∑ t : Fin 120,
          let (d0, d1, d2, d3) := decS t.1
          let need : ℤ := (d0 : ℤ) + ex r
          if need < 0 then 0
          else
            ((subTuples (stepsAt g r)).map fun u =>
              let (len, i1, i2, i3, i4) := u
              if len == need.toNat && encS (d1 + i1) (d2 + i2) (d3 + i3) i4 == s then
                (if len % 2 == 0 then
                  ∑ b1 : Fin l1.length → Bool,
                    let H1 := subArcs l1 b1
                    let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
                    if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) ∧
                       encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) = t.1
                    then (-1 : ℤ) ^ H1.length else 0
                 else
                  -∑ b1 : Fin l1.length → Bool,
                    let H1 := subArcs l1 b1
                    let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
                    if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) ∧
                       encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) = t.1
                    then (-1 : ℤ) ^ H1.length else 0)
              else 0).sum) =
        ∑ b1 : Fin l1.length → Bool,
          let H1 := subArcs l1 b1
          let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
          let d0 := inAt1 r; let d1 := inAt1 (r + 1); let d2 := inAt1 (r + 2); let d3 := inAt1 (r + 3)
          let need : ℤ := (d0 : ℤ) + ex r
          if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) then
            ((subTuples (stepsAt g r)).map fun u =>
              let (len, i1, i2, i3, i4) := u
              if (len : ℤ) = need ∧ encS (d1 + i1) (d2 + i2) (d3 + i3) i4 = s then
                (-1 : ℤ) ^ (H1.length + len)
              else 0).sum
          else 0 := by
      -- Pull `∑ b1` out of the `List.sum` and `∑ t : Fin 120`!
      have hpull : ∀ (t : Fin 120),
          (let (d0, d1, d2, d3) := decS t.1
           let need : ℤ := (d0 : ℤ) + ex r
           if need < 0 then (0 : ℤ)
           else
             ((subTuples (stepsAt g r)).map fun u =>
               let (len, i1, i2, i3, i4) := u
               if len == need.toNat && encS (d1 + i1) (d2 + i2) (d3 + i3) i4 == s then
                 (if len % 2 == 0 then
                   ∑ b1 : Fin l1.length → Bool,
                     let H1 := subArcs l1 b1
                     let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
                     if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) ∧
                        encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) = t.1
                     then (-1 : ℤ) ^ H1.length else 0
                  else
                   -∑ b1 : Fin l1.length → Bool,
                     let H1 := subArcs l1 b1
                     let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
                     if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) ∧
                        encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) = t.1
                     then (-1 : ℤ) ^ H1.length else 0)
               else 0).sum) =
          ∑ b1 : Fin l1.length → Bool,
            let H1 := subArcs l1 b1
            let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
            if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) ∧
               encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) = t.1 then
              let (d0, d1, d2, d3) := decS t.1
              let need : ℤ := (d0 : ℤ) + ex r
              ((subTuples (stepsAt g r)).map fun u =>
                let (len, i1, i2, i3, i4) := u
                if (len : ℤ) = need ∧ encS (d1 + i1) (d2 + i2) (d3 + i3) i4 = s then
                  (-1 : ℤ) ^ (H1.length + len)
                else 0).sum
            else 0 := by
        intro t
        dsimp only
        by_cases hneg : ((decS t.1).1 : ℤ) + ex r < 0
        · rw [if_pos hneg]
          symm
          refine Finset.sum_eq_zero fun b1 _ => ?_
          by_cases hc : (∀ q : Fin (2 * g), q.1 < r →
              (inDeg (subArcs l1 b1) q : ℤ) + ex q.1 = (outDeg (subArcs l1 b1) q : ℤ)) ∧
              encS (if hj : r < 2 * g then inDeg (subArcs l1 b1) ⟨r, hj⟩ else 0)
                   (if hj : r + 1 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 1, hj⟩ else 0)
                   (if hj : r + 2 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 2, hj⟩ else 0)
                   (if hj : r + 3 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 3, hj⟩ else 0) = t.1
          · rw [if_pos hc]
            refine List.sum_eq_zero ?_
            intro x hx
            obtain ⟨⟨len, i1, i2, i3, i4⟩, _, rfl⟩ := List.mem_map.mp hx
            dsimp only
            exact if_neg (by rintro ⟨h1, _⟩; omega)
          · rw [if_neg hc]
        · rw [if_neg hneg]
          -- Push `∑ b1` outside `List.sum`
          have hlist_sum : ∀ (subs : List (ℕ × ℕ × ℕ × ℕ × ℕ)),
              (subs.map fun u =>
                let (len, i1, i2, i3, i4) := u
                if len == ((decS t.1).1 + ex r).toNat &&
                    encS ((decS t.1).2.1 + i1) ((decS t.1).2.2.1 + i2) ((decS t.1).2.2.2 + i3) i4 == s then
                  (if len % 2 == 0 then
                    ∑ b1 : Fin l1.length → Bool,
                      let H1 := subArcs l1 b1
                      let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
                      if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) ∧
                         encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) = t.1
                      then (-1 : ℤ) ^ H1.length else 0
                   else
                    -∑ b1 : Fin l1.length → Bool,
                      let H1 := subArcs l1 b1
                      let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
                      if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) ∧
                         encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) = t.1
                      then (-1 : ℤ) ^ H1.length else 0)
                else 0).sum =
              ∑ b1 : Fin l1.length → Bool,
                let H1 := subArcs l1 b1
                let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
                if (∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)) ∧
                   encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) = t.1 then
                  (subs.map fun u =>
                    let (len, i1, i2, i3, i4) := u
                    if (len : ℤ) = ((decS t.1).1 : ℤ) + ex r ∧
                        encS ((decS t.1).2.1 + i1) ((decS t.1).2.2.1 + i2) ((decS t.1).2.2.2 + i3) i4 = s then
                      (-1 : ℤ) ^ (H1.length + len)
                    else 0).sum
                else 0 := by
            intro subs
            induction subs with
            | nil => simp
            | cons u us ihu =>
              rcases u with ⟨len, i1, i2, i3, i4⟩
              simp only [List.map_cons, List.sum_cons, ihu]
              have hiff_c : (len == ((decS t.1).1 + ex r).toNat &&
                  encS ((decS t.1).2.1 + i1) ((decS t.1).2.2.1 + i2) ((decS t.1).2.2.2 + i3) i4 == s) = true ↔
                  ((len : ℤ) = ((decS t.1).1 : ℤ) + ex r ∧
                   encS ((decS t.1).2.1 + i1) ((decS t.1).2.2.1 + i2) ((decS t.1).2.2.2 + i3) i4 = s) := by
                simp only [Bool.and_eq_true, beq_iff_eq]
                constructor <;> (rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩; omega)
              have hpar_eq : ∀ z : ℤ, (if len % 2 == 0 then z else -z) = (-1 : ℤ) ^ len * z := by
                intro z
                rcases Nat.even_or_odd len with ⟨k, rfl⟩ | ⟨k, rfl⟩
                · have h1 : (k + k) % 2 = 0 := by omega
                  simp [h1, show k + k = 2 * k by omega, pow_mul]
                · have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
                  simp [h1, pow_succ, pow_mul]
              by_cases hc : (len : ℤ) = ((decS t.1).1 : ℤ) + ex r ∧
                  encS ((decS t.1).2.1 + i1) ((decS t.1).2.2.1 + i2) ((decS t.1).2.2.2 + i3) i4 = s
              · rw [if_pos (hiff_c.mpr hc), hpar_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun b1 _ => ?_
                by_cases hb : (∀ q : Fin (2 * g), q.1 < r →
                    (inDeg (subArcs l1 b1) q : ℤ) + ex q.1 = (outDeg (subArcs l1 b1) q : ℤ)) ∧
                    encS (if hj : r < 2 * g then inDeg (subArcs l1 b1) ⟨r, hj⟩ else 0)
                         (if hj : r + 1 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 1, hj⟩ else 0)
                         (if hj : r + 2 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 2, hj⟩ else 0)
                         (if hj : r + 3 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 3, hj⟩ else 0) = t.1
                · rw [if_pos hb, if_pos hb, if_pos hb, if_pos hc, pow_add]; ring
                · simp [hb]
              · have hbf : (len == ((decS t.1).1 + ex r).toNat &&
                    encS ((decS t.1).2.1 + i1) ((decS t.1).2.2.1 + i2) ((decS t.1).2.2.2 + i3) i4 == s) = false := by
                  cases hb : (len == ((decS t.1).1 + ex r).toNat &&
                    encS ((decS t.1).2.1 + i1) ((decS t.1).2.2.1 + i2) ((decS t.1).2.2.2 + i3) i4 == s)
                  · rfl
                  · exact (hc (hiff_c.mp hb)).elim
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun b1 _ => ?_
                by_cases hb : (∀ q : Fin (2 * g), q.1 < r →
                    (inDeg (subArcs l1 b1) q : ℤ) + ex q.1 = (outDeg (subArcs l1 b1) q : ℤ)) ∧
                    encS (if hj : r < 2 * g then inDeg (subArcs l1 b1) ⟨r, hj⟩ else 0)
                         (if hj : r + 1 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 1, hj⟩ else 0)
                         (if hj : r + 2 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 2, hj⟩ else 0)
                         (if hj : r + 3 < 2 * g then inDeg (subArcs l1 b1) ⟨r + 3, hj⟩ else 0) = t.1
                · simp [hb, hc]
                · simp [hb]
          exact hlist_sum (subTuples (stepsAt g r))
      simp_rw [hpull]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b1 _ => ?_
      have hbd := inDeg_fwdArcsPrefix_bounds g r (by omega) b1
      rcases hbd with ⟨_, ⟨hb0, hb1, hb2, hb3⟩, _⟩
      dsimp only at hb0 hb1 hb2 hb3 ⊢
      let H1 := subArcs l1 b1
      let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
      have hlt120 : encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)) < 120 := by
        dsimp only [inAt1, H1, l1]; exact encS_lt (by omega) (by omega) (by omega) (by omega)
      rw [Finset.sum_eq_single ⟨encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3)), hlt120⟩]
      · have hdec : decS (encS (inAt1 r) (inAt1 (r + 1)) (inAt1 (r + 2)) (inAt1 (r + 3))) =
            (inAt1 r, inAt1 (r + 1), inAt1 (r + 2), inAt1 (r + 3)) := by
          dsimp only [inAt1, H1, l1]; exact decS_encS (by omega) (by omega) (by omega) (by omega)
        dsimp only [inAt1, H1] at hdec ⊢
        simp only [eq_self_iff_true, and_true, Fin.val_mk, hdec]
      · intro t _ hne
        rw [if_neg]
        rintro ⟨_, heq⟩
        exact hne (Fin.ext heq.symm)
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    refine hlhs_swap.trans ?_
    symm
    rw [← Fintype.sum_equiv e (fun p =>
        let H := subArcs (fwdArcsPrefix g (r + 1)) (e p)
        let inAt (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H ⟨j, hj⟩ else 0
        if (∀ q : Fin (2 * g), q.1 < r + 1 → (inDeg H q : ℤ) + ex q.1 = (outDeg H q : ℤ)) ∧
           encS (inAt (r + 1)) (inAt (r + 2)) (inAt (r + 3)) (inAt (r + 4)) = s
        then (-1 : ℤ) ^ H.length else 0)
      _ (fun _ => rfl)]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b1 _ => ?_
    have hbd := inDeg_fwdArcsPrefix_bounds g r (by omega) b1
    rcases hbd with ⟨hzero_r4, ⟨hb0, hb1, hb2, hb3⟩, hout_r⟩
    dsimp only at hzero_r4 hb0 hb1 hb2 hb3 hout_r ⊢
    let H1 := subArcs l1 b1
    let inAt1 (j : ℕ) : ℕ := if hj : j < 2 * g then inDeg H1 ⟨j, hj⟩ else 0
    by_cases hbal1 : ∀ q : Fin (2 * g), q.1 < r → (inDeg H1 q : ℤ) + ex q.1 = (outDeg H1 q : ℤ)
    · rw [if_pos hbal1]
      rw [← hsum_l2 (fun len i1 i2 i3 i4 =>
        if (len : ℤ) = (inAt1 r : ℤ) + ex r ∧
           encS (inAt1 (r + 1) + i1) (inAt1 (r + 2) + i2) (inAt1 (r + 3) + i3) i4 = s
        then (-1 : ℤ) ^ (H1.length + len) else 0)]
      refine Finset.sum_congr rfl fun b2 _ => ?_
      dsimp only
      rw [hsub_eq b1 b2, List.length_append]
      have hinAt_eq : ∀ j : ℕ, (if hj : j < 2 * g then inDeg (H1 ++ subArcs l2 b2) ⟨j, hj⟩ else 0) =
          inAt1 j + (if hj : j < 2 * g then inDeg (subArcs l2 b2) ⟨j, hj⟩ else 0) := by
        intro j; dsimp only [inAt1]; split_ifs with hj
        · exact inDeg_append _ _ _
        · rfl
      have hr4_zero : inAt1 (r + 4) = 0 := hzero_r4 (r + 4) le_rfl
      have hiff_cond :
          ((∀ q : Fin (2 * g), q.1 < r + 1 →
            (inDeg (H1 ++ subArcs l2 b2) q : ℤ) + ex q.1 = (outDeg (H1 ++ subArcs l2 b2) q : ℤ)) ∧
           encS (if hj : r + 1 < 2 * g then inDeg (H1 ++ subArcs l2 b2) ⟨r + 1, hj⟩ else 0)
                (if hj : r + 2 < 2 * g then inDeg (H1 ++ subArcs l2 b2) ⟨r + 2, hj⟩ else 0)
                (if hj : r + 3 < 2 * g then inDeg (H1 ++ subArcs l2 b2) ⟨r + 3, hj⟩ else 0)
                (if hj : r + 4 < 2 * g then inDeg (H1 ++ subArcs l2 b2) ⟨r + 4, hj⟩ else 0) = s) ↔
          (((subArcs l2 b2).length : ℤ) = (inAt1 r : ℤ) + ex r ∧
           encS (inAt1 (r + 1) + if hj : r + 1 < 2 * g then inDeg (subArcs l2 b2) ⟨r + 1, hj⟩ else 0)
                (inAt1 (r + 2) + if hj : r + 2 < 2 * g then inDeg (subArcs l2 b2) ⟨r + 2, hj⟩ else 0)
                (inAt1 (r + 3) + if hj : r + 3 < 2 * g then inDeg (subArcs l2 b2) ⟨r + 3, hj⟩ else 0)
                (if hj : r + 4 < 2 * g then inDeg (subArcs l2 b2) ⟨r + 4, hj⟩ else 0) = s) := by
        simp_rw [hinAt_eq, hr4_zero, zero_add]
        constructor
        · rintro ⟨hall, henc⟩
          refine ⟨?_, henc⟩
          have hr_bal := hall ⟨r, hr⟩ (Nat.lt_succ_self r)
          have hout_eq : outDeg H1 ⟨r, hr⟩ = 0 := hout_r ⟨r, hr⟩ le_rfl
          rw [inDeg_append, outDeg_append, hH2_in_le b2 ⟨r, hr⟩ le_rfl,
              hout_eq, hH2_out_r b2, add_zero, zero_add] at hr_bal
          dsimp only at hr_bal
          simp only [inAt1, hr, ↓reduceDIte]
          omega
        · rintro ⟨hlen, henc⟩
          refine ⟨?_, henc⟩
          intro q hq
          rw [inDeg_append, outDeg_append]
          by_cases hqr : q.1 < r
          · rw [hH2_in_le b2 q (by omega), hH2_out_ne b2 q (by omega), add_zero, add_zero]
            exact hbal1 q hqr
          · have hqeq : q = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
            subst hqeq
            have hout_eq : outDeg H1 ⟨r, hr⟩ = 0 := hout_r ⟨r, hr⟩ le_rfl
            rw [hH2_in_le b2 ⟨r, hr⟩ le_rfl, hout_eq, hH2_out_r b2, add_zero, zero_add]
            simp only [inAt1, hr, ↓reduceDIte] at hlen
            dsimp only
            omega
      by_cases hcond : ((subArcs l2 b2).length : ℤ) = (inAt1 r : ℤ) + ex r ∧
          encS (inAt1 (r + 1) + if hj : r + 1 < 2 * g then inDeg (subArcs l2 b2) ⟨r + 1, hj⟩ else 0)
               (inAt1 (r + 2) + if hj : r + 2 < 2 * g then inDeg (subArcs l2 b2) ⟨r + 2, hj⟩ else 0)
               (inAt1 (r + 3) + if hj : r + 3 < 2 * g then inDeg (subArcs l2 b2) ⟨r + 3, hj⟩ else 0)
               (if hj : r + 4 < 2 * g then inDeg (subArcs l2 b2) ⟨r + 4, hj⟩ else 0) = s
      · rw [if_pos hcond, if_pos (hiff_cond.mpr hcond)]
      · rw [if_neg hcond, if_neg (fun hh => hcond (hiff_cond.mp hh))]
    · rw [if_neg hbal1]
      symm
      refine Finset.sum_eq_zero fun b2 _ => ?_
      rw [hsub_eq b1 b2]
      rw [if_neg]
      rintro ⟨hall, _⟩
      apply hbal1
      intro q hq
      have hq' := hall q (by omega)
      rw [inDeg_append, outDeg_append, hH2_in_le b2 q (by omega), hH2_out_ne b2 q (by omega)] at hq'
      omega

-- Helper: `exOf g fl m` matches `inDeg - outDeg` of the wrap-arc subselection `m : Fin 256`
def exOf (g : ℕ) (fl : Bool) (m p : ℕ) : ℤ :=
  if p < 4 then startEx fl m p
  else if 2 * g - 3 ≤ p then endEx fl m (p - (2 * g - 3))
  else 0

lemma eulerianDiff_arcsC_eq_dpEvalS (g : ℕ) (hg : 7 ≤ g) (fl : Bool) :
    eulerianDiff (arcsC g hg fl) = dpEvalS g fl := by
  rw [dpEvalS_eq_sum_masks, arcsC, eulerianDiff_append]
  have hlen_w : (wrapArcs g hg fl).length = 8 := by simp [wrapArcs]
  -- Equivalence between `Fin 256` and `Fin (wrapArcs g hg fl).length → Bool`
  let maskToFun (m : Fin 256) : Fin (wrapArcs g hg fl).length → Bool :=
    fun k => bitOn m.1 k.1
  let funToMask (b : Fin (wrapArcs g hg fl).length → Bool) : Fin 256 :=
    ⟨∑ k : Fin 8, if b ⟨k.1, by omega⟩ then 2 ^ k.1 else 0, by
      have hle : (∑ k : Fin 8, if b ⟨k.1, by omega⟩ then 2 ^ k.1 else 0) ≤ ∑ k : Fin 8, 2 ^ k.1 :=
        Finset.sum_le_sum fun k _ => by split_ifs <;> simp
      have hsum : (∑ k : Fin 8, (2 : ℕ) ^ k.1) = 255 := by decide
      omega⟩
  have hbij : Function.Bijective maskToFun := by
    have hleft : Function.LeftInverse funToMask maskToFun := by
      intro m
      ext
      dsimp only [funToMask, maskToFun]
      have hbin : ∀ (k n : ℕ),
          (∑ i ∈ Finset.range k, if (n / 2 ^ i) % 2 = 1 then 2 ^ i else 0) = n % 2 ^ k := by
        intro k; induction k with
        | zero => intro n; simp [Nat.mod_one]
        | succ k ih =>
          intro n
          rw [Finset.sum_range_succ, ih n, pow_succ]
          have h1 : n % (2 ^ k * 2) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
            have hm1 := Nat.mod_lt n (Nat.two_pow_pos k)
            have hq : n = (2 ^ k * 2) * (n / 2 ^ k / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
              calc n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
                _ = 2 ^ k * (2 * (n / 2 ^ k / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by
                    rw [Nat.div_add_mod (n / 2 ^ k) 2]
                _ = (2 ^ k * 2) * (n / 2 ^ k / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by ring
            have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ k * 2 := by
              rcases (by omega : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1) with h | h <;>
                simp [h] <;> omega
            conv_lhs => rw [hq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          have h2 : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
          rcases h2 with h2 | h2 <;> simp [h1, h2]
      have hsum : (∑ k : Fin 8, if bitOn m.1 k.1 then 2 ^ k.1 else 0) =
          ∑ i ∈ Finset.range 8, if (m.1 / 2 ^ i) % 2 = 1 then 2 ^ i else 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if bitOn m.1 i then 2 ^ i else 0) 8]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [bitOn]
      rw [hsum, hbin 8 m.1, Nat.mod_eq_of_lt (by have := m.2; omega)]
    have hright : Function.RightInverse funToMask maskToFun := by
      intro b
      funext k
      dsimp only [funToMask, maskToFun]
      have hbit : ∀ (f : Fin 8 → Bool) (j : Fin 8),
          bitOn (∑ i : Fin 8, if f i then 2 ^ i.1 else 0) j.1 = f j := by
        intro f j
        have hall : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : Bool) (j : Fin 8),
            bitOn ((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
                   (if a3 then 8 else 0) + (if a4 then 16 else 0) + (if a5 then 32 else 0) +
                   (if a6 then 64 else 0) + (if a7 then 128 else 0)) j.1 =
            match j.1 with
            | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7 := by decide
        have hsum_eq : (∑ i : Fin 8, if f i then 2 ^ i.1 else 0) =
            (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
            (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
            (if f 6 then 64 else 0) + (if f 7 then 128 else 0) := by
          simp [Fin.sum_univ_eight]
        rw [hsum_eq, hall (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) j]
        rcases j with ⟨j, hj⟩; interval_cases j <;> rfl
      have h := hbit (fun i => b ⟨i.1, by omega⟩) ⟨k.1, by omega⟩
      exact h
    exact ⟨hleft.injective, hright.surjective⟩
  let eqv : Fin 256 ≃ (Fin (wrapArcs g hg fl).length → Bool) := Equiv.ofBijective maskToFun hbij
  symm
  refine Fintype.sum_equiv eqv _ _ fun m => ?_
  symm
  simp only [eqv, Equiv.ofBijective_apply, maskToFun]
  -- 1. Sign of `subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)` equals `maskSign m.1`
  have hsign : (-1 : ℤ) ^ (subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)).length = maskSign m.1 := by
    have hlen_sub : (subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)).length =
        ((List.range 8).filter fun k => bitOn m.1 k).length := by
      unfold subArcs
      simp only [List.length_map]
      have hfr : (List.finRange (wrapArcs g hg fl).length).map Fin.val = List.range 8 := by
        rw [hlen_w]; decide
      rw [← hfr, List.filter_map, List.length_map]
      rfl
    rw [hlen_sub]
    unfold maskSign
    rcases Nat.even_or_odd ((List.range 8).filter fun k => bitOn m.1 k).length with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]
      have h1 : (k + k) % 2 = 0 := by omega
      simp [h1, show k + k = 2 * k by omega, pow_mul]
    · rw [hk]
      have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
      simp [h1, pow_succ, pow_mul]
  -- 2. Degree imbalance of `H1 = subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)` equals `exOf g fl m.1 v.1`
  have himb : ∀ v : Fin (2 * g),
      (inDeg (subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)) v : ℤ) -
      (outDeg (subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)) v : ℤ) =
        exOf g fl m.1 v.1 := by
    intro v
    -- Compute both sides explicitly over the 8 wrap arcs!
    have hsub_eq : subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1) =
        ((List.finRange 8).filter fun k => bitOn m.1 k.1).map (fun k =>
          let info := wrapInfo fl k.1
          let u : Fin (2 * g) := ⟨2 * g - 3 + info.2.1, by have h := (wrapInfo_bounds fl k.1).1; dsimp only [info]; omega⟩
          let w : Fin (2 * g) := ⟨info.2.2, by have h := (wrapInfo_bounds fl k.1).2; dsimp only [info]; omega⟩
          if info.1 then (w, u) else (u, w)) := by
      unfold subArcs wrapArcs
      have hcast : ∀ (n1 n2 : ℕ) (h : n1 = n2) (f : Fin n1 → Fin (2 * g) × Fin (2 * g))
          (p : Fin n1 → Bool),
          ((List.finRange n1).filter p).map f =
          ((List.finRange n2).filter (fun k => p ⟨k.1, h ▸ k.2⟩)).map (fun k => f ⟨k.1, h ▸ k.2⟩) := by
        rintro n1 _ rfl f p; rfl
      rw [hcast ((List.finRange 8).map _).length 8 (by simp)]
      refine List.map_congr_left fun k _ => ?_
      simp
    rw [hsub_eq]
    let arc (k : Fin 8) : Fin (2 * g) × Fin (2 * g) :=
      let info := wrapInfo fl k.1
      let u : Fin (2 * g) := ⟨2 * g - 3 + info.2.1, by have h := (wrapInfo_bounds fl k.1).1; dsimp only [info]; omega⟩
      let w : Fin (2 * g) := ⟨info.2.2, by have h := (wrapInfo_bounds fl k.1).2; dsimp only [info]; omega⟩
      if info.1 then (w, u) else (u, w)
    let delta (k : ℕ) : ℤ :=
      if v.1 < 4 then
        let (isFl, _, vp) := wrapInfo fl k
        if vp == v.1 then (if isFl then -1 else 1) else 0
      else if 2 * g - 3 ≤ v.1 then
        let (isFl, up, _) := wrapInfo fl k
        if up == v.1 - (2 * g - 3) then (if isFl then 1 else -1) else 0
      else 0
    have hdelta_arc : ∀ k : Fin 8,
        ((if (arc k).2 == v then (1 : ℤ) else 0) - (if (arc k).1 == v then 1 else 0)) = delta k.1 := by
      intro ⟨k, hk⟩
      dsimp only [arc, delta]
      have hbd := wrapInfo_bounds fl k
      rcases v with ⟨vp, hvp⟩
      cases fl <;> interval_cases k <;>
        (simp only [wrapInfo, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          beq_iff_eq, Fin.ext_iff];
         split_ifs <;> omega)
    have hfold_list : ∀ (ks : List (Fin 8)) (acc : ℤ),
        ks.foldl (fun a k => if bitOn m.1 k.1 then a + delta k.1 else a) acc =
        acc + (inDeg ((ks.filter fun k => bitOn m.1 k.1).map arc) v : ℤ) -
              (outDeg ((ks.filter fun k => bitOn m.1 k.1).map arc) v : ℤ) := by
      intro ks
      induction ks with
      | nil => intro acc; simp [inDeg, outDeg]
      | cons k ks ih =>
        intro acc
        simp only [List.foldl_cons, List.filter_cons]
        cases hb : bitOn m.1 k.1
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
        · simp only [↓reduceIte, List.map_cons]
          rw [ih (acc + delta k.1), ← hdelta_arc k]
          unfold inDeg outDeg
          simp only [List.filter_cons]
          split_ifs <;> (try simp only [List.length_cons, Nat.cast_add, Nat.cast_one]) <;> omega
    have hr8_eq : (List.finRange 8).map Fin.val = List.range 8 := by decide
    have hfold_ex : (List.finRange 8).foldl (fun a k => if bitOn m.1 k.1 then a + delta k.1 else a) 0 =
        exOf g fl m.1 v.1 := by
      have hmap : (List.finRange 8).foldl (fun a k => if bitOn m.1 k.1 then a + delta k.1 else a) 0 =
          (List.range 8).foldl (fun a n => if bitOn m.1 n then a + delta n else a) 0 := by
        rw [← hr8_eq, List.foldl_map]
      rw [hmap]
      unfold exOf startEx endEx
      by_cases hlt4 : v.1 < 4
      · rw [if_pos hlt4]
        have hstep : ∀ (l : List ℕ) (a : ℤ),
            l.foldl (fun a n => if bitOn m.1 n then a + delta n else a) a =
            l.foldl (fun a n => if bitOn m.1 n then
              let (isFl, _, vp) := wrapInfo fl n
              if vp == v.1 then (if isFl then a - 1 else a + 1) else a else a) a := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons n ns ih =>
            intro a; simp only [List.foldl_cons]
            have hdn : (if bitOn m.1 n then a + delta n else a) =
                (if bitOn m.1 n then
                  let (isFl, _, vp) := wrapInfo fl n
                  if vp == v.1 then (if isFl then a - 1 else a + 1) else a else a) := by
              dsimp only [delta]; rw [if_pos hlt4]; split_ifs <;> ring
            rw [hdn]; exact ih _
        exact hstep (List.range 8) 0
      · rw [if_neg hlt4]
        by_cases hge : 2 * g - 3 ≤ v.1
        · rw [if_pos hge]
          have hstep : ∀ (l : List ℕ) (a : ℤ),
              l.foldl (fun a n => if bitOn m.1 n then a + delta n else a) a =
              l.foldl (fun a n => if bitOn m.1 n then
                let (isFl, up, _) := wrapInfo fl n
                if up == v.1 - (2 * g - 3) then (if isFl then a + 1 else a - 1) else a else a) a := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons n ns ih =>
              intro a; simp only [List.foldl_cons]
              have hdn : (if bitOn m.1 n then a + delta n else a) =
                  (if bitOn m.1 n then
                    let (isFl, up, _) := wrapInfo fl n
                    if up == v.1 - (2 * g - 3) then (if isFl then a + 1 else a - 1) else a else a) := by
                dsimp only [delta]; rw [if_neg hlt4, if_pos hge]; split_ifs <;> ring
              rw [hdn]; exact ih _
          exact hstep (List.range 8) 0
        · rw [if_neg hge]
          have hstep : ∀ (l : List ℕ) (a : ℤ),
              l.foldl (fun a n => if bitOn m.1 n then a + delta n else a) a = a := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons n ns ih =>
              intro a; simp only [List.foldl_cons]
              have hdn : delta n = 0 := by dsimp only [delta]; rw [if_neg hlt4, if_neg hge]
              rw [hdn, add_zero, ite_self]; exact ih a
          exact hstep (List.range 8) 0
    have hfl := hfold_list (List.finRange 8) 0
    rw [hfold_ex, zero_add] at hfl
    exact hfl.symm
  -- 3. Inner sum over `b2` equals `dpPrefix g (exOf g fl m.1) (2 * g) 0`!
  have hinner :
      (∑ b2 : Fin (fwdArcsPrefix g (2 * g)).length → Bool,
        if (∀ v : Fin (2 * g),
            inDeg (subArcs (fwdArcsPrefix g (2 * g)) b2) v +
              inDeg (subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)) v =
            outDeg (subArcs (fwdArcsPrefix g (2 * g)) b2) v +
              outDeg (subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)) v)
        then (-1 : ℤ) ^ (subArcs (fwdArcsPrefix g (2 * g)) b2).length else 0) =
      dpPrefix g (exOf g fl m.1) (2 * g) 0 := by
    rw [dpPrefix_eq_sum g hg (exOf g fl m.1) (2 * g) le_rfl 0]
    refine Finset.sum_congr rfl fun b2 _ => ?_
    dsimp only
    have h0 : ¬ (2 * g < 2 * g) := Nat.lt_irrefl _
    have h1 : ¬ (2 * g + 1 < 2 * g) := by omega
    have h2 : ¬ (2 * g + 2 < 2 * g) := by omega
    have h3 : ¬ (2 * g + 3 < 2 * g) := by omega
    simp only [h0, h1, h2, h3, ↓reduceDIte, encS, mul_zero, add_zero, and_true]
    have hiff : (∀ v : Fin (2 * g),
        inDeg (subArcs (fwdArcsPrefix g (2 * g)) b2) v +
          inDeg (subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)) v =
        outDeg (subArcs (fwdArcsPrefix g (2 * g)) b2) v +
          outDeg (subArcs (wrapArcs g hg fl) (fun k => bitOn m.1 k.1)) v) ↔
        (∀ q : Fin (2 * g), q.1 < 2 * g →
          (inDeg (subArcs (fwdArcsPrefix g (2 * g)) b2) q : ℤ) + exOf g fl m.1 q.1 =
          (outDeg (subArcs (fwdArcsPrefix g (2 * g)) b2) q : ℤ)) := by
      constructor
      · intro h q _; have hq := h q; have hi := himb q; omega
      · intro h v; have hv := h v v.2; have hi := himb v; omega
    by_cases hc : ∀ q : Fin (2 * g), q.1 < 2 * g →
        (inDeg (subArcs (fwdArcsPrefix g (2 * g)) b2) q : ℤ) + exOf g fl m.1 q.1 =
        (outDeg (subArcs (fwdArcsPrefix g (2 * g)) b2) q : ℤ)
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun hh => hc (hiff.mp hh)), if_neg hc]
  rw [hsign, hinner]
  -- 4. Unroll `maskSign m.1 * dpPrefix g (exOf g fl m.1) (2 * g) 0` into `applyEndFn (stepPairFn^[g - 4] (getSparse (vStartMaskS fl m.1)))`!
  let ex := exOf g fl m.1
  let c := maskSign m.1
  have hscale0 : (fun s => c * dpPrefix g ex 0 s) = getSparse [(0, c)] := by
    funext s; unfold dpPrefix getSparse
    simp only [List.foldl_cons, List.foldl_nil, zero_add]
    by_cases hs : s = 0
    · subst hs; simp
    · have hbf1 : (0 == s) = false := beq_false_of_ne (Ne.symm hs)
      have hbf2 : (s == 0) = false := beq_false_of_ne hs
      simp [hbf1, hbf2]
  have hscaleS : ∀ q : ℕ, (fun s => c * dpPrefix g ex (q + 1) s) =
      stepFn (stepsAt g q) (ex q) (fun s => c * dpPrefix g ex q s) := fun q =>
    (stepFn_scale (stepsAt g q) (ex q) c (dpPrefix g ex q)).symm
  have hp4 : (fun s => c * dpPrefix g ex 4 s) = getSparse (vStartMaskS fl m.1) := by
    have h0 : stepsAt g 0 = [1, 2, 3] := by
      rw [stepsAt_eq g 0 hg (by omega)]
      have ha : 0 ≠ 2 * g - 1 := by omega
      have hb : 0 ≠ 2 * g - 2 := by omega
      have hc : 0 ≠ 2 * g - 3 := by omega
      simp [ha, hb, hc]
    have h1 : stepsAt g 1 = [1, 2, 3, 4] := by
      rw [stepsAt_eq g 1 hg (by omega)]
      have ha : 1 ≠ 2 * g - 1 := by omega
      have hb : 1 ≠ 2 * g - 2 := by omega
      have hc : 1 ≠ 2 * g - 3 := by omega
      simp [ha, hb, hc]
    have h2 : stepsAt g 2 = [1, 2, 3] := by
      rw [stepsAt_eq g 2 hg (by omega)]
      have ha : 2 ≠ 2 * g - 1 := by omega
      have hb : 2 ≠ 2 * g - 2 := by omega
      have hc : 2 ≠ 2 * g - 3 := by omega
      simp [ha, hb, hc]
    have h3 : stepsAt g 3 = [1, 2, 3, 4] := by
      rw [stepsAt_eq g 3 hg (by omega)]
      have ha : 3 ≠ 2 * g - 1 := by omega
      have hb : 3 ≠ 2 * g - 2 := by omega
      have hc : 3 ≠ 2 * g - 3 := by omega
      simp [ha, hb, hc]
    have he0 : ex 0 = startEx fl m.1 0 := by simp [ex, exOf]
    have he1 : ex 1 = startEx fl m.1 1 := by simp [ex, exOf]
    have he2 : ex 2 = startEx fl m.1 2 := by simp [ex, exOf]
    have he3 : ex 3 = startEx fl m.1 3 := by simp [ex, exOf]
    have hv0_lt : ∀ p ∈ ([(0, c)] : List (ℕ × ℤ)), p.1 < 120 := by simp
    unfold vStartMaskS
    rw [hscaleS 3, hscaleS 2, hscaleS 1, hscaleS 0, hscale0, h0, h1, h2, h3, he0, he1, he2, he3]
    have hv1 : getSparse (stepSparse [1, 2, 3] (startEx fl m.1 0) [(0, c)]) =
        stepFn [1, 2, 3] (startEx fl m.1 0) (getSparse [(0, c)]) :=
      funext (stepSparse_foldl_eq _ _ _ hv0_lt)
    have hv2 : getSparse (stepSparse [1, 2, 3, 4] (startEx fl m.1 1)
          (stepSparse [1, 2, 3] (startEx fl m.1 0) [(0, c)])) =
        stepFn [1, 2, 3, 4] (startEx fl m.1 1)
          (stepFn [1, 2, 3] (startEx fl m.1 0) (getSparse [(0, c)])) := by
      rw [← hv1]; exact funext (stepSparse_foldl_eq _ _ _ (stepSparse_lt_120 _ _ _))
    have hv3 : getSparse (stepSparse [1, 2, 3] (startEx fl m.1 2)
          (stepSparse [1, 2, 3, 4] (startEx fl m.1 1)
            (stepSparse [1, 2, 3] (startEx fl m.1 0) [(0, c)]))) =
        stepFn [1, 2, 3] (startEx fl m.1 2)
          (stepFn [1, 2, 3, 4] (startEx fl m.1 1)
            (stepFn [1, 2, 3] (startEx fl m.1 0) (getSparse [(0, c)]))) := by
      rw [← hv2]; exact funext (stepSparse_foldl_eq _ _ _ (stepSparse_lt_120 _ _ _))
    have hv4 : getSparse (stepSparse [1, 2, 3, 4] (startEx fl m.1 3)
          (stepSparse [1, 2, 3] (startEx fl m.1 2)
            (stepSparse [1, 2, 3, 4] (startEx fl m.1 1)
              (stepSparse [1, 2, 3] (startEx fl m.1 0) [(0, c)])))) =
        stepFn [1, 2, 3, 4] (startEx fl m.1 3)
          (stepFn [1, 2, 3] (startEx fl m.1 2)
            (stepFn [1, 2, 3, 4] (startEx fl m.1 1)
              (stepFn [1, 2, 3] (startEx fl m.1 0) (getSparse [(0, c)])))) := by
      rw [← hv3]; exact funext (stepSparse_foldl_eq _ _ _ (stepSparse_lt_120 _ _ _))
    exact hv4.symm
  have hmid : ∀ k : ℕ, k ≤ g - 4 →
      (fun s => c * dpPrefix g ex (4 + 2 * k) s) =
        stepPairFn^[k] (getSparse (vStartMaskS fl m.1)) := by
    intro k
    induction k with
    | zero => intro _; simpa using hp4
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', ← ih (by omega)]
      have hst1 : stepsAt g (4 + 2 * j) = [1, 2, 3] := by
        rw [stepsAt_eq g (4 + 2 * j) hg (by omega)]
        have ha : 4 + 2 * j ≠ 2 * g - 1 := by omega
        have hb : 4 + 2 * j ≠ 2 * g - 2 := by omega
        have hc : 4 + 2 * j ≠ 2 * g - 3 := by omega
        have hd : (4 + 2 * j) % 2 = 0 := by omega
        simp [ha, hb, hc, hd]
      have hst2 : stepsAt g (4 + 2 * j + 1) = [1, 2, 3, 4] := by
        rw [stepsAt_eq g (4 + 2 * j + 1) hg (by omega)]
        have ha : 4 + 2 * j + 1 ≠ 2 * g - 1 := by omega
        have hb : 4 + 2 * j + 1 ≠ 2 * g - 2 := by omega
        have hc : 4 + 2 * j + 1 ≠ 2 * g - 3 := by omega
        have hd : (4 + 2 * j + 1) % 2 ≠ 0 := by omega
        simp [ha, hb, hc, hd]
      have he1 : ex (4 + 2 * j) = 0 := by
        unfold ex exOf
        have ha : ¬ (4 + 2 * j < 4) := by omega
        have hb : ¬ (2 * g - 3 ≤ 4 + 2 * j) := by omega
        simp [ha, hb]
      have he2 : ex (4 + 2 * j + 1) = 0 := by
        unfold ex exOf
        have ha : ¬ (4 + 2 * j + 1 < 4) := by omega
        have hb : ¬ (2 * g - 3 ≤ 4 + 2 * j + 1) := by omega
        simp [ha, hb]
      have hidx : 4 + 2 * (j + 1) = (4 + 2 * j + 1) + 1 := by omega
      rw [hidx, hscaleS (4 + 2 * j + 1), hscaleS (4 + 2 * j), hst1, hst2, he1, he2]
      rfl
  have h2g4 : 4 + 2 * (g - 4) = 2 * g - 4 := by omega
  have hbase := hmid (g - 4) le_rfl
  rw [h2g4] at hbase
  have hend : c * dpPrefix g ex (2 * g) 0 =
      applyEndFn (endEx fl m.1 0) (endEx fl m.1 1) (endEx fl m.1 2)
        (fun s => c * dpPrefix g ex (2 * g - 4) s) := by
    have hidx0 : 2 * g = (2 * g - 1) + 1 := by omega
    have hidx1 : 2 * g - 1 = (2 * g - 2) + 1 := by omega
    have hidx2 : 2 * g - 2 = (2 * g - 3) + 1 := by omega
    have hidx3 : 2 * g - 3 = (2 * g - 4) + 1 := by omega
    have hst_m1 : stepsAt g (2 * g - 1) = [] := by rw [stepsAt_eq g (2 * g - 1) hg (by omega)]; simp
    have hst_m2 : stepsAt g (2 * g - 2) = [1] := by
      rw [stepsAt_eq g (2 * g - 2) hg (by omega)]
      have : 2 * g - 2 ≠ 2 * g - 1 := by omega
      simp [this]
    have hst_m3 : stepsAt g (2 * g - 3) = [1, 2] := by
      rw [stepsAt_eq g (2 * g - 3) hg (by omega)]
      have h1 : 2 * g - 3 ≠ 2 * g - 1 := by omega
      have h2 : 2 * g - 3 ≠ 2 * g - 2 := by omega
      simp [h1, h2]
    have hst_m4 : stepsAt g (2 * g - 4) = [1, 2, 3] := by
      rw [stepsAt_eq g (2 * g - 4) hg (by omega)]
      have h1 : 2 * g - 4 ≠ 2 * g - 1 := by omega
      have h2 : 2 * g - 4 ≠ 2 * g - 2 := by omega
      have h3 : 2 * g - 4 ≠ 2 * g - 3 := by omega
      have h4 : (2 * g - 4) % 2 = 0 := by omega
      simp [h1, h2, h3, h4]
    have he_m4 : ex (2 * g - 4) = 0 := by
      unfold ex exOf
      have h1 : ¬ (2 * g - 4 < 4) := by omega
      have h2 : ¬ (2 * g - 3 ≤ 2 * g - 4) := by omega
      simp [h1, h2]
    have he_m3 : ex (2 * g - 3) = endEx fl m.1 0 := by
      unfold ex exOf
      have h1 : ¬ (2 * g - 3 < 4) := by omega
      simp [h1]
    have he_m2 : ex (2 * g - 2) = endEx fl m.1 1 := by
      unfold ex exOf
      have h1 : ¬ (2 * g - 2 < 4) := by omega
      have h2 : 2 * g - 3 ≤ 2 * g - 2 := by omega
      have h3 : (2 * g - 2) - (2 * g - 3) = 1 := by omega
      simp [h1, h2, h3]
    have he_m1 : ex (2 * g - 1) = endEx fl m.1 2 := by
      unfold ex exOf
      have h1 : ¬ (2 * g - 1 < 4) := by omega
      have h2 : 2 * g - 3 ≤ 2 * g - 1 := by omega
      have h3 : (2 * g - 1) - (2 * g - 3) = 2 := by omega
      simp [h1, h2, h3]
    have hfun : (fun s => c * dpPrefix g ex (2 * g) s) =
        stepFn [] (endEx fl m.1 2) (stepFn [1] (endEx fl m.1 1)
          (stepFn [1, 2] (endEx fl m.1 0) (stepFn [1, 2, 3] 0
            (fun s => c * dpPrefix g ex (2 * g - 4) s)))) := by
      conv_lhs => rw [hidx0, hscaleS (2 * g - 1), hst_m1, he_m1]
      conv_lhs => arg 3; rw [hidx1, hscaleS (2 * g - 2), hst_m2, he_m2]
      conv_lhs => arg 3; arg 3; rw [hidx2, hscaleS (2 * g - 3), hst_m3, he_m3]
      conv_lhs => arg 3; arg 3; arg 3; rw [hidx3, hscaleS (2 * g - 4), hst_m4, he_m4]
    exact congrFun hfun 0
  rw [hend, hbase]

/-- Main Alon-Tarsi list-colouring theorem for `C_g^+` (`g ≥ 7`):
    even positions `2*i` (spokes) have list size `≥ 4`, odd positions `2*i+1` (cycle edges) have list size `≥ 6`.
    Then there is a list-colouring avoiding all conflicts of `C_g^+` (distance `≤ 3` from even, `≤ 4` from odd). -/
lemma list_color_Cg_plus (g : ℕ) (hg : 7 ≤ g)
    (L : Fin (2 * g) → Finset (Fin 10))
    (hL : ∀ i : Fin (2 * g), (if i.1 % 2 = 0 then 4 else 6) ≤ (L i).card) :
    ∃ f : Fin (2 * g) → Fin 10,
      (∀ i, f i ∈ L i) ∧
      (∀ (a : Fin (2 * g)) (st : ℕ),
        ((a.1 % 2 = 0 ∧ st ∈ ([1, 2, 3] : List ℕ)) ∨
         (a.1 % 2 = 1 ∧ st ∈ ([1, 2, 3, 4] : List ℕ))) →
        f a ≠ f ⟨(a.1 + st) % (2 * g), Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨fl, hpm⟩ := dpEvalS_exists_pm_one g hg
  have hne : ((eulerianDiff (arcsC g hg fl) : ℤ) : F) ≠ 0 := by
    rw [eulerianDiff_arcsC_eq_dpEvalS g hg fl]
    rcases hpm with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hdeg : ∀ i : Fin (2 * g), outDeg (arcsC g hg fl) i < (L i).card := by
    intro i
    have h1 := outDeg_arcsC_le g hg fl i
    have h2 := hL i
    split_ifs at h1 h2 <;> omega
  obtain ⟨f, hfL, hfcol⟩ := list_color_of_alon_tarsi (arcsC g hg fl) hne L hdeg
  refine ⟨f, hfL, fun a st hst => ?_⟩
  rcases arcsC_covers_step g hg fl a st hst with hmem | hmem
  · exact hfcol _ hmem
  · exact (hfcol _ hmem).symm

end AlonTarsi


-- ============================================================================
-- Section 4: Verified Combinatorial Nullstellensatz certificates
-- ============================================================================

section CNCerts

-- 4.1: C4 with 0 diagonals (8 edges: 0..3 cycle K4, 4..7 spokes C4)

def adjC4_0 (i j : Fin 8) : Bool :=
  if i == j then false
  else if i.1 < 4 && j.1 < 4 then true
  else if i.1 < 4 || j.1 < 4 then true
  else
    let a := i.1 - 4; let b := j.1 - 4
    (a + 1) % 4 == b || (b + 1) % 4 == a

def capsC4_0 : Fin 8 → ℕ := ![5, 5, 5, 5, 3, 3, 3, 3]

def ordC4_0 : Fin 8 → Fin 8 := ![2, 0, 4, 5, 6, 7, 3, 1]
def ordInvC4_0 : Fin 8 → Fin 8 := ![1, 7, 0, 6, 2, 3, 4, 5]
def dC4_0 : Fin 8 → ℕ := ![2, 3, 3, 3, 3, 3, 4, 5]
lemma certC4_0_ok : checkCNCert adjC4_0 capsC4_0 ordC4_0 ordInvC4_0 dC4_0 = true := by decide

-- 4.2: K_{2,3} (Case 4B, 9 edges: 0..5 internal K6, 6..8 spokes, mask in Fin 7)

def spkAdj4B (m : Fin 7) (u v : ℕ) : Bool :=
  if (u == 6 && v == 7) || (u == 7 && v == 6) then bitOn m.1 0
  else if (u == 6 && v == 8) || (u == 8 && v == 6) then bitOn m.1 1
  else if (u == 7 && v == 8) || (u == 8 && v == 7) then bitOn m.1 2
  else false

def adj4B (m : Fin 7) (i j : Fin 9) : Bool :=
  if i == j then false
  else if i.1 < 6 || j.1 < 6 then true
  else spkAdj4B m i.1 j.1

def caps4B (m : Fin 7) (i : Fin 9) : ℕ :=
  if i.1 < 6 then 7
  else
    let deg := (if spkAdj4B m i.1 6 then 1 else 0) +
               (if spkAdj4B m i.1 7 then 1 else 0) +
               (if spkAdj4B m i.1 8 then 1 else 0)
    3 + deg

def ord4B : ℕ → Fin 9 → Fin 9
  | 0 => ![4, 2, 1, 6, 7, 8, 3, 0, 5]
  | 1 => ![3, 2, 0, 6, 8, 7, 4, 5, 1]
  | 2 => ![0, 5, 2, 6, 7, 8, 1, 3, 4]
  | 3 => ![3, 1, 5, 6, 7, 8, 4, 0, 2]
  | 4 => ![5, 8, 0, 6, 3, 7, 1, 2, 4]
  | 5 => ![7, 2, 4, 5, 6, 8, 3, 1, 0]
  | 6 => ![8, 3, 4, 0, 6, 7, 5, 1, 2]
  | _ => id
def ordInv4B : ℕ → Fin 9 → Fin 9
  | 0 => ![7, 2, 1, 6, 0, 8, 3, 4, 5]
  | 1 => ![2, 8, 1, 0, 6, 7, 3, 5, 4]
  | 2 => ![0, 6, 2, 7, 8, 1, 3, 4, 5]
  | 3 => ![7, 1, 8, 0, 6, 2, 3, 4, 5]
  | 4 => ![2, 6, 7, 4, 8, 0, 3, 5, 1]
  | 5 => ![8, 7, 1, 6, 2, 3, 4, 0, 5]
  | 6 => ![3, 7, 8, 1, 2, 6, 4, 5, 0]
  | _ => id
def d4B : ℕ → Fin 9 → ℕ
  | 0 => ![1, 2, 3, 3, 3, 3, 5, 6, 7]
  | 1 => ![1, 2, 3, 3, 3, 4, 5, 6, 7]
  | 2 => ![1, 2, 3, 3, 3, 4, 5, 6, 7]
  | 3 => ![0, 2, 3, 4, 4, 4, 5, 6, 7]
  | 4 => ![1, 1, 3, 3, 4, 4, 5, 6, 7]
  | 5 => ![0, 2, 3, 4, 4, 4, 5, 6, 7]
  | 6 => ![0, 2, 3, 4, 4, 4, 5, 6, 7]
  | _ => fun _ => 0
lemma cert4B_ok : ∀ m : Fin 7, checkCNCert (adj4B m) (caps4B m) (ord4B m.1) (ordInv4B m.1) (d4B m.1) = true := by decide

-- 4.3: C4 with opposite spoke chord (Case 4C-1: P0, P1, P2; 11 edges)

def edgeEnds4C1 (outerMap : Fin 4 → ℕ) : Fin 11 → ℕ × ℕ
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (1, 2)
  | ⟨2, _⟩ => (2, 3)
  | ⟨3, _⟩ => (3, 0)
  | ⟨4, _⟩ => (0, 4)
  | ⟨5, _⟩ => (2, 5)
  | ⟨6, _⟩ => (4, 5)
  | ⟨7, _⟩ => (1, 6 + outerMap 0)
  | ⟨8, _⟩ => (3, 6 + outerMap 1)
  | ⟨9, _⟩ => (4, 6 + outerMap 2)
  | ⟨10, _⟩ => (5, 6 + outerMap 3)

def extAdj4C1 (outerMap : Fin 4 → ℕ) (outerAdj : ℕ → ℕ → Bool) (u v : ℕ) : Bool :=
  let hAdj : Bool :=
    (u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 2 && v == 1) ||
    (u == 2 && v == 3) || (u == 3 && v == 2) ||
    (u == 3 && v == 0) || (u == 0 && v == 3) ||
    (u == 0 && v == 4) || (u == 4 && v == 0) ||
    (u == 2 && v == 5) || (u == 5 && v == 2) ||
    (u == 4 && v == 5) || (u == 5 && v == 4)
  let sAdj : Bool :=
    (u == 1 && v == 6 + outerMap 0) || (v == 1 && u == 6 + outerMap 0) ||
    (u == 3 && v == 6 + outerMap 1) || (v == 3 && u == 6 + outerMap 1) ||
    (u == 4 && v == 6 + outerMap 2) || (v == 4 && u == 6 + outerMap 2) ||
    (u == 5 && v == 6 + outerMap 3) || (v == 5 && u == 6 + outerMap 3)
  let oAdj : Bool :=
    if u >= 6 && v >= 6 then outerAdj (u - 6) (v - 6) else false
  hAdj || sAdj || oAdj

def adj4C1 (outerMap : Fin 4 → ℕ) (outerAdj : ℕ → ℕ → Bool) (i j : Fin 11) : Bool :=
  if i == j then false
  else
    let (u1, v1) := edgeEnds4C1 outerMap i
    let (u2, v2) := edgeEnds4C1 outerMap j
    let ea := extAdj4C1 outerMap outerAdj
    (u1 == u2) || (u1 == v2) || (v1 == u2) || (v1 == v2) ||
    ea u1 u2 || ea u1 v2 || ea v1 u2 || ea v1 v2

def degToH4C1 (outerMap : Fin 4 → ℕ) (w : ℕ) : ℕ :=
  (if outerMap 0 == w then 1 else 0) +
  (if outerMap 1 == w then 1 else 0) +
  (if outerMap 2 == w then 1 else 0) +
  (if outerMap 3 == w then 1 else 0)

def degOut4C1 (nOut : ℕ) (outerAdj : ℕ → ℕ → Bool) (w : ℕ) : ℕ :=
  ((List.range nOut).filter fun z => outerAdj w z).length

def rem4C1 (nOut : ℕ) (outerMap : Fin 4 → ℕ) (outerAdj : ℕ → ℕ → Bool) (w : ℕ) : ℕ :=
  3 - (degToH4C1 outerMap w + degOut4C1 nOut outerAdj w)

def outerPairs (nOut : ℕ) : List (ℕ × ℕ) :=
  (List.range nOut).flatMap fun a =>
    ((List.range nOut).filter fun b => decide (a < b)).map fun b => (a, b)

def caps4C1 (nOut : ℕ) (outerMap : Fin 4 → ℕ) (outerAdj : ℕ → ℕ → Bool) (i : Fin 11) : ℕ :=
  let (x, y) := edgeEnds4C1 outerMap i
  let ea := extAdj4C1 outerMap outerAdj
  let inS : ℕ → Bool := fun w =>
    if i.1 < 7 then ea x (6 + w) || ea y (6 + w)
    else ea x (6 + w) || (6 + w == y) || ea y (6 + w)
  let oeCnt := ((outerPairs nOut).filter fun p =>
    outerAdj p.1 p.2 && (inS p.1 || inS p.2)).length
  let remSum := (((List.range nOut).filter inS).map fun w => rem4C1 nOut outerMap outerAdj w).sum
  let extra := if i.1 < 7 then 0 else 2 * rem4C1 nOut outerMap outerAdj (y - 6)
  9 - (oeCnt + remSum + extra)

def valid4C1 (nOut : ℕ) (outerMap : Fin 4 → ℕ) (outerAdj : ℕ → ℕ → Bool) : Bool :=
  let degOk := (List.range nOut).all fun w =>
    decide (degToH4C1 outerMap w + degOut4C1 nOut outerAdj w ≤ 3)
  let ea := extAdj4C1 outerMap outerAdj
  let tfOk := (List.range (6 + nOut)).all fun u =>
    (List.range (6 + nOut)).all fun v =>
      !(ea u v) || (List.range (6 + nOut)).all fun w => !(ea u w && ea v w)
  degOk && tfOk

-- P2: outerMap = ![0, 1, 0, 1], nOut = 2, mask in Fin 2
def omapP2 : Fin 4 → ℕ := ![0, 1, 0, 1]
def oadjP2 (m : Fin 2) (a b : ℕ) : Bool :=
  if (a == 0 && b == 1) || (a == 1 && b == 0) then bitOn m.1 0 else false

def ordP2 : ℕ → Fin 11 → Fin 11
  | 0 => ![1, 3, 4, 10, 9, 5, 0, 7, 8, 6, 2]
  | 1 => ![6, 5, 4, 3, 1, 0, 7, 8, 2, 9, 10]
  | _ => id
def ordInvP2 : ℕ → Fin 11 → Fin 11
  | 0 => ![6, 0, 10, 1, 2, 5, 9, 7, 8, 4, 3]
  | 1 => ![5, 4, 8, 3, 2, 1, 0, 6, 7, 9, 10]
  | _ => id
def dP2 : ℕ → Fin 11 → ℕ
  | 0 => ![0, 1, 3, 3, 4, 6, 6, 6, 6, 7, 8]
  | 1 => ![0, 1, 2, 3, 4, 5, 6, 8, 8, 8, 8]
  | _ => fun _ => 0
lemma certP2_ok : ∀ m : Fin 2, checkCNCert (adj4C1 omapP2 (oadjP2 m)) (caps4C1 2 omapP2 (oadjP2 m)) (ordP2 m.1) (ordInvP2 m.1) (dP2 m.1) = true := by decide

-- P1: outerMap = ![0, 1, 0, 2], nOut = 3, mask in Fin 8
def omapP1 : Fin 4 → ℕ := ![0, 1, 0, 2]
def oadjP1 (m : Fin 8) (a b : ℕ) : Bool :=
  if (a == 0 && b == 1) || (a == 1 && b == 0) then bitOn m.1 0
  else if (a == 0 && b == 2) || (a == 2 && b == 0) then bitOn m.1 1
  else if (a == 1 && b == 2) || (a == 2 && b == 1) then bitOn m.1 2
  else false

def ordP1 : ℕ → Fin 11 → Fin 11
  | 0 => ![2, 10, 5, 8, 1, 4, 3, 6, 7, 9, 0]
  | 1 => ![4, 5, 2, 10, 1, 0, 8, 6, 7, 3, 9]
  | 2 => ![5, 4, 7, 2, 8, 10, 1, 3, 6, 9, 0]
  | 4 => ![3, 4, 8, 5, 10, 1, 2, 6, 7, 9, 0]
  | 5 => ![5, 2, 1, 8, 10, 4, 7, 6, 9, 3, 0]
  | 6 => ![0, 4, 2, 5, 8, 1, 6, 10, 3, 7, 9]
  | _ => id
def ordInvP1 : ℕ → Fin 11 → Fin 11
  | 0 => ![10, 4, 0, 6, 5, 2, 7, 8, 3, 9, 1]
  | 1 => ![5, 4, 2, 9, 0, 1, 7, 8, 6, 10, 3]
  | 2 => ![10, 6, 3, 7, 1, 0, 8, 2, 4, 9, 5]
  | 4 => ![10, 5, 6, 0, 1, 3, 7, 8, 2, 9, 4]
  | 5 => ![10, 2, 1, 9, 5, 0, 7, 6, 3, 8, 4]
  | 6 => ![0, 5, 2, 8, 1, 3, 6, 9, 4, 10, 7]
  | _ => id
def dP1 : ℕ → Fin 11 → ℕ
  | 0 => ![1, 1, 2, 3, 4, 5, 5, 6, 6, 6, 8]
  | 1 => ![1, 2, 2, 3, 5, 5, 5, 6, 6, 7, 7]
  | 2 => ![0, 2, 2, 3, 3, 5, 6, 6, 6, 7, 8]
  | 4 => ![0, 2, 2, 3, 3, 6, 6, 6, 6, 6, 8]
  | 5 => ![0, 1, 4, 4, 4, 5, 5, 6, 6, 7, 8]
  | 6 => ![0, 2, 2, 3, 4, 5, 6, 6, 7, 7, 7]
  | _ => fun _ => 0
lemma certP1_ok : ∀ m : Fin 8, valid4C1 3 omapP1 (oadjP1 m) = true → checkCNCert (adj4C1 omapP1 (oadjP1 m)) (caps4C1 3 omapP1 (oadjP1 m)) (ordP1 m.1) (ordInvP1 m.1) (dP1 m.1) = true := by decide

-- P0: outerMap = ![0, 1, 2, 3], nOut = 4, mask in Fin 64
def omapP0 : Fin 4 → ℕ := ![0, 1, 2, 3]
def oadjP0 (m : Fin 64) (a b : ℕ) : Bool :=
  if (a == 0 && b == 1) || (a == 1 && b == 0) then bitOn m.1 0
  else if (a == 0 && b == 2) || (a == 2 && b == 0) then bitOn m.1 1
  else if (a == 0 && b == 3) || (a == 3 && b == 0) then bitOn m.1 2
  else if (a == 1 && b == 2) || (a == 2 && b == 1) then bitOn m.1 3
  else if (a == 1 && b == 3) || (a == 3 && b == 1) then bitOn m.1 4
  else if (a == 2 && b == 3) || (a == 3 && b == 2) then bitOn m.1 5
  else false

def ordP0 : ℕ → Fin 11 → Fin 11
  | 0 => ![8, 4, 9, 7, 10, 5, 3, 6, 1, 0, 2]
  | 1 => ![5, 0, 7, 9, 10, 1, 8, 6, 4, 2, 3]
  | 2 => ![4, 5, 8, 10, 3, 7, 9, 6, 1, 0, 2]
  | 3 => ![4, 0, 9, 10, 3, 7, 8, 2, 6, 5, 1]
  | 4 => ![5, 4, 8, 9, 2, 7, 10, 6, 0, 1, 3]
  | 5 => ![5, 1, 10, 9, 2, 7, 8, 3, 6, 4, 0]
  | 6 => ![8, 0, 4, 9, 10, 1, 6, 7, 5, 2, 3]
  | 8 => ![4, 5, 7, 10, 0, 8, 9, 6, 2, 3, 1]
  | 9 => ![4, 3, 9, 10, 0, 8, 7, 1, 6, 5, 2]
  | 10 => ![5, 7, 10, 4, 0, 8, 6, 9, 1, 2, 3]
  | 12 => ![4, 8, 5, 1, 7, 9, 10, 6, 3, 0, 2]
  | 13 => ![5, 7, 4, 9, 10, 1, 6, 8, 3, 0, 2]
  | 14 => ![5, 2, 8, 4, 3, 7, 10, 0, 6, 9, 1]
  | 16 => ![5, 4, 7, 9, 1, 8, 10, 6, 3, 2, 0]
  | 17 => ![5, 2, 10, 9, 1, 8, 7, 0, 6, 4, 3]
  | 18 => ![4, 7, 5, 2, 8, 9, 10, 6, 0, 3, 1]
  | 19 => ![5, 8, 4, 9, 10, 2, 6, 7, 0, 3, 1]
  | 20 => ![4, 7, 9, 5, 1, 8, 6, 10, 0, 3, 2]
  | 22 => ![4, 3, 8, 5, 2, 7, 9, 1, 6, 10, 0]
  | 24 => ![7, 3, 4, 9, 10, 2, 6, 8, 5, 1, 0]
  | 26 => ![5, 1, 7, 4, 0, 8, 10, 3, 6, 9, 2]
  | 28 => ![4, 0, 7, 5, 1, 8, 9, 2, 6, 10, 3]
  | 30 => ![0, 5, 2, 3, 6, 4, 7, 8, 9, 10, 1]
  | 32 => ![3, 5, 4, 7, 8, 9, 10, 1, 6, 0, 2]
  | 33 => ![4, 0, 7, 1, 8, 9, 10, 6, 5, 2, 3]
  | 34 => ![1, 8, 5, 10, 0, 7, 9, 6, 4, 2, 3]
  | 35 => ![2, 0, 4, 8, 10, 3, 7, 9, 6, 5, 1]
  | 36 => ![0, 8, 4, 9, 1, 7, 10, 6, 5, 3, 2]
  | 37 => ![3, 1, 5, 8, 9, 2, 7, 10, 6, 4, 0]
  | 40 => ![2, 7, 5, 10, 3, 8, 9, 6, 4, 1, 0]
  | 41 => ![1, 3, 4, 7, 10, 0, 8, 9, 6, 5, 2]
  | 44 => ![0, 5, 1, 3, 7, 8, 4, 6, 9, 10, 2]
  | 45 => ![4, 1, 7, 8, 5, 9, 10, 3, 6, 0, 2]
  | 48 => ![3, 7, 4, 9, 2, 8, 10, 6, 5, 0, 1]
  | 49 => ![0, 2, 5, 7, 9, 1, 8, 10, 6, 4, 3]
  | 50 => ![3, 5, 2, 0, 8, 7, 4, 6, 9, 10, 1]
  | 51 => ![4, 2, 8, 7, 5, 9, 10, 0, 6, 3, 1]
  | _ => id
def ordInvP0 : ℕ → Fin 11 → Fin 11
  | 0 => ![9, 8, 10, 6, 1, 5, 7, 3, 0, 2, 4]
  | 1 => ![1, 5, 9, 10, 8, 0, 7, 2, 6, 3, 4]
  | 2 => ![9, 8, 10, 4, 0, 1, 7, 5, 2, 6, 3]
  | 3 => ![1, 10, 7, 4, 0, 9, 8, 5, 6, 2, 3]
  | 4 => ![8, 9, 4, 10, 1, 0, 7, 5, 2, 3, 6]
  | 5 => ![10, 1, 4, 7, 9, 0, 8, 5, 6, 3, 2]
  | 6 => ![1, 5, 9, 10, 2, 8, 6, 7, 0, 3, 4]
  | 8 => ![4, 10, 8, 9, 0, 1, 7, 2, 5, 6, 3]
  | 9 => ![4, 7, 10, 1, 0, 9, 8, 6, 5, 2, 3]
  | 10 => ![4, 8, 9, 10, 3, 0, 6, 1, 5, 7, 2]
  | 12 => ![9, 3, 10, 8, 0, 2, 7, 4, 1, 5, 6]
  | 13 => ![9, 5, 10, 8, 2, 0, 6, 1, 7, 3, 4]
  | 14 => ![7, 10, 1, 4, 3, 0, 8, 5, 2, 9, 6]
  | 16 => ![10, 4, 9, 8, 1, 0, 7, 2, 5, 3, 6]
  | 17 => ![7, 4, 1, 10, 9, 0, 8, 6, 5, 3, 2]
  | 18 => ![8, 10, 3, 9, 0, 2, 7, 1, 4, 5, 6]
  | 19 => ![8, 10, 5, 9, 2, 0, 6, 7, 1, 3, 4]
  | 20 => ![8, 4, 10, 9, 0, 3, 6, 1, 5, 2, 7]
  | 22 => ![10, 7, 4, 1, 0, 3, 8, 5, 2, 6, 9]
  | 24 => ![10, 9, 5, 1, 2, 8, 6, 0, 7, 3, 4]
  | 26 => ![4, 1, 10, 7, 3, 0, 8, 2, 5, 9, 6]
  | 28 => ![1, 4, 7, 10, 0, 3, 8, 2, 5, 6, 9]
  | 30 => ![0, 10, 2, 3, 5, 1, 4, 6, 7, 8, 9]
  | 32 => ![9, 7, 10, 0, 2, 1, 8, 3, 4, 5, 6]
  | 33 => ![1, 3, 9, 10, 0, 8, 7, 2, 4, 5, 6]
  | 34 => ![4, 0, 9, 10, 8, 2, 7, 5, 1, 6, 3]
  | 35 => ![1, 10, 0, 5, 2, 9, 8, 6, 3, 7, 4]
  | 36 => ![0, 4, 10, 9, 2, 8, 7, 5, 1, 3, 6]
  | 37 => ![10, 1, 5, 0, 9, 2, 8, 6, 3, 4, 7]
  | 40 => ![10, 9, 0, 4, 8, 2, 7, 1, 5, 6, 3]
  | 41 => ![5, 0, 10, 1, 2, 9, 8, 3, 6, 7, 4]
  | 44 => ![0, 2, 10, 3, 6, 1, 7, 4, 5, 8, 9]
  | 45 => ![9, 1, 10, 7, 0, 4, 8, 2, 3, 5, 6]
  | 48 => ![9, 10, 4, 0, 2, 8, 7, 1, 5, 3, 6]
  | 49 => ![0, 5, 1, 10, 9, 2, 8, 3, 6, 4, 7]
  | 50 => ![3, 10, 2, 0, 6, 1, 7, 5, 4, 8, 9]
  | 51 => ![7, 10, 1, 9, 0, 4, 8, 3, 2, 5, 6]
  | _ => id
def dP0 : ℕ → Fin 11 → ℕ
  | 0 => ![0, 1, 2, 3, 3, 5, 5, 5, 6, 7, 7]
  | 1 => ![2, 2, 2, 3, 3, 4, 4, 5, 6, 7, 7]
  | 2 => ![0, 2, 3, 3, 4, 4, 4, 5, 6, 7, 7]
  | 3 => ![1, 3, 3, 3, 4, 4, 4, 5, 5, 7, 7]
  | 4 => ![0, 2, 3, 3, 4, 4, 4, 5, 6, 7, 7]
  | 5 => ![1, 3, 3, 3, 4, 4, 4, 5, 5, 7, 7]
  | 6 => ![0, 1, 2, 3, 4, 5, 5, 5, 7, 7, 7]
  | 8 => ![0, 2, 3, 3, 4, 4, 4, 5, 6, 7, 7]
  | 9 => ![1, 3, 3, 3, 4, 4, 4, 5, 5, 7, 7]
  | 10 => ![0, 1, 3, 4, 4, 4, 5, 5, 6, 7, 7]
  | 12 => ![1, 2, 3, 3, 4, 4, 4, 5, 6, 7, 7]
  | 13 => ![1, 1, 2, 4, 4, 5, 5, 5, 6, 7, 7]
  | 14 => ![3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 7]
  | 16 => ![0, 2, 3, 3, 4, 4, 4, 5, 6, 7, 7]
  | 17 => ![1, 3, 3, 3, 4, 4, 4, 5, 5, 7, 7]
  | 18 => ![1, 2, 3, 3, 4, 4, 4, 5, 6, 7, 7]
  | 19 => ![1, 1, 2, 4, 4, 5, 5, 5, 6, 7, 7]
  | 20 => ![0, 1, 3, 4, 4, 4, 5, 5, 6, 7, 7]
  | 22 => ![3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 7]
  | 24 => ![0, 1, 2, 3, 4, 5, 5, 5, 7, 7, 7]
  | 26 => ![3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 7]
  | 28 => ![3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 7]
  | 30 => ![0, 4, 4, 4, 4, 5, 5, 5, 5, 5, 7]
  | 32 => ![0, 2, 3, 3, 3, 4, 4, 5, 6, 7, 7]
  | 33 => ![0, 1, 2, 3, 4, 4, 4, 6, 7, 7, 7]
  | 34 => ![1, 1, 2, 2, 3, 4, 5, 6, 7, 7, 7]
  | 35 => ![0, 1, 2, 4, 4, 5, 5, 5, 6, 7, 7]
  | 36 => ![1, 1, 2, 2, 3, 4, 5, 6, 7, 7, 7]
  | 37 => ![0, 1, 2, 4, 4, 5, 5, 5, 6, 7, 7]
  | 40 => ![1, 1, 2, 2, 3, 4, 5, 6, 7, 7, 7]
  | 41 => ![0, 1, 2, 4, 4, 5, 5, 5, 6, 7, 7]
  | 44 => ![0, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6]
  | 45 => ![0, 2, 2, 3, 4, 5, 5, 6, 6, 7, 7]
  | 48 => ![1, 1, 2, 2, 3, 4, 5, 6, 7, 7, 7]
  | 49 => ![0, 1, 2, 4, 4, 5, 5, 5, 6, 7, 7]
  | 50 => ![0, 4, 4, 4, 4, 4, 5, 5, 5, 5, 6]
  | 51 => ![0, 2, 2, 3, 4, 5, 5, 6, 6, 7, 7]
  | _ => fun _ => 0
lemma certP0_m0 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨0, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨0, by decide⟩)) (ordP0 0) (ordInvP0 0) (dP0 0) = true := by decide
lemma certP0_m1 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨1, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨1, by decide⟩)) (ordP0 1) (ordInvP0 1) (dP0 1) = true := by decide
lemma certP0_m2 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨2, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨2, by decide⟩)) (ordP0 2) (ordInvP0 2) (dP0 2) = true := by decide
lemma certP0_m3 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨3, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨3, by decide⟩)) (ordP0 3) (ordInvP0 3) (dP0 3) = true := by decide
lemma certP0_m4 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨4, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨4, by decide⟩)) (ordP0 4) (ordInvP0 4) (dP0 4) = true := by decide
lemma certP0_m5 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨5, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨5, by decide⟩)) (ordP0 5) (ordInvP0 5) (dP0 5) = true := by decide
lemma certP0_m6 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨6, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨6, by decide⟩)) (ordP0 6) (ordInvP0 6) (dP0 6) = true := by decide
lemma certP0_m8 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨8, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨8, by decide⟩)) (ordP0 8) (ordInvP0 8) (dP0 8) = true := by decide
lemma certP0_m9 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨9, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨9, by decide⟩)) (ordP0 9) (ordInvP0 9) (dP0 9) = true := by decide
lemma certP0_m10 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨10, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨10, by decide⟩)) (ordP0 10) (ordInvP0 10) (dP0 10) = true := by decide
lemma certP0_m12 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨12, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨12, by decide⟩)) (ordP0 12) (ordInvP0 12) (dP0 12) = true := by decide
lemma certP0_m13 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨13, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨13, by decide⟩)) (ordP0 13) (ordInvP0 13) (dP0 13) = true := by decide
lemma certP0_m14 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨14, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨14, by decide⟩)) (ordP0 14) (ordInvP0 14) (dP0 14) = true := by decide
lemma certP0_m16 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨16, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨16, by decide⟩)) (ordP0 16) (ordInvP0 16) (dP0 16) = true := by decide
lemma certP0_m17 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨17, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨17, by decide⟩)) (ordP0 17) (ordInvP0 17) (dP0 17) = true := by decide
lemma certP0_m18 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨18, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨18, by decide⟩)) (ordP0 18) (ordInvP0 18) (dP0 18) = true := by decide
lemma certP0_m19 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨19, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨19, by decide⟩)) (ordP0 19) (ordInvP0 19) (dP0 19) = true := by decide
lemma certP0_m20 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨20, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨20, by decide⟩)) (ordP0 20) (ordInvP0 20) (dP0 20) = true := by decide
lemma certP0_m22 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨22, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨22, by decide⟩)) (ordP0 22) (ordInvP0 22) (dP0 22) = true := by decide
lemma certP0_m24 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨24, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨24, by decide⟩)) (ordP0 24) (ordInvP0 24) (dP0 24) = true := by decide
lemma certP0_m26 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨26, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨26, by decide⟩)) (ordP0 26) (ordInvP0 26) (dP0 26) = true := by decide
lemma certP0_m28 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨28, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨28, by decide⟩)) (ordP0 28) (ordInvP0 28) (dP0 28) = true := by decide
lemma certP0_m30 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨30, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨30, by decide⟩)) (ordP0 30) (ordInvP0 30) (dP0 30) = true := by decide
lemma certP0_m32 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨32, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨32, by decide⟩)) (ordP0 32) (ordInvP0 32) (dP0 32) = true := by decide
lemma certP0_m33 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨33, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨33, by decide⟩)) (ordP0 33) (ordInvP0 33) (dP0 33) = true := by decide
lemma certP0_m34 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨34, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨34, by decide⟩)) (ordP0 34) (ordInvP0 34) (dP0 34) = true := by decide
lemma certP0_m35 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨35, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨35, by decide⟩)) (ordP0 35) (ordInvP0 35) (dP0 35) = true := by decide
lemma certP0_m36 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨36, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨36, by decide⟩)) (ordP0 36) (ordInvP0 36) (dP0 36) = true := by decide
lemma certP0_m37 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨37, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨37, by decide⟩)) (ordP0 37) (ordInvP0 37) (dP0 37) = true := by decide
lemma certP0_m40 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨40, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨40, by decide⟩)) (ordP0 40) (ordInvP0 40) (dP0 40) = true := by decide
lemma certP0_m41 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨41, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨41, by decide⟩)) (ordP0 41) (ordInvP0 41) (dP0 41) = true := by decide
lemma certP0_m44 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨44, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨44, by decide⟩)) (ordP0 44) (ordInvP0 44) (dP0 44) = true := by decide
lemma certP0_m45 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨45, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨45, by decide⟩)) (ordP0 45) (ordInvP0 45) (dP0 45) = true := by decide
lemma certP0_m48 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨48, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨48, by decide⟩)) (ordP0 48) (ordInvP0 48) (dP0 48) = true := by decide
lemma certP0_m49 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨49, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨49, by decide⟩)) (ordP0 49) (ordInvP0 49) (dP0 49) = true := by decide
lemma certP0_m50 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨50, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨50, by decide⟩)) (ordP0 50) (ordInvP0 50) (dP0 50) = true := by decide
lemma certP0_m51 : checkCNCert (adj4C1 omapP0 (oadjP0 ⟨51, by decide⟩)) (caps4C1 4 omapP0 (oadjP0 ⟨51, by decide⟩)) (ordP0 51) (ordInvP0 51) (dP0 51) = true := by decide

lemma certP0_invalid : ∀ m : Fin 64, valid4C1 4 omapP0 (oadjP0 m) = true → m.1 ∈ [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 26, 28, 30, 32, 33, 34, 35, 36, 37, 40, 41, 44, 45, 48, 49, 50, 51] := by decide

lemma certP0_ok (m : Fin 64) (hv : valid4C1 4 omapP0 (oadjP0 m) = true) : checkCNCert (adj4C1 omapP0 (oadjP0 m)) (caps4C1 4 omapP0 (oadjP0 m)) (ordP0 m.1) (ordInvP0 m.1) (dP0 m.1) = true := by
  have hmem := certP0_invalid m hv
  rcases m with ⟨k, hk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certP0_m0
  · exact certP0_m1
  · exact certP0_m2
  · exact certP0_m3
  · exact certP0_m4
  · exact certP0_m5
  · exact certP0_m6
  · exact certP0_m8
  · exact certP0_m9
  · exact certP0_m10
  · exact certP0_m12
  · exact certP0_m13
  · exact certP0_m14
  · exact certP0_m16
  · exact certP0_m17
  · exact certP0_m18
  · exact certP0_m19
  · exact certP0_m20
  · exact certP0_m22
  · exact certP0_m24
  · exact certP0_m26
  · exact certP0_m28
  · exact certP0_m30
  · exact certP0_m32
  · exact certP0_m33
  · exact certP0_m34
  · exact certP0_m35
  · exact certP0_m36
  · exact certP0_m37
  · exact certP0_m40
  · exact certP0_m41
  · exact certP0_m44
  · exact certP0_m45
  · exact certP0_m48
  · exact certP0_m49
  · exact certP0_m50
  · exact certP0_m51

-- 4.4: C5 (Case 3C, 10 edges: 0..4 cycle K5, 5..9 spokes, 5 diagonal bits in Fin 32)

def diagC5 (m : Fin 32) (a b : ℕ) : Bool :=
  (bitOn m.1 0 && ((a == 0 && b == 2) || (a == 2 && b == 0))) ||
  (bitOn m.1 1 && ((a == 1 && b == 3) || (a == 3 && b == 1))) ||
  (bitOn m.1 2 && ((a == 2 && b == 4) || (a == 4 && b == 2))) ||
  (bitOn m.1 3 && ((a == 3 && b == 0) || (a == 0 && b == 3))) ||
  (bitOn m.1 4 && ((a == 4 && b == 1) || (a == 1 && b == 4)))

def adjC5 (m : Fin 32) (i j : Fin 10) : Bool :=
  if i == j then false
  else if i.1 < 5 && j.1 < 5 then true
  else if i.1 < 5 && j.1 >= 5 then (j.1 - 5) != (i.1 + 3) % 5
  else if j.1 < 5 && i.1 >= 5 then (i.1 - 5) != (j.1 + 3) % 5
  else
    let a := i.1 - 5; let b := j.1 - 5
    (a + 1) % 5 == b || (b + 1) % 5 == a || diagC5 m a b

def degDiagC5 (m : Fin 32) (a : ℕ) : ℕ :=
  ((List.range 5).filter fun b => diagC5 m a b).length

def capsC5 (m : Fin 32) (i : Fin 10) : ℕ :=
  if i.1 < 5 then 5 else 3 + degDiagC5 m (i.1 - 5)

def ordC5 : ℕ → Fin 10 → Fin 10
  | 0 => ![0, 1, 5, 6, 7, 8, 9, 4, 2, 3]
  | 1 => ![1, 2, 7, 6, 8, 9, 0, 5, 3, 4]
  | 2 => ![2, 3, 8, 7, 9, 5, 1, 6, 4, 0]
  | 3 => ![0, 3, 5, 9, 1, 4, 6, 7, 8, 2]
  | 4 => ![3, 4, 9, 8, 5, 6, 2, 7, 0, 1]
  | 5 => ![1, 2, 4, 6, 8, 3, 5, 9, 0, 7]
  | 6 => ![1, 4, 6, 5, 2, 0, 7, 8, 9, 3]
  | 7 => ![1, 7, 5, 6, 8, 0, 9, 2, 3, 4]
  | 8 => ![3, 2, 8, 9, 7, 6, 4, 5, 1, 0]
  | 9 => ![0, 4, 2, 6, 9, 3, 7, 8, 1, 5]
  | 10 => ![3, 2, 0, 9, 7, 1, 5, 6, 4, 8]
  | 11 => ![0, 2, 3, 7, 9, 1, 6, 4, 5, 8]
  | 12 => ![4, 1, 5, 6, 3, 0, 9, 8, 7, 2]
  | 13 => ![4, 2, 1, 8, 6, 3, 9, 0, 5, 7]
  | 14 => ![3, 8, 5, 9, 7, 4, 6, 2, 1, 0]
  | 15 => ![1, 2, 7, 8, 3, 6, 9, 0, 4, 5]
  | 16 => ![4, 3, 9, 5, 8, 7, 0, 6, 2, 1]
  | 17 => ![1, 3, 7, 8, 0, 2, 6, 5, 9, 4]
  | 18 => ![1, 0, 3, 7, 5, 4, 8, 9, 2, 6]
  | 19 => ![1, 6, 8, 7, 5, 2, 9, 0, 4, 3]
  | 20 => ![4, 3, 1, 5, 8, 2, 6, 7, 0, 9]
  | 21 => ![1, 4, 3, 5, 8, 0, 6, 2, 7, 9]
  | 22 => ![1, 3, 4, 8, 5, 2, 7, 0, 6, 9]
  | 23 => ![0, 1, 6, 7, 2, 5, 8, 4, 3, 9]
  | 24 => ![0, 2, 6, 7, 4, 1, 5, 9, 8, 3]
  | 25 => ![0, 5, 7, 6, 9, 1, 8, 4, 3, 2]
  | 26 => ![0, 3, 2, 9, 7, 4, 5, 1, 6, 8]
  | 27 => ![4, 0, 5, 6, 1, 9, 7, 3, 2, 8]
  | 28 => ![4, 9, 6, 5, 8, 0, 7, 3, 2, 1]
  | 29 => ![3, 4, 9, 5, 0, 8, 6, 2, 1, 7]
  | 30 => ![2, 3, 8, 9, 4, 7, 5, 1, 0, 6]
  | 31 => ![1, 0, 2, 6, 7, 9, 3, 4, 5, 8]
  | _ => id
def ordInvC5 : ℕ → Fin 10 → Fin 10
  | 0 => ![0, 1, 8, 9, 7, 2, 3, 4, 5, 6]
  | 1 => ![6, 0, 1, 8, 9, 7, 3, 2, 4, 5]
  | 2 => ![9, 6, 0, 1, 8, 5, 7, 3, 2, 4]
  | 3 => ![0, 4, 9, 1, 5, 2, 6, 7, 8, 3]
  | 4 => ![8, 9, 6, 0, 1, 4, 5, 7, 3, 2]
  | 5 => ![8, 0, 1, 5, 2, 6, 3, 9, 4, 7]
  | 6 => ![5, 0, 4, 9, 1, 3, 2, 6, 7, 8]
  | 7 => ![5, 0, 7, 8, 9, 2, 3, 1, 4, 6]
  | 8 => ![9, 8, 1, 0, 6, 7, 5, 4, 2, 3]
  | 9 => ![0, 8, 2, 5, 1, 9, 3, 6, 7, 4]
  | 10 => ![2, 5, 1, 0, 8, 6, 7, 4, 9, 3]
  | 11 => ![0, 5, 1, 2, 7, 8, 6, 3, 9, 4]
  | 12 => ![5, 1, 9, 4, 0, 2, 3, 8, 7, 6]
  | 13 => ![7, 2, 1, 5, 0, 8, 4, 9, 3, 6]
  | 14 => ![9, 8, 7, 0, 5, 2, 6, 4, 1, 3]
  | 15 => ![7, 0, 1, 4, 8, 9, 5, 2, 3, 6]
  | 16 => ![6, 9, 8, 1, 0, 3, 7, 5, 4, 2]
  | 17 => ![4, 0, 5, 1, 9, 7, 6, 2, 3, 8]
  | 18 => ![1, 0, 8, 2, 5, 4, 9, 3, 6, 7]
  | 19 => ![7, 0, 5, 9, 8, 4, 1, 3, 2, 6]
  | 20 => ![8, 2, 5, 1, 0, 3, 6, 7, 4, 9]
  | 21 => ![5, 0, 7, 2, 1, 3, 6, 8, 4, 9]
  | 22 => ![7, 0, 5, 1, 2, 4, 8, 6, 3, 9]
  | 23 => ![0, 1, 4, 8, 7, 5, 2, 3, 6, 9]
  | 24 => ![0, 5, 1, 9, 4, 6, 2, 3, 8, 7]
  | 25 => ![0, 5, 9, 8, 7, 1, 3, 2, 6, 4]
  | 26 => ![0, 7, 2, 1, 5, 6, 8, 4, 9, 3]
  | 27 => ![1, 4, 8, 7, 0, 2, 3, 6, 9, 5]
  | 28 => ![5, 9, 8, 7, 0, 3, 2, 6, 4, 1]
  | 29 => ![4, 8, 7, 0, 1, 3, 6, 9, 5, 2]
  | 30 => ![8, 7, 0, 1, 4, 6, 9, 5, 2, 3]
  | 31 => ![1, 0, 2, 6, 7, 8, 3, 4, 9, 5]
  | _ => id
def dC5 : ℕ → Fin 10 → ℕ
  | 0 => ![3, 3, 3, 3, 3, 3, 3, 4, 5, 5]
  | 1 => ![3, 3, 3, 3, 3, 3, 4, 4, 5, 5]
  | 2 => ![3, 3, 3, 3, 3, 3, 4, 4, 5, 5]
  | 3 => ![3, 3, 3, 3, 4, 4, 4, 4, 4, 5]
  | 4 => ![3, 3, 3, 3, 3, 3, 4, 4, 5, 5]
  | 5 => ![3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
  | 6 => ![3, 3, 3, 3, 4, 4, 4, 4, 4, 5]
  | 7 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 8 => ![3, 3, 3, 3, 3, 3, 4, 4, 5, 5]
  | 9 => ![3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
  | 10 => ![3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
  | 11 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 12 => ![3, 3, 3, 3, 4, 4, 4, 4, 4, 5]
  | 13 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 14 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 15 => ![3, 3, 3, 3, 4, 4, 4, 5, 5, 5]
  | 16 => ![3, 3, 3, 3, 3, 3, 4, 4, 5, 5]
  | 17 => ![3, 3, 3, 3, 4, 4, 4, 4, 4, 5]
  | 18 => ![3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
  | 19 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 20 => ![3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
  | 21 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 22 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 23 => ![3, 3, 3, 3, 4, 4, 4, 5, 5, 5]
  | 24 => ![3, 3, 3, 3, 4, 4, 4, 4, 4, 5]
  | 25 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 26 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 27 => ![3, 3, 3, 3, 4, 4, 4, 5, 5, 5]
  | 28 => ![3, 3, 3, 3, 3, 4, 4, 5, 5, 5]
  | 29 => ![3, 3, 3, 3, 4, 4, 4, 5, 5, 5]
  | 30 => ![3, 3, 3, 3, 4, 4, 4, 5, 5, 5]
  | 31 => ![0, 4, 4, 4, 4, 4, 5, 5, 5, 5]
  | _ => fun _ => 0
lemma certC5_ok_0 : ∀ m : Fin 32, 0 ≤ m.1 → m.1 < 4 → checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by decide
lemma certC5_ok_1 : ∀ m : Fin 32, 4 ≤ m.1 → m.1 < 8 → checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by decide
lemma certC5_ok_2 : ∀ m : Fin 32, 8 ≤ m.1 → m.1 < 12 → checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by decide
lemma certC5_ok_3 : ∀ m : Fin 32, 12 ≤ m.1 → m.1 < 16 → checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by decide
lemma certC5_ok_4 : ∀ m : Fin 32, 16 ≤ m.1 → m.1 < 20 → checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by decide
lemma certC5_ok_5 : ∀ m : Fin 32, 20 ≤ m.1 → m.1 < 24 → checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by decide
lemma certC5_ok_6 : ∀ m : Fin 32, 24 ≤ m.1 → m.1 < 28 → checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by decide
lemma certC5_ok_7 : ∀ m : Fin 32, 28 ≤ m.1 → m.1 < 32 → checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by decide
lemma certC5_ok (m : Fin 32) : checkCNCert (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) = true := by
  rcases m with ⟨k, hk⟩
  by_cases h0 : k < 4
  · exact certC5_ok_0 ⟨k, hk⟩ (by dsimp; omega) (by dsimp; exact h0)
  by_cases h1 : k < 8
  · exact certC5_ok_1 ⟨k, hk⟩ (by dsimp; omega) (by dsimp; exact h1)
  by_cases h2 : k < 12
  · exact certC5_ok_2 ⟨k, hk⟩ (by dsimp; omega) (by dsimp; exact h2)
  by_cases h3 : k < 16
  · exact certC5_ok_3 ⟨k, hk⟩ (by dsimp; omega) (by dsimp; exact h3)
  by_cases h4 : k < 20
  · exact certC5_ok_4 ⟨k, hk⟩ (by dsimp; omega) (by dsimp; exact h4)
  by_cases h5 : k < 24
  · exact certC5_ok_5 ⟨k, hk⟩ (by dsimp; omega) (by dsimp; exact h5)
  by_cases h6 : k < 28
  · exact certC5_ok_6 ⟨k, hk⟩ (by dsimp; omega) (by dsimp; exact h6)
  exact certC5_ok_7 ⟨k, hk⟩ (by dsimp; omega) (by dsimp; exact hk)


-- Case C6: 12 edges (0..5 cycle edges e_i, 6..11 spokes s_i), 3 antipodal diagonal bits m : Fin 8
def adjC6 (m : Fin 8) (i j : Fin 12) : Bool :=
  let a := i.1; let b := j.1
  if a == b then false
  else if a < 6 && b < 6 then
    let diff := (b + 6 - a) % 6
    diff == 1 || diff == 2 || diff == 4 || diff == 5
  else if a < 6 && 6 ≤ b then
    let diff := (b - 6 + 6 - a) % 6
    diff == 0 || diff == 1 || diff == 2 || diff == 5
  else if 6 ≤ a && b < 6 then
    let diff := (a - 6 + 6 - b) % 6
    diff == 0 || diff == 1 || diff == 2 || diff == 5
  else
    let sa := a - 6; let sb := b - 6
    let diff := (sb + 6 - sa) % 6
    if diff == 1 || diff == 5 then true
    else if diff == 3 then ((m.1 / (2 ^ (sa % 3))) % 2 == 1)
    else false

def capsC6 (m : Fin 8) (i : Fin 12) : ℕ :=
  if i.1 < 6 then 5
  else
    let s := i.1 - 6
    3 + if (m.1 / (2 ^ (s % 3))) % 2 == 1 then 1 else 0

def ordC6 : ℕ → Fin 12 → Fin 12
  | 0 => ![0, 1, 6, 7, 8, 9, 10, 11, 2, 3, 4, 5]
  | 1 => ![0, 5, 6, 7, 8, 10, 11, 2, 4, 9, 1, 3]
  | 2 => ![1, 0, 7, 8, 9, 11, 6, 3, 5, 10, 2, 4]
  | 3 => ![1, 2, 3, 7, 8, 11, 4, 6, 9, 10, 0, 5]
  | 4 => ![2, 1, 8, 9, 10, 6, 7, 4, 0, 11, 3, 5]
  | 5 => ![3, 4, 5, 9, 10, 7, 0, 8, 11, 6, 2, 1]
  | 6 => ![2, 3, 4, 8, 9, 6, 5, 7, 10, 11, 1, 0]
  | 7 => ![0, 1, 5, 6, 9, 2, 7, 8, 10, 11, 3, 4]
  | _ => id
def ordInvC6 : ℕ → Fin 12 → Fin 12
  | 0 => ![0, 1, 8, 9, 10, 11, 2, 3, 4, 5, 6, 7]
  | 1 => ![0, 10, 7, 11, 8, 1, 2, 3, 4, 9, 5, 6]
  | 2 => ![1, 0, 10, 7, 11, 8, 6, 2, 3, 4, 9, 5]
  | 3 => ![10, 0, 1, 2, 6, 11, 7, 3, 4, 8, 9, 5]
  | 4 => ![8, 1, 0, 10, 7, 11, 5, 6, 2, 3, 4, 9]
  | 5 => ![6, 11, 10, 0, 1, 2, 9, 5, 7, 3, 4, 8]
  | 6 => ![11, 10, 0, 1, 2, 6, 5, 7, 3, 4, 8, 9]
  | 7 => ![0, 1, 5, 10, 11, 2, 3, 6, 7, 4, 8, 9]
  | _ => id
def dC6 : ℕ → Fin 12 → ℕ
  | 0 => ![3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 5, 5]
  | 1 => ![3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
  | 2 => ![3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
  | 3 => ![3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5]
  | 4 => ![3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 5, 5]
  | 5 => ![3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5]
  | 6 => ![3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5]
  | 7 => ![3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5]
  | _ => fun _ => 0
lemma certC6_m0 : checkCNCert (adjC6 ⟨0, by omega⟩) (capsC6 ⟨0, by omega⟩) (ordC6 0) (ordInvC6 0) (dC6 0) = true := by decide
lemma certC6_m1 : checkCNCert (adjC6 ⟨1, by omega⟩) (capsC6 ⟨1, by omega⟩) (ordC6 1) (ordInvC6 1) (dC6 1) = true := by decide
lemma certC6_m2 : checkCNCert (adjC6 ⟨2, by omega⟩) (capsC6 ⟨2, by omega⟩) (ordC6 2) (ordInvC6 2) (dC6 2) = true := by decide
lemma certC6_m3 : checkCNCert (adjC6 ⟨3, by omega⟩) (capsC6 ⟨3, by omega⟩) (ordC6 3) (ordInvC6 3) (dC6 3) = true := by decide
lemma certC6_m4 : checkCNCert (adjC6 ⟨4, by omega⟩) (capsC6 ⟨4, by omega⟩) (ordC6 4) (ordInvC6 4) (dC6 4) = true := by decide
lemma certC6_m5 : checkCNCert (adjC6 ⟨5, by omega⟩) (capsC6 ⟨5, by omega⟩) (ordC6 5) (ordInvC6 5) (dC6 5) = true := by decide
lemma certC6_m6 : checkCNCert (adjC6 ⟨6, by omega⟩) (capsC6 ⟨6, by omega⟩) (ordC6 6) (ordInvC6 6) (dC6 6) = true := by decide
lemma certC6_m7 : checkCNCert (adjC6 ⟨7, by omega⟩) (capsC6 ⟨7, by omega⟩) (ordC6 7) (ordInvC6 7) (dC6 7) = true := by decide
lemma certC6_ok (m : Fin 8) : checkCNCert (adjC6 m) (capsC6 m) (ordC6 m.1) (ordInvC6 m.1) (dC6 m.1) = true := by
  rcases m with ⟨k, hk⟩
  interval_cases k
  · exact certC6_m0
  · exact certC6_m1
  · exact certC6_m2
  · exact certC6_m3
  · exact certC6_m4
  · exact certC6_m5
  · exact certC6_m6
  · exact certC6_m7

end CNCerts

-- ============================================================================
-- Section 5: 3-regular helpers, triangle case (g = 3), and shortest cycle
-- ============================================================================

section CubicHelpers

open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a 3-regular graph, given two distinct neighbours of `x`, there is a unique third neighbour. -/
lemma exists_third_nbr {x a b : V} (hdeg : G.degree x = 3)
    (ha : G.Adj x a) (hb : G.Adj x b) (hab : a ≠ b) :
    ∃ c : V, G.Adj x c ∧ c ≠ a ∧ c ≠ b ∧ G.neighborFinset x = {a, b, c} := by
  have ha_mem : a ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x a).mpr ha
  have hb_mem : b ∈ (G.neighborFinset x).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (SimpleGraph.mem_neighborFinset G x b).mpr hb⟩
  have hcard : (((G.neighborFinset x).erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard
  have hc_mem : c ∈ ((G.neighborFinset x).erase a).erase b := by rw [hc_eq]; simp
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
  have hcx : G.Adj x c :=
    (SimpleGraph.mem_neighborFinset G x c).mp
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_mem))
  refine ⟨c, hcx, hca, hcb, ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    by_cases hza : z = a
    · exact Or.inl hza
    · by_cases hzb : z = b
      · exact Or.inr (Or.inl hzb)
      · have hz' : z ∈ ((G.neighborFinset x).erase a).erase b :=
          Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hz⟩⟩
        rw [hc_eq, Finset.mem_singleton] at hz'
        exact Or.inr (Or.inr hz')
  · rintro (h | h | h)
    · rw [h]; exact ha_mem
    · rw [h]; exact (SimpleGraph.mem_neighborFinset G x b).mpr hb
    · rw [h]; exact (SimpleGraph.mem_neighborFinset G x c).mpr hcx

/-- In a 3-regular graph, given one neighbour `a` of `x`, there are two other distinct neighbours. -/
lemma exists_other_two_nbrs {x a : V} (hdeg : G.degree x = 3) (ha : G.Adj x a) :
    ∃ b c : V, G.Adj x b ∧ G.Adj x c ∧ b ≠ a ∧ c ≠ a ∧ b ≠ c ∧
      G.neighborFinset x = {a, b, c} := by
  have ha_mem : a ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x a).mpr ha
  have hcard : ((G.neighborFinset x).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha_mem, SimpleGraph.card_neighborFinset_eq_degree, hdeg]
  have hne : ((G.neighborFinset x).erase a).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hne
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hxb : G.Adj x b := (SimpleGraph.mem_neighborFinset G x b).mp (Finset.mem_of_mem_erase hb)
  obtain ⟨c, hxc, hca, hcb, hset⟩ := exists_third_nbr G hdeg ha hxb hba.symm
  exact ⟨b, c, hxb, hxc, hba, hca, hcb.symm, hset⟩

/-- In a 3-regular graph, every vertex has three distinct neighbours. -/
lemma exists_three_nbrs {x : V} (hdeg : G.degree x = 3) :
    ∃ a b c : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      G.neighborFinset x = {a, b, c} := by
  have hne : (G.neighborFinset x).Nonempty := by
    rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree, hdeg]; omega
  obtain ⟨a, ha⟩ := hne
  have hxa : G.Adj x a := (SimpleGraph.mem_neighborFinset G x a).mp ha
  obtain ⟨b, c, hxb, hxc, hba, hca, hbc, hset⟩ := exists_other_two_nbrs G hdeg hxa
  exact ⟨a, b, c, hxa, hxb, hxc, hba.symm, hca.symm, hbc, hset⟩

/-- Number of edges in `edgesOutside G H` incident to a vertex `w ∉ H` is `(G.neighborFinset w \ H).card`. -/
lemma card_incEdges_inter_outside {H : Finset V} {w : V} (hw : w ∉ H) :
    (incEdges G w ∩ edgesOutside G H).card = (G.neighborFinset w \ H).card := by
  refine Finset.card_bij (fun e he =>
    (exists_adj_of_mem_edge G ((mem_incEdges G).mp (Finset.mem_inter.mp he).1)).choose) ?_ ?_ ?_
  · intro e he
    have he_inc := (Finset.mem_inter.mp he).1
    have he_out := (Finset.mem_inter.mp he).2
    have hspec := (exists_adj_of_mem_edge G ((mem_incEdges G).mp he_inc)).choose_spec
    refine Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G w _).mpr hspec.choose, ?_⟩
    have hy_in : (exists_adj_of_mem_edge G ((mem_incEdges G).mp he_inc)).choose ∈ (e : Sym2 V) := by
      have heq : (e : Sym2 V) = s(w, (exists_adj_of_mem_edge G ((mem_incEdges G).mp he_inc)).choose) :=
        congrArg Subtype.val hspec.choose_spec
      exact Eq.mp (congrArg (fun s => (exists_adj_of_mem_edge G ((mem_incEdges G).mp he_inc)).choose ∈ s) heq.symm)
        (Sym2.mem_mk_right w _)
    exact (mem_edgesOutside G).mp he_out _ hy_in
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := (exists_adj_of_mem_edge G ((mem_incEdges G).mp (Finset.mem_inter.mp he₁).1)).choose_spec.choose_spec
    have h2 := (exists_adj_of_mem_edge G ((mem_incEdges G).mp (Finset.mem_inter.mp he₂).1)).choose_spec.choose_spec
    rw [h1, h2]
    exact Subtype.ext (congrArg (fun z => s(w, z)) heq)
  · intro y hy
    obtain ⟨hwy_mem, hyH⟩ := Finset.mem_sdiff.mp hy
    have hwy : G.Adj w y := (SimpleGraph.mem_neighborFinset G w y).mp hwy_mem
    refine ⟨mkEdge G hwy, Finset.mem_inter.mpr ⟨(mem_incEdges G).mpr (by simp [mkEdge]),
      (mem_edgesOutside G).mpr ?_⟩, ?_⟩
    · intro z hz
      rw [mem_mkEdge_iff] at hz
      rcases hz with rfl | rfl
      · exact hw
      · exact hyH
    · have hmem : w ∈ (mkEdge G hwy : Sym2 V) := by simp [mkEdge]
      have hspec := (exists_adj_of_mem_edge G hmem).choose_spec.choose_spec
      have hsym : s(w, y) = s(w, (exists_adj_of_mem_edge G hmem).choose) :=
        congrArg Subtype.val hspec
      rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h.symm
      · exact (hwy.ne h2.symm).elim

/-- In a subcubic graph, if `w ∉ H` has at least one neighbour in `H`, then `w` has at most `2`
incident edges in `edgesOutside G H`. -/
lemma card_incEdges_inter_outside_le_two (hΔ : ∀ v, G.degree v ≤ 3) {H : Finset V} {w h : V}
    (hw : w ∉ H) (hh : h ∈ H) (hwh : G.Adj w h) :
    (incEdges G w ∩ edgesOutside G H).card ≤ 2 := by
  rw [card_incEdges_inter_outside G hw]
  have hsub : G.neighborFinset w \ H ⊆ (G.neighborFinset w).erase h := by
    intro z hz
    obtain ⟨hzw, hzH⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_erase.mpr ⟨fun heq => hzH (heq ▸ hh), hzw⟩
  have hmem : h ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w h).mpr hwh
  calc (G.neighborFinset w \ H).card
      ≤ ((G.neighborFinset w).erase h).card := Finset.card_le_card hsub
    _ = G.degree w - 1 := by
        rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree]
    _ ≤ 2 := by have := hΔ w; omega

/-- Every edge `f ∈ edgesOutside G H` conflicting with `s(x, y)` (where `x, y ∈ H`) is incident to
some vertex in `(N(x) ∪ N(y)) \ H`. -/
lemma out_conflicts_internal_subset {H : Finset V} {x y : V} (hx : x ∈ H) (hy : y ∈ H)
    (hxy : G.Adj x y) :
    (edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hxy) f) ⊆
      ((G.neighborFinset x ∪ G.neighborFinset y) \ H).biUnion
        (fun w => incEdges G w ∩ edgesOutside G H) := by
  intro f hf
  obtain ⟨hf_out, hconf⟩ := Finset.mem_filter.mp hf
  obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hxy hconf
  have hzH : z ∉ H := (mem_edgesOutside G).mp hf_out z ((mem_incEdges G).mp hfz)
  refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr ⟨?_, hzH⟩,
    Finset.mem_inter.mpr ⟨hfz, hf_out⟩⟩
  rcases hz with rfl | rfl | hxz | hyz
  · exact (hzH hx).elim
  · exact (hzH hy).elim
  · exact Finset.mem_union_left _ ((SimpleGraph.mem_neighborFinset G x z).mpr hxz)
  · exact Finset.mem_union_right _ ((SimpleGraph.mem_neighborFinset G y z).mpr hyz)

/-- Spoke conflict bound in `edgesOutside G H`: if `x ∈ H`, `y ∉ H`, `G.Adj x y`, and `y` is the
ONLY neighbour of `x` outside `H`, then `s(x, y)` conflicts with at most `6 - k` edges of
`edgesOutside G H`, where `k` is the number of neighbours of `y` outside `H` that also have a
neighbour in `H`. -/
lemma card_out_conflicts_spoke_le (hΔ : ∀ v, G.degree v ≤ 3) {H : Finset V}
    {x y : V} (hx : x ∈ H) (hy : y ∉ H) (hxy : G.Adj x y)
    (hx_only : ∀ z, G.Adj x z → z ∉ H → z = y) :
    ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hxy) f)).card +
      ((G.neighborFinset y \ H).filter (fun w => ∃ h ∈ H, G.Adj w h)).card ≤ 6 := by
  let Ny : Finset V := G.neighborFinset y \ H
  let S : Finset G.edgeSet :=
    (incEdges G y ∩ edgesOutside G H) ∪
    Ny.biUnion (fun w =>
      if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅)
  have hsub : (edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hxy) f) ⊆ S := by
    intro f hf
    obtain ⟨hf_out, hconf⟩ := Finset.mem_filter.mp hf
    obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hxy hconf
    have hzH : z ∉ H := (mem_edgesOutside G).mp hf_out z ((mem_incEdges G).mp hfz)
    rcases hz with rfl | rfl | hxz | hyz
    · exact (hzH hx).elim
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hfz, hf_out⟩)
    · have hzy : z = y := hx_only z hxz hzH
      subst hzy
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hfz, hf_out⟩)
    · by_cases hfeq : f = mkEdge G hyz
      · subst hfeq
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨(mem_incEdges G).mpr (by simp [mkEdge]), hf_out⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,
          Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G y z).mpr hyz, hzH⟩, ?_⟩)
        rw [dif_pos hyz]
        exact Finset.mem_erase.mpr ⟨hfeq, Finset.mem_inter.mpr ⟨hfz, hf_out⟩⟩
  have hNy_card : Ny.card ≤ 2 := by
    have hsubN : Ny ⊆ (G.neighborFinset y).erase x := by
      intro w hw
      obtain ⟨hyw, hwH⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_erase.mpr ⟨fun h => hwH (h ▸ hx), hyw⟩
    have hx_mem : x ∈ G.neighborFinset y := (SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm
    calc Ny.card ≤ ((G.neighborFinset y).erase x).card := Finset.card_le_card hsubN
      _ = G.degree y - 1 := by
          rw [Finset.card_erase_of_mem hx_mem, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ 2 := by have := hΔ y; omega
  have h1 : (incEdges G y ∩ edgesOutside G H).card = Ny.card :=
    card_incEdges_inter_outside G hy
  have h2 : (Ny.biUnion (fun w =>
      if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅)).card +
      (Ny.filter (fun w => ∃ h ∈ H, G.Adj w h)).card ≤ 2 * Ny.card := by
    have hbi := Finset.card_biUnion_le (s := Ny) (t := fun w =>
      if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅)
    have hsum_le : ∑ w ∈ Ny,
        ((if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅).card +
          if ∃ h ∈ H, G.Adj w h then 1 else 0) ≤ ∑ _w ∈ Ny, 2 := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨hyw_mem, hwH⟩ := Finset.mem_sdiff.mp hw
      have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp hyw_mem
      rw [dif_pos hyw]
      have hmem_e : mkEdge G hyw ∈ incEdges G w ∩ edgesOutside G H := by
        refine Finset.mem_inter.mpr ⟨(mem_incEdges G).mpr (by simp [mkEdge]),
          (mem_edgesOutside G).mpr ?_⟩
        intro z hz; rw [mem_mkEdge_iff] at hz; rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_erase_of_mem hmem_e]
      split_ifs with hnbr
      · obtain ⟨h, hhH, hwh⟩ := hnbr
        have hle2 := card_incEdges_inter_outside_le_two G hΔ hwH hhH hwh
        omega
      · have hle3 : (incEdges G w ∩ edgesOutside G H).card ≤ 3 := by
          calc (incEdges G w ∩ edgesOutside G H).card
              ≤ (incEdges G w).card := Finset.card_le_card Finset.inter_subset_left
            _ = G.degree w := card_incEdges G w
            _ ≤ 3 := hΔ w
        omega
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum_le
    simp only [Finset.sum_const, smul_eq_mul] at hsum_le
    omega
  have hle := Finset.card_le_card hsub
  have hun := Finset.card_union_le (incEdges G y ∩ edgesOutside G H)
    (Ny.biUnion (fun w =>
      if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅))
  dsimp only [Ny, S] at hle h2 h1 hNy_card hun ⊢
  omega

-- ============================================================================
-- Case 3A: Cubic connected graph containing a triangle (g = 3)
-- ============================================================================

theorem color_cubic_triangle
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have hΔ : ∀ x : V, G.degree x ≤ 3 := fun x => le_of_eq (hreg x)
  have hvnw : v ≠ w := hvw.ne
  obtain ⟨x, hux, hxv, hxw, hNu⟩ := exists_third_nbr G (hreg u) huv huw hvnw
  obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ {u} (Finset.singleton_nonempty u)
  let E₀ : Finset G.edgeSet := edgesOutside G {u}
  let ex : G.edgeSet := mkEdge G hux
  let ev : G.edgeSet := mkEdge G huv
  let ew : G.edgeSet := mkEdge G huw
  have hcnt_x : (E₀.filter (fun f => EdgesConflict G ex f)).card < 10 := by
    let SX : Finset G.edgeSet :=
      (incEdges G x).erase (mkEdge G hux.symm) ∪
      ((G.neighborFinset x).erase u).biUnion (fun z =>
        if hxz : G.Adj x z then (incEdges G z).erase (mkEdge G hxz) else ∅)
    let SVW : Finset G.edgeSet :=
      (incEdges G v).erase (mkEdge G huv.symm) ∪ (incEdges G w).erase (mkEdge G huw.symm)
    have hsub : E₀.filter (fun f => EdgesConflict G ex f) ⊆ SX ∪ SVW := by
      intro f hf
      obtain ⟨hf₀, hconf⟩ := Finset.mem_filter.mp hf
      have hfu : u ∉ (f : Sym2 V) := fun hu_in => (mem_edgesOutside G).mp hf₀ u hu_in (by simp)
      have hne_x : f ≠ mkEdge G hux.symm := fun h => hfu (by rw [h]; simp [mkEdge])
      obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hux hconf
      rcases hz with hzu | hzx | huz | hxz
      · exact (hfu (hzu ▸ (mem_incEdges G).mp hfz)).elim
      · rw [hzx] at hfz
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_x, hfz⟩))
      · have hzm : z ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u z).mpr huz
        rw [hNu] at hzm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
        rcases hzm with rfl | rfl | rfl
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hfz⟩))
          intro h; exact hfu (by rw [h]; simp [mkEdge])
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hfz⟩))
          intro h; exact hfu (by rw [h]; simp [mkEdge])
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hne_x, hfz⟩))
      · by_cases hzu : z = u
        · exact (hfu (hzu ▸ (mem_incEdges G).mp hfz)).elim
        · by_cases hfeq : f = mkEdge G hxz
          · subst hfeq
            exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨hne_x, (mem_incEdges G).mpr (by simp [mkEdge])⟩))
          · refine Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨z,
                Finset.mem_erase.mpr ⟨hzu, (SimpleGraph.mem_neighborFinset G x z).mpr hxz⟩, ?_⟩))
            rw [dif_pos hxz]
            exact Finset.mem_erase.mpr ⟨hfeq, hfz⟩
    have hSX : SX.card ≤ 6 := by have := card_side_edges_le G hΔ hux.symm; omega
    have hSVW : SVW.card ≤ 3 := by
      let A := (incEdges G v).erase (mkEdge G huv.symm)
      let B := (incEdges G w).erase (mkEdge G huw.symm)
      have hA : A.card = 2 := by rw [card_incEdges_erase_le G huv.symm, hreg v]
      have hB : B.card = 2 := by rw [card_incEdges_erase_le G huw.symm, hreg w]
      have hmemAB : mkEdge G hvw ∈ A ∩ B := by
        refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨?_, (mem_incEdges G).mpr (by simp [mkEdge])⟩,
          Finset.mem_erase.mpr ⟨?_, (mem_incEdges G).mpr (by simp [mkEdge])⟩⟩
        · intro h
          have hsym := congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hsym with ⟨_, hwu⟩ | ⟨hvu, _⟩
          · exact huw.ne.symm hwu
          · exact huv.ne.symm hvu
        · intro h
          have hsym := congrArg Subtype.val h
          rcases Sym2.eq_iff.mp hsym with ⟨hvw', _⟩ | ⟨hvu, _⟩
          · exact hvw.ne hvw'
          · exact huv.ne.symm hvu
      have hinter : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr ⟨mkEdge G hvw, hmemAB⟩
      have huni := Finset.card_union_add_card_inter A B
      dsimp only [SVW, A, B] at hA hB hinter huni ⊢
      omega
    have hle := Finset.card_le_card hsub
    have hun := Finset.card_union_le SX SVW
    omega
  obtain ⟨c₁, hc₁, _⟩ := extend_one G hc₀ ex hcnt_x
  have hcnt_tri : ∀ {a b : V} (hua : G.Adj u a) (hub : G.Adj u b) (hab : G.Adj a b),
      G.neighborFinset u = {a, b, x} → a ≠ x → b ≠ x →
      ((insert ex E₀).filter (fun f => EdgesConflict G (mkEdge G hua) f)).card ≤ 8 := by
    intro a b hua hub hab hNu_ab hax hbx
    let A1 : Finset G.edgeSet :=
      (((G.neighborFinset a).erase u).erase b).biUnion (fun z => incEdges G z)
    let A2 : Finset G.edgeSet := (incEdges G b).erase (mkEdge G hub.symm)
    let A3 : Finset G.edgeSet := incEdges G x
    have hsub : (insert ex E₀).filter (fun f => EdgesConflict G (mkEdge G hua) f) ⊆
        A1 ∪ (A2 ∪ A3) := by
      intro f hf
      obtain ⟨hf_mem, hconf⟩ := Finset.mem_filter.mp hf
      rcases Finset.mem_insert.mp hf_mem with rfl | hf₀
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          ((mem_incEdges G).mpr (by simp [ex, mkEdge])))
      · have hfu : u ∉ (f : Sym2 V) := fun hu_in => (mem_edgesOutside G).mp hf₀ u hu_in (by simp)
        obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hua hconf
        rcases hz with hzu | hza | huz | haz
        · exact (hfu (hzu ▸ (mem_incEdges G).mp hfz)).elim
        · rw [hza] at hfz
          obtain ⟨z', haz', hfeq⟩ := exists_adj_of_mem_edge G ((mem_incEdges G).mp hfz)
          have hfeq_val : (f : Sym2 V) = s(a, z') := congrArg Subtype.val hfeq
          have hz'u : z' ≠ u := fun h => hfu (by rw [hfeq_val, h]; simp)
          by_cases hz'b : z' = b
          · subst hz'b
            refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, ?_⟩))
            · intro h; exact hfu (by rw [h]; simp [mkEdge])
            · exact (mem_incEdges G).mpr (by rw [hfeq_val]; simp)
          · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z',
              Finset.mem_erase.mpr ⟨hz'b, Finset.mem_erase.mpr
                ⟨hz'u, (SimpleGraph.mem_neighborFinset G a z').mpr haz'⟩⟩,
              (mem_incEdges G).mpr (by rw [hfeq_val]; simp)⟩)
        · have hzm : z ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u z).mpr huz
          rw [hNu_ab] at hzm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
          rcases hzm with rfl | rfl | rfl
          · obtain ⟨z', haz', hfeq⟩ := exists_adj_of_mem_edge G ((mem_incEdges G).mp hfz)
            have hfeq_val : (f : Sym2 V) = s(z, z') := congrArg Subtype.val hfeq
            have hz'u : z' ≠ u := fun h => hfu (by rw [hfeq_val, h]; simp)
            by_cases hz'b : z' = b
            · subst hz'b
              refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, ?_⟩))
              · intro h; exact hfu (by rw [h]; simp [mkEdge])
              · exact (mem_incEdges G).mpr (by rw [hfeq_val]; simp)
            · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z',
                Finset.mem_erase.mpr ⟨hz'b, Finset.mem_erase.mpr
                  ⟨hz'u, (SimpleGraph.mem_neighborFinset G z z').mpr haz'⟩⟩,
                (mem_incEdges G).mpr (by rw [hfeq_val]; simp)⟩)
          · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hfz⟩))
            intro h; exact hfu (by rw [h]; simp [mkEdge])
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hfz)
        · by_cases hzu : z = u
          · exact (hfu (hzu ▸ (mem_incEdges G).mp hfz)).elim
          · by_cases hzb : z = b
            · subst hzb
              refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hfz⟩))
              intro h; exact hfu (by rw [h]; simp [mkEdge])
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨z,
                Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr
                  ⟨hzu, (SimpleGraph.mem_neighborFinset G a z).mpr haz⟩⟩, hfz⟩)
    have hA1 : A1.card ≤ 3 := by
      have hu_m : u ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a u).mpr hua.symm
      have hb_m : b ∈ (G.neighborFinset a).erase u :=
        Finset.mem_erase.mpr ⟨hub.ne.symm, (SimpleGraph.mem_neighborFinset G a b).mpr hab⟩
      have hnb : (((G.neighborFinset a).erase u).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb_m, Finset.card_erase_of_mem hu_m,
          SimpleGraph.card_neighborFinset_eq_degree, hreg a]
      calc A1.card ≤ ∑ z ∈ ((G.neighborFinset a).erase u).erase b, (incEdges G z).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ ((G.neighborFinset a).erase u).erase b, 3 := by
            refine Finset.sum_le_sum fun z _ => ?_; rw [card_incEdges]; exact hΔ z
        _ = 3 := by simp [hnb]
    have hA2 : A2.card = 2 := by rw [card_incEdges_erase_le G hub.symm, hreg b]
    have hA3 : A3.card = 3 := by rw [card_incEdges, hreg x]
    have hle := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le A1 (A2 ∪ A3)
    have hu2 := Finset.card_union_le A2 A3
    omega
  have hcnt_v : ((insert ex E₀).filter (fun f => EdgesConflict G ev f)).card < 10 := by
    have h8 := hcnt_tri huv huw hvw hNu hxv.symm hxw.symm
    dsimp only [ev]; omega
  obtain ⟨c₂, hc₂, _⟩ := extend_one G hc₁ ev hcnt_v
  have hcnt_w : ((insert ev (insert ex E₀)).filter (fun f => EdgesConflict G ew f)).card < 10 := by
    have hNu' : G.neighborFinset u = {w, v, x} := by
      rw [hNu]; ext z; simp; tauto
    have h8 := hcnt_tri huw huv hvw.symm hNu' hxw.symm hxv.symm
    have hsub : (insert ev (insert ex E₀)).filter (fun f => EdgesConflict G ew f) ⊆
        insert ev ((insert ex E₀).filter (fun f => EdgesConflict G ew f)) := by
      intro f hf
      obtain ⟨hfm, hfc⟩ := Finset.mem_filter.mp hf
      rcases Finset.mem_insert.mp hfm with rfl | hfm'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hfm', hfc⟩)
    have hle := Finset.card_le_card hsub
    have hins := Finset.card_insert_le ev ((insert ex E₀).filter (fun f => EdgesConflict G ew f))
    dsimp only [ew] at hle hins ⊢; omega
  obtain ⟨c₃, hc₃, _⟩ := extend_one G hc₂ ew hcnt_w
  have huniv : insert ew (insert ev (insert ex E₀)) = Finset.univ := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hu_in : u ∈ (e : Sym2 V)
    · obtain ⟨z, huz, heq⟩ := exists_adj_of_mem_edge G hu_in
      have hzm : z ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u z).mpr huz
      rw [hNu] at hzm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
      rcases hzm with rfl | rfl | rfl
      · exact Or.inr (Or.inl heq)
      · exact Or.inl heq
      · exact Or.inr (Or.inr (Or.inl heq))
    · refine Or.inr (Or.inr (Or.inr ((mem_edgesOutside G).mpr ?_)))
      intro z hz hzu
      rw [Finset.mem_singleton] at hzu
      exact hu_in (hzu ▸ hz)
  rw [huniv] at hc₃
  exact ⟨c₃, (strongOn_univ_iff G c₃).mp hc₃⟩

-- ============================================================================
-- Shortest cycle existence and structural lemmas in finite 3-regular graphs
-- ============================================================================

/-- A simple cycle of length `g ≥ 3` in `G`. -/
def IsCycle (g : ℕ) (c : Fin g → V) : Prop :=
  3 ≤ g ∧ Function.Injective c ∧
  ∀ i : Fin g, G.Adj (c i) (c ⟨(i.1 + 1) % g, Nat.mod_lt _ (Fin.pos i)⟩)

/-- Every nonempty finite 3-regular graph contains a simple cycle. -/
lemma exists_cycle_of_cubic (hreg : ∀ v : V, G.degree v = 3) (hne : Nonempty V) :
    ∃ g : ℕ, ∃ c : Fin g → V, IsCycle G g c := by
  let P : ℕ → Prop := fun k => ∃ p : List V, p.length = k ∧ p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj
  have hP1 : P 1 := by
    obtain ⟨v₀⟩ := hne
    exact ⟨[v₀], rfl, by simp, List.nodup_singleton v₀, List.isChain_singleton v₀⟩
  have hP_le : ∀ k, P k → k ≤ Fintype.card V := by
    rintro k ⟨p, rfl, _, hnd, _⟩
    calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  let m : ℕ := Nat.findGreatest P (Fintype.card V)
  have hm_spec : P m := Nat.findGreatest_spec (m := 1) (hP_le 1 hP1) hP1
  have hm_max : ∀ k, m < k → ¬ P k := by
    intro k hk hPk
    have hle := Nat.le_findGreatest (hP_le k hPk) hPk
    omega
  obtain ⟨p, hp_len, hp_ne, hp_nd, hp_ch⟩ := hm_spec
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
  let v : V := p[p.length - 1]'(by omega)
  have hmem_of_adj : ∀ w : V, G.Adj v w → w ∈ p := by
    intro w hvw
    by_contra hw
    have hnd' : (p ++ [w]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hp_nd, List.nodup_singleton w, fun x hx y hy => by
        rw [List.mem_singleton.mp hy]; exact fun h => hw (h ▸ hx)⟩
    have hch' : (p ++ [w]).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hp_ch, List.isChain_singleton w, fun x hx y hy => ?_⟩
      have hx_eq : x = v := by
        rw [List.getLast?_eq_some_getLast hp_ne] at hx
        cases hx
        exact List.getLast_eq_getElem hp_ne
      have hy_eq : y = w := by simp at hy; exact hy.symm
      rw [hx_eq, hy_eq]; exact hvw
    have hPm1 : P (m + 1) := ⟨p ++ [w], by simp [hp_len], by simp, hnd', hch'⟩
    exact hm_max (m + 1) (Nat.lt_succ_self m) hPm1
  obtain ⟨a, b, c, hva, hvb, hvc, hab, hac, hbc, _⟩ := exists_three_nbrs G (hreg v)
  have hchoose_u : ∃ u : V, G.Adj v u ∧ u ∈ p ∧ (∀ h2 : 2 ≤ p.length, u ≠ p[p.length - 2]'(by omega)) := by
    by_cases h2 : 2 ≤ p.length
    · let prev : V := p[p.length - 2]'(by omega)
      by_cases ha : a = prev
      · refine ⟨b, hvb, hmem_of_adj b hvb, fun _ => fun hb => hab (ha.trans hb.symm)⟩
      · refine ⟨a, hva, hmem_of_adj a hva, fun _ => ha⟩
    · exact ⟨a, hva, hmem_of_adj a hva, fun h => (h2 h).elim⟩
  obtain ⟨u, hvu, hu_mem, hu_ne_prev⟩ := hchoose_u
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hu_mem
  have hidx_ne_last : idx ≠ p.length - 1 := by
    intro h
    have heq : p[idx]'hidx_lt = v := by dsimp [v]; congr 1
    exact hvu.ne (heq.symm.trans hidx_eq)
  have hidx_ne_prev : idx ≠ p.length - 2 := by
    intro h
    have h2 : 2 ≤ p.length := by omega
    apply hu_ne_prev h2
    rw [← hidx_eq]; congr 1
  have hg3 : 3 ≤ p.length - idx := by omega
  let g : ℕ := p.length - idx
  let cyc : Fin g → V := fun i => p[idx + i.1]'(by omega)
  refine ⟨g, cyc, hg3, ?_, ?_⟩
  · intro i j hij
    have hget := List.Nodup.getElem_inj_iff hp_nd |>.mp hij
    exact Fin.ext (by omega)
  · intro i
    dsimp only [cyc]
    by_cases hlast : i.1 + 1 < g
    · have hmod : (i.1 + 1) % g = i.1 + 1 := Nat.mod_eq_of_lt hlast
      have hidx_eq2 : idx + (i.1 + 1) % g = (idx + i.1) + 1 := by omega
      simp only [hidx_eq2]
      exact List.isChain_iff_getElem.mp hp_ch (idx + i.1) (by omega)
    · have hi_val : i.1 = g - 1 := by omega
      have hmod : (i.1 + 1) % g = 0 := by
        rw [show i.1 + 1 = g by omega, Nat.mod_self]
      have h1 : idx + i.1 = p.length - 1 := by omega
      have h2 : idx + (i.1 + 1) % g = idx := by omega
      simp only [h1, h2, hidx_eq]
      exact hvu

/-- Every nonempty finite 3-regular graph contains a shortest simple cycle (of minimum length `g ≥ 3`). -/
lemma exists_shortest_cycle (hreg : ∀ v : V, G.degree v = 3) (hne : Nonempty V) :
    ∃ g : ℕ, (∃ c : Fin g → V, IsCycle G g c) ∧ ∀ k < g, ¬ ∃ c' : Fin k → V, IsCycle G k c' := by
  have hex := exists_cycle_of_cubic G hreg hne
  let g := Nat.find hex
  refine ⟨g, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩

/-- Cyclic distance on `Fin g`. -/
def cycDist (g : ℕ) (i j : Fin g) : ℕ :=
  min ((j.1 + g - i.1) % g) ((i.1 + g - j.1) % g)

/-- A shortest cycle is induced: any edge between `c i` and `c j` has `cycDist g i j = 1`. -/
lemma shortest_cycle_no_chord {g : ℕ} {c : Fin g → V} (hc : IsCycle G g c)
    (hmin : ∀ k < g, ¬ ∃ c' : Fin k → V, IsCycle G k c')
    {i j : Fin g} (hadj : G.Adj (c i) (c j)) :
    cycDist g i j = 1 := by
  rcases hc with ⟨hg3, hinj, hstep⟩
  have hne : i ≠ j := fun h => hadj.ne (congrArg c h)
  let d1 : ℕ := (j.1 + g - i.1) % g
  let d2 : ℕ := (i.1 + g - j.1) % g
  have hd_sum : d1 + d2 = g ∧ 1 ≤ d1 ∧ 1 ≤ d2 := by
    have hij_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    dsimp only [d1, d2]
    by_cases hlt : i.1 < j.1
    · have h1 : (j.1 + g - i.1) % g = j.1 - i.1 := by
        rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.1 + g - j.1) % g = g - (j.1 - i.1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      omega
    · have h1 : (j.1 + g - i.1) % g = g - (i.1 - j.1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : (i.1 + g - j.1) % g = i.1 - j.1 := by
        rw [show i.1 + g - j.1 = (i.1 - j.1) + g by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
  by_contra hne1
  have hd1_ge2 : 2 ≤ d1 := by unfold cycDist at hne1; omega
  have hd2_ge2 : 2 ≤ d2 := by unfold cycDist at hne1; omega
  -- Build a shorter cycle of length `d1 + 1` (< g since `d2 ≥ 2`)
  let k : ℕ := d1 + 1
  have hk_lt : k < g := by omega
  let c' : Fin k → V := fun t => c ⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩
  have hc'_cyc : IsCycle G k c' := by
    refine ⟨by omega, ?_, ?_⟩
    · intro a b hab
      have hfin := hinj hab
      have hval : (i.1 + a.1) % g = (i.1 + b.1) % g := congrArg Fin.val hfin
      have ha : a.1 < g := by omega
      have hb : b.1 < g := by omega
      have hmod_eq : ∀ x y : ℕ, x < g → y < g → (i.1 + x) % g = (i.1 + y) % g → x = y := by
        intro x y hx hy hxy
        by_cases h1 : i.1 + x < g <;> by_cases h2 : i.1 + y < g
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hxy; omega
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hxy; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy; omega
      exact Fin.ext (hmod_eq a.1 b.1 ha hb hval)
    · intro t
      dsimp only [c']
      by_cases hlt : t.1 + 1 < k
      · have hmod1 : (t.1 + 1) % k = t.1 + 1 := Nat.mod_eq_of_lt hlt
        have hstep_t := hstep ⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩
        have hmod2 : ((i.1 + t.1) % g + 1) % g = (i.1 + (t.1 + 1) % k) % g := by
          rw [hmod1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        simpa [hmod2] using hstep_t
      · have ht : t.1 = d1 := by omega
        have hmod1 : (t.1 + 1) % k = 0 := by rw [show t.1 + 1 = k by omega, Nat.mod_self]
        have hmod_j : (i.1 + t.1) % g = j.1 := by
          rw [ht]
          dsimp only [d1]
          by_cases hlt' : i.1 < j.1
          · have h1 : (j.1 + g - i.1) % g = j.1 - i.1 := by
              rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [h1, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
          · have h1 : (j.1 + g - i.1) % g = g - (i.1 - j.1) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [h1, show i.1 + (g - (i.1 - j.1)) = j.1 + g by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt j.2]
        have hmod_i : (i.1 + (t.1 + 1) % k) % g = i.1 := by
          rw [hmod1, add_zero, Nat.mod_eq_of_lt i.2]
        have heq1 : (⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = j := Fin.ext hmod_j
        have heq2 : (⟨(i.1 + (t.1 + 1) % k) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = i := Fin.ext hmod_i
        rw [heq1, heq2]
        exact hadj.symm
  exact hmin k hk_lt ⟨c', hc'_cyc⟩

/-- Every vertex on a shortest cycle `c` of a 3-regular graph has a unique third neighbour `d i`,
which lies outside `image c`. -/
lemma shortest_cycle_spoke_not_mem {g : ℕ} {c : Fin g → V} (hc : IsCycle G g c)
    (hmin : ∀ k < g, ¬ ∃ c' : Fin k → V, IsCycle G k c')
    {i : Fin g} {w : V} (hadj : G.Adj (c i) w)
    (hne_next : w ≠ c ⟨(i.1 + 1) % g, Nat.mod_lt _ (Fin.pos i)⟩)
    (hne_prev : w ≠ c ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (Fin.pos i)⟩) :
    ∀ j : Fin g, w ≠ c j := by
  rcases hc with ⟨hg3, hinj, hstep⟩
  intro j hw
  subst hw
  have hcd := shortest_cycle_no_chord G ⟨hg3, hinj, hstep⟩ hmin hadj
  unfold cycDist at hcd
  have hor : (j.1 + g - i.1) % g = 1 ∨ (i.1 + g - j.1) % g = 1 := by omega
  rcases hor with h1 | h2
  · apply hne_next
    congr 1; apply Fin.ext; dsimp only
    by_cases hlt : i.1 < j.1
    · have : (j.1 + g - i.1) % g = j.1 - i.1 := by
        rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hj : j.1 = i.1 + 1 := by omega
      rw [hj, Nat.mod_eq_of_lt (by have := j.2; omega)]
    · have hne : j.1 ≠ i.1 := fun h => by
        have : (j.1 + g - i.1) % g = 0 := by rw [h, show i.1 + g - i.1 = g by omega, Nat.mod_self]
        omega
      have : (j.1 + g - i.1) % g = j.1 + g - i.1 := Nat.mod_eq_of_lt (by omega)
      have hj : j.1 = 0 ∧ i.1 = g - 1 := by have := i.2; have := j.2; omega
      rw [hj.1, hj.2, show g - 1 + 1 = g by omega, Nat.mod_self]
  · apply hne_prev
    congr 1; apply Fin.ext; dsimp only
    by_cases hlt : j.1 < i.1
    · have : (i.1 + g - j.1) % g = i.1 - j.1 := by
        rw [show i.1 + g - j.1 = (i.1 - j.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hj : j.1 = i.1 - 1 := by omega
      rw [hj, show i.1 + g - 1 = (i.1 - 1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.2; omega)]
    · have hne : i.1 ≠ j.1 := fun h => by
        have : (i.1 + g - j.1) % g = 0 := by rw [h, show j.1 + g - j.1 = g by omega, Nat.mod_self]
        omega
      have : (i.1 + g - j.1) % g = i.1 + g - j.1 := Nat.mod_eq_of_lt (by omega)
      have hj : i.1 = 0 ∧ j.1 = g - 1 := by have := i.2; have := j.2; omega
      rw [hj.1, hj.2, zero_add, Nat.mod_eq_of_lt (by omega)]

/-- For a shortest cycle of length `g ≥ 5`, the outer neighbours `d i` are pairwise distinct. -/
lemma shortest_cycle_spokes_inj {g : ℕ} (hg5 : 5 ≤ g) {c : Fin g → V} (hc : IsCycle G g c)
    (hmin : ∀ k < g, ¬ ∃ c' : Fin k → V, IsCycle G k c')
    {d : Fin g → V} (hd_adj : ∀ i, G.Adj (c i) (d i))
    (hd_out : ∀ i j, d i ≠ c j) :
    Function.Injective d := by
  rcases hc with ⟨hg3, hinj, hstep⟩
  -- Symmetric helper: if `d i = d j` and `1 ≤ a ≤ g / 2` where `a = (j - i) mod g`, contradiction!
  have hno : ∀ i j : Fin g, d i = d j →
      let a := (j.1 + g - i.1) % g
      1 ≤ a → 2 * a ≤ g → False := by
    intro i j hdij a ha1 ha2
    let k : ℕ := a + 2
    have hk_lt : k < g := by omega
    let c' : Fin k → V := fun t =>
      if ht : t.1 ≤ a then c ⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩ else d i
    have hmod_j : (i.1 + a) % g = j.1 := by
      have hne_ij : i.1 ≠ j.1 := by
        intro h; have : a = 0 := by dsimp [a]; rw [h, show j.1 + g - j.1 = g by omega, Nat.mod_self]
        omega
      dsimp only [a]
      by_cases hlt : i.1 < j.1
      · have h1 : (j.1 + g - i.1) % g = j.1 - i.1 := by
          rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
      · have h1 : (j.1 + g - i.1) % g = j.1 + g - i.1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show i.1 + (j.1 + g - i.1) = j.1 + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hc'_cyc : IsCycle G k c' := by
      refine ⟨by omega, ?_, ?_⟩
      · intro t1 t2 h12
        dsimp only [c'] at h12
        split_ifs at h12 with ht1 ht2 ht2
        · have hval : (i.1 + t1.1) % g = (i.1 + t2.1) % g := congrArg Fin.val (hinj h12)
          have h1 : t1.1 < g := by omega
          have h2 : t2.1 < g := by omega
          by_cases ha' : i.1 + t1.1 < g <;> by_cases hb' : i.1 + t2.1 < g
          · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            exact Fin.ext (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb'] at hval
            exact Fin.ext (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            exact Fin.ext (by omega)
        · exact (hd_out i _ h12.symm).elim
        · exact (hd_out i _ h12).elim
        · exact Fin.ext (by omega)
      · intro t
        dsimp only [c']
        by_cases ht1 : t.1 < a
        · have ht1_le : t.1 ≤ a := by omega
          have ht2_le : (t.1 + 1) % k ≤ a := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [dif_pos ht1_le, dif_pos ht2_le]
          have hstep_t := hstep ⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩
          have hmod : ((i.1 + t.1) % g + 1) % g = (i.1 + (t.1 + 1) % k) % g := by
            rw [Nat.mod_eq_of_lt (by omega : t.1 + 1 < k), Nat.mod_add_mod, add_assoc]
          have hfin : (⟨((i.1 + t.1) % g + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) =
              ⟨(i.1 + (t.1 + 1) % k) % g, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
          rwa [hfin] at hstep_t
        · by_cases ht2 : t.1 = a
          · have ht1_le : t.1 ≤ a := by omega
            have ht2_nle : ¬ ((t.1 + 1) % k ≤ a) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [dif_pos ht1_le, dif_neg ht2_nle]
            have heq : (⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = j := Fin.ext (by dsimp; rw [ht2, hmod_j])
            rw [heq, hdij]
            exact hd_adj j
          · have ht : t.1 = a + 1 := by omega
            have ht1_nle : ¬ (t.1 ≤ a) := by omega
            have ht2_le : (t.1 + 1) % k ≤ a := by rw [show t.1 + 1 = k by omega, Nat.mod_self]; omega
            rw [dif_neg ht1_nle, dif_pos ht2_le]
            have heq : (⟨(i.1 + (t.1 + 1) % k) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = i :=
              Fin.ext (by dsimp; rw [show t.1 + 1 = k by omega, Nat.mod_self, add_zero, Nat.mod_eq_of_lt i.2])
            rw [heq]
            exact (hd_adj i).symm
    exact hmin k hk_lt ⟨c', hc'_cyc⟩
  intro i j hdij
  by_contra hne
  have hij_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  let a := (j.1 + g - i.1) % g
  let b := (i.1 + g - j.1) % g
  have hab : a + b = g ∧ 1 ≤ a ∧ 1 ≤ b := by
    dsimp only [a, b]
    by_cases hlt : i.1 < j.1
    · have h1 : (j.1 + g - i.1) % g = j.1 - i.1 := by
        rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.1 + g - j.1) % g = g - (j.1 - i.1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      omega
    · have h1 : (j.1 + g - i.1) % g = g - (i.1 - j.1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : (i.1 + g - j.1) % g = i.1 - j.1 := by
        rw [show i.1 + g - j.1 = (i.1 - j.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  by_cases hle : 2 * a ≤ g
  · exact hno i j hdij hab.2.1 hle
  · exact hno j i hdij.symm hab.2.2 (by omega)

/-- For a shortest cycle of length `g ≥ 5`, if `d i` is adjacent to `d j`, then
`g ≤ cycDist g i j + 3`. In particular:
- for `g = 5`, `cycDist 5 i j = 2` (diagonals only, never consecutive);
- for `g = 6`, `cycDist 6 i j = 3` (antipodal only);
- for `g ≥ 7`, `¬ G.Adj (d i) (d j)` ALWAYS (zero cross-spoke edges!). -/
lemma shortest_cycle_spoke_adj_dist {g : ℕ} (hg5 : 5 ≤ g) {c : Fin g → V} (hc : IsCycle G g c)
    (hmin : ∀ k < g, ¬ ∃ c' : Fin k → V, IsCycle G k c')
    {d : Fin g → V} (hd_adj : ∀ i, G.Adj (c i) (d i))
    (hd_out : ∀ i j, d i ≠ c j)
    {i j : Fin g} (hdi_dj : G.Adj (d i) (d j)) :
    g ≤ cycDist g i j + 3 := by
  rcases hc with ⟨hg3, hinj, hstep⟩
  have hd_inj := shortest_cycle_spokes_inj G hg5 ⟨hg3, hinj, hstep⟩ hmin hd_adj hd_out
  have hne : i ≠ j := fun h => hdi_dj.ne (congrArg d h)
  have hno : ∀ i j : Fin g, G.Adj (d i) (d j) →
      let a := (j.1 + g - i.1) % g
      1 ≤ a → a + 3 < g → False := by
    intro i j hdd a ha1 ha3
    let k : ℕ := a + 3
    let c' : Fin k → V := fun t =>
      if ht : t.1 ≤ a then c ⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩
      else if t.1 = a + 1 then d j else d i
    have hmod_j : (i.1 + a) % g = j.1 := by
      have hne_ij : i.1 ≠ j.1 := by
        intro h; have : a = 0 := by dsimp [a]; rw [h, show j.1 + g - j.1 = g by omega, Nat.mod_self]
        omega
      dsimp only [a]
      by_cases hlt : i.1 < j.1
      · have h1 : (j.1 + g - i.1) % g = j.1 - i.1 := by
          rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt j.2]
      · have h1 : (j.1 + g - i.1) % g = j.1 + g - i.1 := Nat.mod_eq_of_lt (by omega)
        rw [h1, show i.1 + (j.1 + g - i.1) = j.1 + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hc'_cyc : IsCycle G k c' := by
      refine ⟨by omega, ?_, ?_⟩
      · intro t1 t2 h12
        dsimp only [c'] at h12
        split_ifs at h12 with h1 h2 h3 h4 h5 h6
        · have hval : (i.1 + t1.1) % g = (i.1 + t2.1) % g := congrArg Fin.val (hinj h12)
          have hlt1 : t1.1 < g := by omega
          have hlt2 : t2.1 < g := by omega
          by_cases ha' : i.1 + t1.1 < g <;> by_cases hb' : i.1 + t2.1 < g
          · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hval; exact Fin.ext (by omega)
          · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            exact Fin.ext (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb'] at hval
            exact Fin.ext (by omega)
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
            exact Fin.ext (by omega)
        · exact (hd_out j _ h12.symm).elim
        · exact (hd_out i _ h12.symm).elim
        · exact (hd_out j _ h12).elim
        · exact Fin.ext (by omega)
        · exact (hdd.ne h12.symm).elim
        · exact (hd_out i _ h12).elim
        · exact (hdd.ne h12).elim
        · exact Fin.ext (by omega)
      · intro t
        dsimp only [c']
        by_cases ht1 : t.1 < a
        · have ht1_le : t.1 ≤ a := by omega
          have ht2_le : (t.1 + 1) % k ≤ a := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          rw [dif_pos ht1_le, dif_pos ht2_le]
          have hstep_t := hstep ⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩
          have hmod : ((i.1 + t.1) % g + 1) % g = (i.1 + (t.1 + 1) % k) % g := by
            rw [Nat.mod_eq_of_lt (by omega : t.1 + 1 < k), Nat.mod_add_mod, add_assoc]
          have hfin : (⟨((i.1 + t.1) % g + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) =
              ⟨(i.1 + (t.1 + 1) % k) % g, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
          rwa [hfin] at hstep_t
        · by_cases ht2 : t.1 = a
          · have ht1_le : t.1 ≤ a := by omega
            have ht2_nle : ¬ ((t.1 + 1) % k ≤ a) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            have ht2_eq : (t.1 + 1) % k = a + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
            rw [dif_pos ht1_le, dif_neg ht2_nle, if_pos ht2_eq]
            have heq : (⟨(i.1 + t.1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = j := Fin.ext (by dsimp; rw [ht2, hmod_j])
            rw [heq]; exact hd_adj j
          · by_cases ht3 : t.1 = a + 1
            · have ht1_nle : ¬ (t.1 ≤ a) := by omega
              have ht2_nle : ¬ ((t.1 + 1) % k ≤ a) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
              have ht2_ne : (t.1 + 1) % k ≠ a + 1 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
              rw [dif_neg ht1_nle, if_pos ht3, dif_neg ht2_nle, if_neg ht2_ne]
              exact hdd.symm
            · have ht : t.1 = a + 2 := by omega
              have ht1_nle : ¬ (t.1 ≤ a) := by omega
              have ht1_ne : t.1 ≠ a + 1 := by omega
              have ht2_le : (t.1 + 1) % k ≤ a := by rw [show t.1 + 1 = k by omega, Nat.mod_self]; omega
              rw [dif_neg ht1_nle, if_neg ht1_ne, dif_pos ht2_le]
              have heq : (⟨(i.1 + (t.1 + 1) % k) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = i :=
                Fin.ext (by dsimp; rw [show t.1 + 1 = k by omega, Nat.mod_self, add_zero, Nat.mod_eq_of_lt i.2])
              rw [heq]; exact (hd_adj i).symm
    exact hmin k ha3 ⟨c', hc'_cyc⟩
  by_contra hlt
  unfold cycDist at hlt
  have hij_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
  let a := (j.1 + g - i.1) % g
  let b := (i.1 + g - j.1) % g
  have hab : a + b = g ∧ 1 ≤ a ∧ 1 ≤ b := by
    dsimp only [a, b]
    by_cases hlt' : i.1 < j.1
    · have h1 : (j.1 + g - i.1) % g = j.1 - i.1 := by
        rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (i.1 + g - j.1) % g = g - (j.1 - i.1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      omega
    · have h1 : (j.1 + g - i.1) % g = g - (i.1 - j.1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have h2 : (i.1 + g - j.1) % g = i.1 - j.1 := by
        rw [show i.1 + g - j.1 = (i.1 - j.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  by_cases hle : a ≤ b
  · exact hno i j hdi_dj hab.2.1 (by omega)
  · exact hno j i hdi_dj.symm hab.2.2 (by omega)

end CubicHelpers

-- ============================================================================
-- Section 6A: Shortest cycles of length g ≥ 7, g = 6, and g = 5
-- ============================================================================

section CycleCases567

open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For a shortest cycle `c : Fin g → V` (`g ≥ 4`) in a 3-regular graph, every cycle vertex `c i`
has a unique third neighbour `d i ∉ H := image c`. -/
lemma exists_cycle_spokes (hreg : ∀ v : V, G.degree v = 3)
    {g : ℕ} (hg4 : 4 ≤ g) {c : Fin g → V} (hc : IsCycle G g c)
    (hmin : ∀ k < g, ¬ ∃ c' : Fin k → V, IsCycle G k c') :
    ∃ d : Fin g → V,
      (∀ i, G.Adj (c i) (d i)) ∧
      (∀ i j, d i ≠ c j) ∧
      (∀ i, G.neighborFinset (c i) =
        {c ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩,
         c ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩,
         d i}) := by
  rcases hc with ⟨hg3, hinj, hstep⟩
  have hprev_adj : ∀ i : Fin g, G.Adj (c i) (c ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    have hs := hstep ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩
    have hmod : ((i.1 + g - 1) % g + 1) % g = i.1 := by
      by_cases hi0 : i.1 = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : g - 1 < g), show g - 1 + 1 = g by omega, Nat.mod_self]
      · have h1 : (i.1 + g - 1) % g = i.1 - 1 := by
          rw [show i.1 + g - 1 = (i.1 - 1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
    have heq : (⟨((i.1 + g - 1) % g + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = i := Fin.ext hmod
    rw [heq] at hs
    exact hs.symm
  have hne_np : ∀ i : Fin g,
      c ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩ ≠ c ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩ := by
    intro i heq
    have hval := congrArg Fin.val (hinj heq)
    dsimp only at hval
    by_cases hi0 : i.1 = 0
    · rw [hi0] at hval; simp only [zero_add] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    · by_cases hil : i.1 = g - 1
      · rw [hil, show g - 1 + 1 = g by omega, Nat.mod_self] at hval
        have h1 : (g - 1 + g - 1) % g = g - 2 := by
          rw [show g - 1 + g - 1 = (g - 2) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval
        have h1 : (i.1 + g - 1) % g = i.1 - 1 := by
          rw [show i.1 + g - 1 = (i.1 - 1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hval; omega
  have hex : ∀ i : Fin g, ∃ w : V, G.Adj (c i) w ∧ (∀ j : Fin g, w ≠ c j) ∧
      G.neighborFinset (c i) =
        {c ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩,
         c ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩, w} := by
    intro i
    obtain ⟨w, hcw, hw1, hw2, hset⟩ :=
      exists_third_nbr G (hreg (c i)) (hstep i) (hprev_adj i) (hne_np i)
    exact ⟨w, hcw, shortest_cycle_spoke_not_mem G ⟨hg3, hinj, hstep⟩ hmin hcw hw1 hw2, hset⟩
  choose d hd_adj hd_out hd_set using hex
  exact ⟨d, hd_adj, hd_out, hd_set⟩

/-- In a 3-regular graph with a shortest cycle `c` (`H = image c`), every cycle edge `s(c i, c (i+1))`
conflicts with at most `4` edges in `edgesOutside G H`. -/
lemma cycle_edge_out_conflicts_le_four (hΔ : ∀ v, G.degree v ≤ 3)
    {g : ℕ} (hg : 3 ≤ g) {c d : Fin g → V}
    (hstep : ∀ i : Fin g, G.Adj (c i) (c ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩))
    (hd_adj : ∀ i, G.Adj (c i) (d i))
    (hd_out : ∀ i j, d i ≠ c j)
    (hd_set : ∀ i, G.neighborFinset (c i) =
      {c ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩,
       c ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩, d i})
    (i : Fin g) :
    ((edgesOutside G (Finset.univ.image c)).filter
      (fun f => EdgesConflict G (mkEdge G (hstep i)) f)).card ≤ 4 := by
  let H : Finset V := Finset.univ.image c
  let j : Fin g := ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩
  have hiH : c i ∈ H := Finset.mem_image_of_mem c (Finset.mem_univ i)
  have hjH : c j ∈ H := Finset.mem_image_of_mem c (Finset.mem_univ j)
  have hsub1 := out_conflicts_internal_subset G hiH hjH (hstep i)
  have hsub2 : (G.neighborFinset (c i) ∪ G.neighborFinset (c j)) \ H ⊆ {d i, d j} := by
    intro w hw
    obtain ⟨hwU, hwH⟩ := Finset.mem_sdiff.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hwU with h1 | h2
    · rw [hd_set i] at h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact (hwH (Finset.mem_image_of_mem c (Finset.mem_univ _))).elim
      · exact (hwH (Finset.mem_image_of_mem c (Finset.mem_univ _))).elim
      · exact Or.inl rfl
    · rw [hd_set j] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · exact (hwH (Finset.mem_image_of_mem c (Finset.mem_univ _))).elim
      · exact (hwH (Finset.mem_image_of_mem c (Finset.mem_univ _))).elim
      · exact Or.inr rfl
  have hdiH : d i ∉ H := fun h => by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out i k hk.symm
  have hdjH : d j ∉ H := fun h => by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out j k hk.symm
  have hsub3 : (edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G (hstep i)) f) ⊆
      (incEdges G (d i) ∩ edgesOutside G H) ∪ (incEdges G (d j) ∩ edgesOutside G H) := by
    intro f hf
    obtain ⟨w, hw, hfw⟩ := Finset.mem_biUnion.mp (hsub1 hf)
    rcases Finset.mem_insert.mp (hsub2 hw) with rfl | hw'
    · exact Finset.mem_union_left _ hfw
    · rw [Finset.mem_singleton.mp hw'] at hfw
      exact Finset.mem_union_right _ hfw
  have hc1 := card_incEdges_inter_outside_le_two G hΔ hdiH hiH (hd_adj i).symm
  have hc2 := card_incEdges_inter_outside_le_two G hΔ hdjH hjH (hd_adj j).symm
  have hle := Finset.card_le_card hsub3
  have hun := Finset.card_union_le (incEdges G (d i) ∩ edgesOutside G H) (incEdges G (d j) ∩ edgesOutside G H)
  dsimp only [H] at hle hun hc1 hc2 ⊢
  omega

/-- Every edge of `G` is either in `edgesOutside G (image c)`, a cycle edge `s(c i, c (i+1))`,
or a spoke `s(c i, d i)`. -/
lemma cycle_edges_cover {g : ℕ} (hg : 3 ≤ g) {c d : Fin g → V}
    (hstep : ∀ i : Fin g, G.Adj (c i) (c ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩))
    (hd_adj : ∀ i, G.Adj (c i) (d i))
    (hd_set : ∀ i, G.neighborFinset (c i) =
      {c ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩,
       c ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩, d i})
    (e : G.edgeSet) :
    e ∈ edgesOutside G (Finset.univ.image c) ∨
    (∃ i : Fin g, e = mkEdge G (hstep i)) ∨
    (∃ i : Fin g, e = mkEdge G (hd_adj i)) := by
  by_cases hout : e ∈ edgesOutside G (Finset.univ.image c)
  · exact Or.inl hout
  · right
    rw [mem_edgesOutside] at hout
    push_neg at hout
    obtain ⟨x, hx_in, hxH⟩ := hout
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxH
    obtain ⟨y, hcy, heq⟩ := exists_adj_of_mem_edge G hx_in
    have hym : y ∈ G.neighborFinset (c i) := (SimpleGraph.mem_neighborFinset G (c i) y).mpr hcy
    rw [hd_set i] at hym
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym
    rcases hym with rfl | rfl | rfl
    · left; exact ⟨i, heq⟩
    · left
      let prev : Fin g := ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩
      refine ⟨prev, ?_⟩
      rw [heq]
      apply Subtype.ext
      have hmod : (prev.1 + 1) % g = i.1 := by
        dsimp only [prev]
        by_cases hi0 : i.1 = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : g - 1 < g), show g - 1 + 1 = g by omega, Nat.mod_self]
        · have h1 : (i.1 + g - 1) % g = i.1 - 1 := by
            rw [show i.1 + g - 1 = (i.1 - 1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
      have hfeq : (⟨(prev.1 + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = i := Fin.ext hmod
      show s(c i, c prev) = s(c prev, c ⟨(prev.1 + 1) % g, _⟩)
      rw [hfeq]; exact Sym2.eq_swap
    · right; exact ⟨i, heq⟩

/-- Helper: in a shortest cycle (`g ≥ 5`), `c i`'s unique neighbour outside `H` is `d i`. -/
lemma cycle_only_out_nbr {g : ℕ} (hg : 3 ≤ g) {c d : Fin g → V}
    (hd_set : ∀ i, G.neighborFinset (c i) =
      {c ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩,
       c ⟨(i.1 + g - 1) % g, Nat.mod_lt _ (by omega)⟩, d i})
    (i : Fin g) :
    ∀ z : V, G.Adj (c i) z → z ∉ Finset.univ.image c → z = d i := by
  intro z hcz hzH
  have hzm : z ∈ G.neighborFinset (c i) := (SimpleGraph.mem_neighborFinset G (c i) z).mpr hcz
  rw [hd_set i] at hzm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
  rcases hzm with rfl | rfl | rfl
  · exact (hzH (Finset.mem_image_of_mem c (Finset.mem_univ _))).elim
  · exact (hzH (Finset.mem_image_of_mem c (Finset.mem_univ _))).elim
  · rfl

-- ============================================================================
-- Case g ≥ 7: Alon-Tarsi list-colouring of C_g^+
-- ============================================================================

theorem color_cubic_ge_7 (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    {g : ℕ} (hg7 : 7 ≤ g) {c : Fin g → V} (hc : IsCycle G g c)
    (hmin : ∀ k < g, ¬ ∃ c' : Fin k → V, IsCycle G k c') :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  have hΔ : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  obtain ⟨d, hd_adj, hd_out, hd_set⟩ := exists_cycle_spokes G hreg (by omega) hc hmin
  rcases hc with ⟨hg3, hc_inj, hstep⟩
  have hd_inj := shortest_cycle_spokes_inj G (by omega) ⟨hg3, hc_inj, hstep⟩ hmin hd_adj hd_out
  have hd_nonadj : ∀ i j : Fin g, ¬ G.Adj (d i) (d j) := by
    intro i j hdd
    have hdist := shortest_cycle_spoke_adj_dist G (by omega) ⟨hg3, hc_inj, hstep⟩ hmin hd_adj hd_out hdd
    have hle : cycDist g i j ≤ g / 2 := by
      unfold cycDist
      have hne : i ≠ j := fun h => hdd.ne (congrArg d h)
      have hij : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      by_cases hlt : i.1 < j.1
      · have h1 : (j.1 + g - i.1) % g = j.1 - i.1 := by
          rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (i.1 + g - j.1) % g = g - (j.1 - i.1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        omega
      · have h1 : (j.1 + g - i.1) % g = g - (i.1 - j.1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h2 : (i.1 + g - j.1) % g = i.1 - j.1 := by
          rw [show i.1 + g - j.1 = (i.1 - j.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    omega
  let H : Finset V := Finset.univ.image c
  have hH_ne : H.Nonempty := ⟨c ⟨0, by omega⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
  obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ H hH_ne
  let E_out : Finset G.edgeSet := edgesOutside G H
  -- Index `2 * i` = spoke `s_i`, `2 * i + 1` = cycle edge `e_i`
  let es : Fin (2 * g) → G.edgeSet := fun k =>
    if k.1 % 2 = 0 then mkEdge G (hd_adj ⟨k.1 / 2, by omega⟩)
    else mkEdge G (hstep ⟨k.1 / 2, by omega⟩)
  let L : Fin (2 * g) → Finset (Fin 10) := fun k =>
    Finset.univ \ ((E_out.filter (fun f => EdgesConflict G (es k) f)).image c₀)
  have hL : ∀ k : Fin (2 * g), (if k.1 % 2 = 0 then 4 else 6) ≤ (L k).card := by
    intro k
    have hcard_sdiff : (L k).card ≥ 10 - (E_out.filter (fun f => EdgesConflict G (es k) f)).card := by
      dsimp only [L]
      have h1 : ((E_out.filter (fun f => EdgesConflict G (es k) f)).image c₀).card ≤
          (E_out.filter (fun f => EdgesConflict G (es k) f)).card := Finset.card_image_le
      have h2 := Finset.le_card_sdiff ((E_out.filter (fun f => EdgesConflict G (es k) f)).image c₀) (Finset.univ : Finset (Fin 10))
      have h3 : (Finset.univ : Finset (Fin 10)).card = 10 := by simp
      omega
    by_cases hev : k.1 % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hes : es k = mkEdge G (hd_adj ⟨k.1 / 2, by omega⟩) := by simp [es, hev]
      rw [hes] at hcard_sdiff
      have hciH : c ⟨k.1 / 2, by omega⟩ ∈ H := Finset.mem_image_of_mem c (Finset.mem_univ _)
      have hdiH : d ⟨k.1 / 2, by omega⟩ ∉ H := fun h => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact hd_out _ j hj.symm
      have hle6 := card_out_conflicts_spoke_le G hΔ hciH hdiH (hd_adj ⟨k.1 / 2, by omega⟩)
        (cycle_only_out_nbr G hg3 hd_set ⟨k.1 / 2, by omega⟩)
      change 10 - (edgesOutside G H |>.filter (fun f => EdgesConflict G (mkEdge G (hd_adj ⟨k.1 / 2, by omega⟩)) f)).card ≤ (L k).card at hcard_sdiff
      omega
    · simp only [hev, ↓reduceIte]
      have hes : es k = mkEdge G (hstep ⟨k.1 / 2, by omega⟩) := by simp [es, hev]
      rw [hes] at hcard_sdiff
      have hle4 := cycle_edge_out_conflicts_le_four G hΔ hg3 hstep hd_adj hd_out hd_set ⟨k.1 / 2, by omega⟩
      change 10 - (edgesOutside G (Finset.univ.image c) |>.filter (fun f => EdgesConflict G (mkEdge G (hstep ⟨k.1 / 2, by omega⟩)) f)).card ≤ (L k).card at hcard_sdiff
      omega
  obtain ⟨f, hfL, hfcol⟩ := list_color_Cg_plus g hg7 L hL
  -- Helper: `es k ∉ E_out`
  have hes_disj : ∀ k : Fin (2 * g), es k ∉ E_out := by
    intro k hk
    rw [mem_edgesOutside] at hk
    by_cases hev : k.1 % 2 = 0
    · simp only [es, hev, ↓reduceIte] at hk
      exact hk (c ⟨k.1 / 2, by omega⟩) (by simp [mkEdge]) (Finset.mem_image_of_mem c (Finset.mem_univ _))
    · simp only [es, hev, ↓reduceIte] at hk
      exact hk (c ⟨k.1 / 2, by omega⟩) (by simp [mkEdge]) (Finset.mem_image_of_mem c (Finset.mem_univ _))
  -- Helper: `es` is injective
  have hes_inj : Function.Injective es := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0
    · simp only [es, ha, hb, ↓reduceIte, mkEdge] at hval
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hi := congrArg Fin.val (hc_inj h1); dsimp only at hi; exact Fin.ext (by omega)
      · exact (hd_out _ _ h1.symm).elim
    · simp only [es, ha, hb, ↓reduceIte, mkEdge] at hval
      rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact (hd_out _ _ h2).elim
      · exact (hd_out _ _ h2).elim
    · simp only [es, ha, hb, ↓reduceIte, mkEdge] at hval
      rcases Sym2.eq_iff.mp hval with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact (hd_out _ _ h2.symm).elim
      · exact (hd_out _ _ h1.symm).elim
    · simp only [es, ha, hb, ↓reduceIte, mkEdge] at hval
      let ia : Fin g := ⟨a.1 / 2, by omega⟩
      let ib : Fin g := ⟨b.1 / 2, by omega⟩
      rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hi := congrArg Fin.val (hc_inj h1); dsimp only at hi; exact Fin.ext (by omega)
      · have h1v := congrArg Fin.val (hc_inj h1)
        have h2v := congrArg Fin.val (hc_inj h2)
        dsimp only at h1v h2v
        have hmod1 : (ia.1 + 1) % g = ib.1 := h2v
        have hmod2 : (ib.1 + 1) % g = ia.1 := h1v.symm
        have h2step : (ia.1 + 2) % g = ia.1 := by
          calc (ia.1 + 2) % g = ((ia.1 + 1) + 1) % g := rfl
            _ = ((ia.1 + 1) % g + 1) % g := (Nat.mod_add_mod (ia.1 + 1) g 1).symm
            _ = (ib.1 + 1) % g := by rw [hmod1]
            _ = ia.1 := hmod2
        by_cases hlt : ia.1 + 2 < g
        · rw [Nat.mod_eq_of_lt hlt] at h2step; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2step; omega
  -- Helper: any conflict `EdgesConflict G (es a) (es b)` forces `f a ≠ f b` via `hfcol`!
  have hf_conf : ∀ a b : Fin (2 * g), EdgesConflict G (es a) (es b) → f a ≠ f b := by
    intro a b hconf
    have hne : a ≠ b := fun h => hconf.1 (congrArg es h)
    -- Any adjacency `G.Adj (c i) (d j)` forces `i = j`
    have hcd_eq : ∀ i j : Fin g, G.Adj (c i) (d j) → i = j := by
      intro i j hadj
      have hdjH : d j ∉ H := fun h => by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out j k hk.symm
      exact hd_inj (cycle_only_out_nbr G hg3 hd_set i (d j) hadj hdjH).symm
    -- Helper: `cycDist g i j = 1` means `(j - i) mod g = 1` or `(i - j) mod g = 1`
    have hdist1 : ∀ i j : Fin g, G.Adj (c i) (c j) →
        (j.1 = (i.1 + 1) % g) ∨ (i.1 = (j.1 + 1) % g) := by
      intro i j hadj
      have hcd := shortest_cycle_no_chord G ⟨hg3, hc_inj, hstep⟩ hmin hadj
      unfold cycDist at hcd
      have hor : (j.1 + g - i.1) % g = 1 ∨ (i.1 + g - j.1) % g = 1 := by omega
      rcases hor with h1 | h2
      · left
        by_cases hlt : i.1 < j.1
        · have h' : (j.1 + g - i.1) % g = j.1 - i.1 := by
            rw [show j.1 + g - i.1 = (j.1 - i.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hj : j.1 = i.1 + 1 := by omega
          rw [hj, Nat.mod_eq_of_lt (by omega)]
        · have h' : (j.1 + g - i.1) % g = j.1 + g - i.1 := Nat.mod_eq_of_lt (by
            have hne_ij : j.1 ≠ i.1 := fun h => by
              have : (j.1 + g - i.1) % g = 0 := by rw [h, show i.1 + g - i.1 = g by omega, Nat.mod_self]
              omega
            omega)
          have hj : j.1 = 0 ∧ i.1 = g - 1 := by have := i.2; have := j.2; omega
          rw [hj.1, hj.2, show g - 1 + 1 = g by omega, Nat.mod_self]
      · right
        by_cases hlt : j.1 < i.1
        · have h' : (i.1 + g - j.1) % g = i.1 - j.1 := by
            rw [show i.1 + g - j.1 = (i.1 - j.1) + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hi : i.1 = j.1 + 1 := by omega
          rw [hi, Nat.mod_eq_of_lt (by omega)]
        · have h' : (i.1 + g - j.1) % g = i.1 + g - j.1 := Nat.mod_eq_of_lt (by
            have hne_ij : i.1 ≠ j.1 := fun h => by
              have : (i.1 + g - j.1) % g = 0 := by rw [h, show j.1 + g - j.1 = g by omega, Nat.mod_self]
              omega
            omega)
          have hi : i.1 = 0 ∧ j.1 = g - 1 := by have := i.2; have := j.2; omega
          rw [hi.1, hi.2, show g - 1 + 1 = g by omega, Nat.mod_self]
    -- Helper: invoke `hfcol` for step `st` from `p` to `q`
    have hstep_ne : ∀ (p q : Fin (2 * g)) (st : ℕ),
        ((p.1 % 2 = 0 ∧ st ∈ ([1, 2, 3] : List ℕ)) ∨ (p.1 % 2 = 1 ∧ st ∈ ([1, 2, 3, 4] : List ℕ))) →
        (p.1 + st) % (2 * g) = q.1 → f p ≠ f q := by
      intro p q st hst heq
      have h := hfcol p st hst
      have hfin : (⟨(p.1 + st) % (2 * g), Nat.mod_lt _ (by omega)⟩ : Fin (2 * g)) = q := Fin.ext heq
      rwa [hfin] at h
    -- Helper: arithmetic for `(2 * i + k) % (2 * g)`
    have hmod_step : ∀ (x y d : ℕ), x < g → y < g → y = (x + d) % g → d ≤ 2 →
        ∀ (r1 r2 : ℕ), r1 < 2 → r2 < 2 → 2 * d + r2 ≥ r1 →
        ((2 * x + r1) + (2 * d + r2 - r1)) % (2 * g) = 2 * y + r2 := by
      intro x y d hx hy hxy hd r1 r2 hr1 hr2 hge
      have hsum : (2 * x + r1) + (2 * d + r2 - r1) = 2 * (x + d) + r2 := by omega
      rw [hsum]
      by_cases hlt : x + d < g
      · rw [Nat.mod_eq_of_lt hlt] at hxy
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    -- Extract endpoints of `es a` and `es b` and check all 4 parity combinations!
    obtain ⟨_, x, hx, y, hy, hxy⟩ := hconf
    by_cases ha : a.1 % 2 = 0 <;> by_cases hb : b.1 % 2 = 0
    · -- Both spokes: `s_{ia}` and `s_{ib}`
      let ia : Fin g := ⟨a.1 / 2, by omega⟩
      let ib : Fin g := ⟨b.1 / 2, by omega⟩
      simp only [es, ha, hb, ↓reduceIte, mem_mkEdge_iff] at hx hy
      have hc_adj : G.Adj (c ia) (c ib) := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rcases hxy with h | h
          · exact (hne (Fin.ext (by have := congrArg Fin.val (hc_inj h); dsimp only [ia, ib] at this; omega))).elim
          · exact h
        · rcases hxy with h | h
          · exact (hd_out _ _ h.symm).elim
          · exact (hne (Fin.ext (by have := congrArg Fin.val (hcd_eq ia ib h); dsimp only [ia, ib] at this; omega))).elim
        · rcases hxy with h | h
          · exact (hd_out _ _ h).elim
          · exact (hne (Fin.ext (by have := congrArg Fin.val (hcd_eq ib ia h.symm); dsimp only [ia, ib] at this; omega))).elim
        · rcases hxy with h | h
          · exact (hne (Fin.ext (by have := congrArg Fin.val (hd_inj h); dsimp only [ia, ib] at this; omega))).elim
          · exact (hd_nonadj ia ib h).elim
      rcases hdist1 ia ib hc_adj with h1 | h2
      · exact hstep_ne a b 2 (Or.inl ⟨ha, by simp⟩) (by
          have := hmod_step ia.1 ib.1 1 ia.2 ib.2 h1 (by omega) 0 0 (by omega) (by omega) (by omega)
          have ha2 : 2 * ia.1 + 0 = a.1 := by dsimp [ia]; omega
          have hb2 : 2 * ib.1 + 0 = b.1 := by dsimp [ib]; omega
          simpa [ha2, hb2] using this)
      · exact (hstep_ne b a 2 (Or.inl ⟨hb, by simp⟩) (by
          have := hmod_step ib.1 ia.1 1 ib.2 ia.2 h2 (by omega) 0 0 (by omega) (by omega) (by omega)
          have ha2 : 2 * ia.1 + 0 = a.1 := by dsimp [ia]; omega
          have hb2 : 2 * ib.1 + 0 = b.1 := by dsimp [ib]; omega
          simpa [ha2, hb2] using this)).symm
    · -- `a` spoke (`2*ia`), `b` cycle edge (`2*ib + 1`)
      let ia : Fin g := ⟨a.1 / 2, by omega⟩
      let ib : Fin g := ⟨b.1 / 2, by omega⟩
      let ib1 : Fin g := ⟨(ib.1 + 1) % g, Nat.mod_lt _ (by omega)⟩
      simp only [es, ha, hb, ↓reduceIte, mem_mkEdge_iff] at hx hy
      have hrel : ia = ib ∨ ia = ib1 ∨ G.Adj (c ia) (c ib) ∨ G.Adj (c ia) (c ib1) := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rcases hxy with h | h
          · exact Or.inl (hc_inj h)
          · exact Or.inr (Or.inr (Or.inl h))
        · rcases hxy with h | h
          · exact Or.inr (Or.inl (hc_inj h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rcases hxy with h | h
          · exact (hd_out _ _ h).elim
          · exact Or.inl (hcd_eq ib ia h.symm).symm
        · rcases hxy with h | h
          · exact (hd_out _ _ h).elim
          · exact Or.inr (Or.inl (hcd_eq ib1 ia h.symm).symm)
      have hcases : ib.1 = ia.1 ∨ ib.1 = (ia.1 + 1) % g ∨ ia.1 = (ib.1 + 1) % g ∨ ia.1 = (ib.1 + 2) % g := by
        have hstep2 : ∀ x y : Fin g, y.1 = (x.1 + 1) % g → (y.1 + 1) % g = (x.1 + 2) % g := by
          intro x y h; rw [h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rcases hrel with h | h | h | h
        · left; exact (congrArg Fin.val h).symm
        · right; right; left; exact congrArg Fin.val h
        · rcases hdist1 ia ib h with h1 | h2
          · right; left; exact h1
          · right; right; left; exact h2
        · rcases hdist1 ia ib1 h with h1 | h2
          · -- `(ib.1 + 1) % g = (ia.1 + 1) % g → ib.1 = ia.1`
            left; dsimp only [ib1] at h1
            by_cases hlt1 : ib.1 + 1 < g <;> by_cases hlt2 : ia.1 + 1 < g
            · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
            · rw [Nat.mod_eq_of_lt hlt1, show ia.1 + 1 = g by omega, Nat.mod_self] at h1; omega
            · rw [show ib.1 + 1 = g by omega, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at h1; omega
            · omega
          · right; right; right; exact h2.trans (hstep2 ib ib1 rfl)
      have ha2 : 2 * ia.1 + 0 = a.1 := by dsimp [ia]; omega
      have hb2 : 2 * ib.1 + 1 = b.1 := by dsimp [ib]; omega
      have hb_odd : b.1 % 2 = 1 := by omega
      rcases hcases with h | h | h | h
      · exact hstep_ne a b 1 (Or.inl ⟨ha, by simp⟩) (by
          have := hmod_step ia.1 ib.1 0 ia.2 ib.2 (by rw [h, add_zero, Nat.mod_eq_of_lt ia.2]) (by omega) 0 1 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)
      · exact hstep_ne a b 3 (Or.inl ⟨ha, by simp⟩) (by
          have := hmod_step ia.1 ib.1 1 ia.2 ib.2 h (by omega) 0 1 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)
      · exact (hstep_ne b a 1 (Or.inr ⟨hb_odd, by simp⟩) (by
          have := hmod_step ib.1 ia.1 1 ib.2 ia.2 h (by omega) 1 0 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)).symm
      · exact (hstep_ne b a 3 (Or.inr ⟨hb_odd, by simp⟩) (by
          have := hmod_step ib.1 ia.1 2 ib.2 ia.2 h (by omega) 1 0 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)).symm
    · -- `a` cycle edge (`2*ia + 1`), `b` spoke (`2*ib`) — symmetric to previous case!
      let ia : Fin g := ⟨a.1 / 2, by omega⟩
      let ia1 : Fin g := ⟨(ia.1 + 1) % g, Nat.mod_lt _ (by omega)⟩
      let ib : Fin g := ⟨b.1 / 2, by omega⟩
      simp only [es, ha, hb, ↓reduceIte, mem_mkEdge_iff] at hx hy
      have hrel : ib = ia ∨ ib = ia1 ∨ G.Adj (c ib) (c ia) ∨ G.Adj (c ib) (c ia1) := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rcases hxy with h | h
          · exact Or.inl (hc_inj h.symm)
          · exact Or.inr (Or.inr (Or.inl h.symm))
        · rcases hxy with h | h
          · exact (hd_out _ _ h.symm).elim
          · exact Or.inl (hcd_eq ia ib h).symm
        · rcases hxy with h | h
          · exact Or.inr (Or.inl (hc_inj h.symm))
          · exact Or.inr (Or.inr (Or.inr h.symm))
        · rcases hxy with h | h
          · exact (hd_out _ _ h.symm).elim
          · exact Or.inr (Or.inl (hcd_eq ia1 ib h).symm)
      have hcases : ia.1 = ib.1 ∨ ia.1 = (ib.1 + 1) % g ∨ ib.1 = (ia.1 + 1) % g ∨ ib.1 = (ia.1 + 2) % g := by
        have hstep2 : ∀ x y : Fin g, y.1 = (x.1 + 1) % g → (y.1 + 1) % g = (x.1 + 2) % g := by
          intro x y h; rw [h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rcases hrel with h | h | h | h
        · left; exact (congrArg Fin.val h).symm
        · right; right; left; exact congrArg Fin.val h
        · rcases hdist1 ib ia h with h1 | h2
          · right; left; exact h1
          · right; right; left; exact h2
        · rcases hdist1 ib ia1 h with h1 | h2
          · left; dsimp only [ia1] at h1
            by_cases hlt1 : ia.1 + 1 < g <;> by_cases hlt2 : ib.1 + 1 < g
            · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
            · rw [Nat.mod_eq_of_lt hlt1, show ib.1 + 1 = g by omega, Nat.mod_self] at h1; omega
            · rw [show ia.1 + 1 = g by omega, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at h1; omega
            · omega
          · right; right; right; exact h2.trans (hstep2 ia ia1 rfl)
      have ha2 : 2 * ia.1 + 1 = a.1 := by dsimp [ia]; omega
      have hb2 : 2 * ib.1 + 0 = b.1 := by dsimp [ib]; omega
      have ha_odd : a.1 % 2 = 1 := by omega
      rcases hcases with h | h | h | h
      · exact (hstep_ne b a 1 (Or.inl ⟨hb, by simp⟩) (by
          have := hmod_step ib.1 ia.1 0 ib.2 ia.2 (by rw [h, add_zero, Nat.mod_eq_of_lt ib.2]) (by omega) 0 1 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)).symm
      · exact (hstep_ne b a 3 (Or.inl ⟨hb, by simp⟩) (by
          have := hmod_step ib.1 ia.1 1 ib.2 ia.2 h (by omega) 0 1 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)).symm
      · exact hstep_ne a b 1 (Or.inr ⟨ha_odd, by simp⟩) (by
          have := hmod_step ia.1 ib.1 1 ia.2 ib.2 h (by omega) 1 0 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)
      · exact hstep_ne a b 3 (Or.inr ⟨ha_odd, by simp⟩) (by
          have := hmod_step ia.1 ib.1 2 ia.2 ib.2 h (by omega) 1 0 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)
    · -- Both cycle edges: `2*ia + 1` and `2*ib + 1`
      let ia : Fin g := ⟨a.1 / 2, by omega⟩
      let ia1 : Fin g := ⟨(ia.1 + 1) % g, Nat.mod_lt _ (by omega)⟩
      let ib : Fin g := ⟨b.1 / 2, by omega⟩
      let ib1 : Fin g := ⟨(ib.1 + 1) % g, Nat.mod_lt _ (by omega)⟩
      have hne_i : ia ≠ ib := fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp [ia, ib] at this; omega))
      simp only [es, ha, hb, ↓reduceIte, mem_mkEdge_iff] at hx hy
      have hstep2 : ∀ x y : Fin g, y.1 = (x.1 + 1) % g → (y.1 + 1) % g = (x.1 + 2) % g := by
        intro x y h; rw [h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hmod_cancel : ∀ x y : Fin g, (x.1 + 1) % g = (y.1 + 1) % g → x = y := by
        intro x y h
        by_cases h1 : x.1 + 1 < g <;> by_cases h2 : y.1 + 1 < g
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; exact Fin.ext (by omega)
        · rw [Nat.mod_eq_of_lt h1, show y.1 + 1 = g by omega, Nat.mod_self] at h; omega
        · rw [show x.1 + 1 = g by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
        · exact Fin.ext (by omega)
      have hcases : ib.1 = (ia.1 + 1) % g ∨ ib.1 = (ia.1 + 2) % g ∨
          ia.1 = (ib.1 + 1) % g ∨ ia.1 = (ib.1 + 2) % g := by
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rcases hxy with h | h
          · exact (hne_i (hc_inj h)).elim
          · rcases hdist1 ia ib h with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inr (Or.inl h2))
        · rcases hxy with h | h
          · exact Or.inr (Or.inr (Or.inl (congrArg Fin.val (hc_inj h))))
          · rcases hdist1 ia ib1 h with h1 | h2
            · exact (hne_i (hmod_cancel ib ia h1).symm).elim
            · exact Or.inr (Or.inr (Or.inr (h2.trans (hstep2 ib ib1 rfl))))
        · rcases hxy with h | h
          · exact Or.inl (congrArg Fin.val (hc_inj h.symm))
          · rcases hdist1 ia1 ib h with h1 | h2
            · exact Or.inr (Or.inl (h1.trans (hstep2 ia ia1 rfl)))
            · exact (hne_i (hmod_cancel ia ib h2)).elim
        · rcases hxy with h | h
          · exact (hne_i (hmod_cancel ia ib (congrArg Fin.val (hc_inj h)))).elim
          · rcases hdist1 ia1 ib1 h with h1 | h2
            · -- `(ib+1)%g = ((ia+1)%g + 1)%g → ib = (ia+1)%g`
              have h1' : (ib.1 + 1) % g = (ia1.1 + 1) % g := h1
              exact Or.inl (congrArg Fin.val (hmod_cancel ib ia1 h1'))
            · have h2' : (ia.1 + 1) % g = (ib1.1 + 1) % g := h2
              exact Or.inr (Or.inr (Or.inl (congrArg Fin.val (hmod_cancel ia ib1 h2'))))
      have ha2 : 2 * ia.1 + 1 = a.1 := by dsimp [ia]; omega
      have hb2 : 2 * ib.1 + 1 = b.1 := by dsimp [ib]; omega
      have ha_odd : a.1 % 2 = 1 := by omega
      have hb_odd : b.1 % 2 = 1 := by omega
      rcases hcases with h | h | h | h
      · exact hstep_ne a b 2 (Or.inr ⟨ha_odd, by simp⟩) (by
          have := hmod_step ia.1 ib.1 1 ia.2 ib.2 h (by omega) 1 1 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)
      · exact hstep_ne a b 4 (Or.inr ⟨ha_odd, by simp⟩) (by
          have := hmod_step ia.1 ib.1 2 ia.2 ib.2 h (by omega) 1 1 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)
      · exact (hstep_ne b a 2 (Or.inr ⟨hb_odd, by simp⟩) (by
          have := hmod_step ib.1 ia.1 1 ib.2 ia.2 h (by omega) 1 1 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)).symm
      · exact (hstep_ne b a 4 (Or.inr ⟨hb_odd, by simp⟩) (by
          have := hmod_step ib.1 ia.1 2 ib.2 ia.2 h (by omega) 1 1 (by omega) (by omega) (by omega)
          simpa [ha2, hb2] using this)).symm
  -- Assemble the global colouring `col`
  let col : G.edgeSet → Fin 10 := fun e =>
    if h : ∃ k : Fin (2 * g), e = es k then f h.choose else c₀ e
  have hcol_es : ∀ k : Fin (2 * g), col (es k) = f k := by
    intro k
    have hex : ∃ j : Fin (2 * g), es k = es j := ⟨k, rfl⟩
    simp only [col, dif_pos hex]
    exact congrArg f (hes_inj hex.choose_spec.symm)
  have hcol_out : ∀ e ∈ E_out, col e = c₀ e := by
    intro e he
    have hnex : ¬ ∃ k : Fin (2 * g), e = es k := fun ⟨k, hk⟩ => hes_disj k (hk ▸ he)
    simp only [col, dif_neg hnex]
  have hes_cov : ∀ e : G.edgeSet, e ∈ E_out ∨ ∃ k : Fin (2 * g), e = es k := by
    intro e
    rcases cycle_edges_cover G hg3 hstep hd_adj hd_set e with hout | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl hout
    · refine Or.inr ⟨⟨2 * i.1 + 1, by omega⟩, ?_⟩
      have hodd : (2 * i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
      simp only [es, hodd, ↓reduceIte]
      have hfin : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin g) = i := Fin.ext hdiv
      have hfin2 : (⟨((2 * i.1 + 1) / 2 + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) =
          ⟨(i.1 + 1) % g, Nat.mod_lt _ (Fin.pos i)⟩ := Fin.ext (by dsimp; rw [hdiv])
      exact Subtype.ext (congrArg₂ (fun x y => s(x, y)) (congrArg c hfin.symm) (congrArg c hfin2.symm))
    · refine Or.inr ⟨⟨2 * i.1, by omega⟩, ?_⟩
      have hev : (2 * i.1) % 2 = 0 := by omega
      have hdiv : (2 * i.1) / 2 = i.1 := by omega
      simp only [es, hev, ↓reduceIte]
      have hfin : (⟨(2 * i.1) / 2, by omega⟩ : Fin g) = i := Fin.ext hdiv
      apply Subtype.ext; show s(c i, d i) = s(c _, d _)
      rw [hfin]
  refine ⟨col, (strongOn_univ_iff G col).mp ?_⟩
  intro e₁ _ e₂ _ hconf
  rcases hes_cov e₁ with h1 | ⟨a, rfl⟩ <;> rcases hes_cov e₂ with h2 | ⟨b, rfl⟩
  · rw [hcol_out e₁ h1, hcol_out e₂ h2]; exact hc₀ e₁ h1 e₂ h2 hconf
  · rw [hcol_out e₁ h1, hcol_es b]
    have hmem := hfL b
    rw [Finset.mem_sdiff] at hmem
    intro heq
    apply hmem.2
    exact Finset.mem_image.mpr ⟨e₁, Finset.mem_filter.mpr ⟨h1, edgesConflict_symm G hconf⟩, heq⟩
  · rw [hcol_es a, hcol_out e₂ h2]
    have hmem := hfL a
    rw [Finset.mem_sdiff] at hmem
    intro heq
    apply hmem.2
    exact Finset.mem_image.mpr ⟨e₂, Finset.mem_filter.mpr ⟨h2, hconf⟩, heq.symm⟩
  · rw [hcol_es a, hcol_es b]
    exact hf_conf a b hconf

-- ============================================================================
-- Case g = 6: Shortest cycle C_6 (8 antipodal diagonal masks via certC6_ok)
-- ============================================================================

theorem color_cubic_c6 (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    {c : Fin 6 → V} (hc : IsCycle G 6 c)
    (hmin : ∀ k < 6, ¬ ∃ c' : Fin k → V, IsCycle G k c') :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  have hΔ : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  obtain ⟨d, hd_adj, hd_out, hd_set⟩ := exists_cycle_spokes G hreg (by omega) hc hmin
  rcases hc with ⟨hg3, hc_inj, hstep⟩
  have hd_inj := shortest_cycle_spokes_inj G (by omega) ⟨hg3, hc_inj, hstep⟩ hmin hd_adj hd_out
  have hcd_eq : ∀ i j : Fin 6, G.Adj (c i) (d j) → i = j := by
    intro i j hadj
    have hdjH : d j ∉ Finset.univ.image c := fun h => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out j k hk.symm
    exact hd_inj (cycle_only_out_nbr G hg3 hd_set i (d j) hadj hdjH).symm
  have hd_antipodal : ∀ i j : Fin 6, G.Adj (d i) (d j) → (j.1 + 6 - i.1) % 6 = 3 := by
    intro i j hdd
    have hdist := shortest_cycle_spoke_adj_dist G (by omega) ⟨hg3, hc_inj, hstep⟩ hmin hd_adj hd_out hdd
    have hdec : ∀ a b : Fin 6, 6 ≤ cycDist 6 a b + 3 → (b.1 + 6 - a.1) % 6 = 3 := by decide
    exact hdec i j hdist
  let H : Finset V := Finset.univ.image c
  have hH_ne : H.Nonempty := ⟨c 0, Finset.mem_image_of_mem c (Finset.mem_univ 0)⟩
  obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ H hH_ne
  let E_out : Finset G.edgeSet := edgesOutside G H
  let b0 : Bool := decide (G.Adj (d 0) (d 3))
  let b1 : Bool := decide (G.Adj (d 1) (d 4))
  let b2 : Bool := decide (G.Adj (d 2) (d 5))
  let m : Fin 8 := ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0),
    by cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> simp [hb0, hb1, hb2]⟩
  have hbit3 : ∀ (a0 a1 a2 : Bool) (k : Fin 3),
      ((((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)) / 2 ^ k.1) % 2 == 1) =
      match k.1 with | 0 => a0 | 1 => a1 | _ => a2 := by decide
  have hm_bit : ∀ s : Fin 6,
      ((m.1 / (2 ^ (s.1 % 3))) % 2 == 1) = decide (G.Adj (d s) (d ⟨(s.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩)) := by
    intro ⟨s, hs⟩
    have h := hbit3 b0 b1 b2 ⟨s % 3, Nat.mod_lt _ (by omega)⟩
    dsimp only [m] at h ⊢
    rw [h]
    interval_cases s
    · rfl
    · rfl
    · rfl
    · exact decide_eq_decide.mpr (G.adj_comm _ _)
    · exact decide_eq_decide.mpr (G.adj_comm _ _)
    · exact decide_eq_decide.mpr (G.adj_comm _ _)
  let es : Fin 12 → G.edgeSet := fun k =>
    if hk : k.1 < 6 then mkEdge G (hstep ⟨k.1, hk⟩)
    else mkEdge G (hd_adj ⟨k.1 - 6, by omega⟩)
  refine extend_by_cn_cert G hc₀ es ?_ ?_ (adjC6 m) (capsC6 m) (ordC6 m.1) (ordInvC6 m.1) (dC6 m.1) (certC6_ok m) ?_ ?_
  · intro e
    rcases cycle_edges_cover G hg3 hstep hd_adj hd_set e with hout | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl hout
    · exact Or.inr ⟨⟨i.1, by omega⟩, by simp [es, i.2]⟩
    · refine Or.inr ⟨⟨i.1 + 6, by omega⟩, ?_⟩
      have hge : ¬ (i.1 + 6 < 6) := by omega
      simp only [es, dif_neg hge]
  · intro k hk
    rw [mem_edgesOutside] at hk
    by_cases h6 : k.1 < 6
    · simp only [es, dif_pos h6] at hk
      exact hk (c ⟨k.1, h6⟩) (by simp [mkEdge]) (Finset.mem_image_of_mem c (Finset.mem_univ _))
    · simp only [es, dif_neg h6] at hk
      exact hk (c ⟨k.1 - 6, by omega⟩) (by simp [mkEdge]) (Finset.mem_image_of_mem c (Finset.mem_univ _))
  · -- Verify `EdgesConflict G (es i) (es j) → adjC6 m i j = true` via fast `decide` helpers!
    intro i j hconf
    have hne : i ≠ j := fun h => hconf.1 (congrArg es h)
    obtain ⟨_, x, hx, y, hy, hxy⟩ := hconf
    have hchord : ∀ p q : Fin 6, G.Adj (c p) (c q) → cycDist 6 p q = 1 :=
      fun p q hadj => shortest_cycle_no_chord G ⟨hg3, hc_inj, hstep⟩ hmin hadj
    have hcc : ∀ (m' : Fin 8) (i j : Fin 12), i ≠ j → (hi : i.1 < 6) → (hj : j.1 < 6) →
        (let a : Fin 6 := ⟨i.1, hi⟩; let a1 : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
         let b : Fin 6 := ⟨j.1, hj⟩; let b1 : Fin 6 := ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
         (a = b ∨ cycDist 6 a b = 1 ∨ a = b1 ∨ cycDist 6 a b1 = 1 ∨
          a1 = b ∨ cycDist 6 a1 b = 1 ∨ a1 = b1 ∨ cycDist 6 a1 b1 = 1) →
         adjC6 m' i j = true) := by decide
    have hcs : ∀ (m' : Fin 8) (i j : Fin 12), (hi : i.1 < 6) → 6 ≤ j.1 →
        (let a : Fin 6 := ⟨i.1, hi⟩; let a1 : Fin 6 := ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
         let sb : Fin 6 := ⟨j.1 - 6, by have := j.2; omega⟩
         (a = sb ∨ cycDist 6 a sb = 1 ∨ a1 = sb ∨ cycDist 6 a1 sb = 1) →
         adjC6 m' i j = true) := by decide
    have hsc : ∀ (m' : Fin 8) (i j : Fin 12), 6 ≤ i.1 → (hj : j.1 < 6) →
        (let sa : Fin 6 := ⟨i.1 - 6, by have := i.2; omega⟩
         let b : Fin 6 := ⟨j.1, hj⟩; let b1 : Fin 6 := ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
         (sa = b ∨ cycDist 6 sa b = 1 ∨ sa = b1 ∨ cycDist 6 sa b1 = 1) →
         adjC6 m' i j = true) := by decide
    have hss1 : ∀ (m' : Fin 8) (i j : Fin 12), i ≠ j → 6 ≤ i.1 → 6 ≤ j.1 →
        cycDist 6 ⟨i.1 - 6, by have := i.2; omega⟩ ⟨j.1 - 6, by have := j.2; omega⟩ = 1 → adjC6 m' i j = true := by decide
    by_cases hi : i.1 < 6 <;> by_cases hj : j.1 < 6
    · simp only [es, dif_pos hi, dif_pos hj, mem_mkEdge_iff] at hx hy
      apply hcc m i j hne hi hj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
      · exact Or.inl (hc_inj h)
      · exact Or.inr (Or.inl (hchord _ _ h))
      · exact Or.inr (Or.inr (Or.inl (hc_inj h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hchord _ _ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hc_inj h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hchord _ _ h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hc_inj h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hchord _ _ h)))))))
    · simp only [es, dif_pos hi, dif_neg hj, mem_mkEdge_iff] at hx hy
      apply hcs m i j hi (by omega)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
      · exact Or.inl (hc_inj h)
      · exact Or.inr (Or.inl (hchord _ _ h))
      · exact (hd_out _ _ h.symm).elim
      · exact Or.inl (hcd_eq _ _ h)
      · exact Or.inr (Or.inr (Or.inl (hc_inj h)))
      · exact Or.inr (Or.inr (Or.inr (hchord _ _ h)))
      · exact (hd_out _ _ h.symm).elim
      · exact Or.inr (Or.inr (Or.inl (hcd_eq _ _ h)))
    · simp only [es, dif_neg hi, dif_pos hj, mem_mkEdge_iff] at hx hy
      apply hsc m i j (by omega) hj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
      · exact Or.inl (hc_inj h)
      · exact Or.inr (Or.inl (hchord _ _ h))
      · exact Or.inr (Or.inr (Or.inl (hc_inj h)))
      · exact Or.inr (Or.inr (Or.inr (hchord _ _ h)))
      · exact (hd_out _ _ h).elim
      · exact Or.inl (hcd_eq _ _ h.symm).symm
      · exact (hd_out _ _ h).elim
      · exact Or.inr (Or.inr (Or.inl (hcd_eq _ _ h.symm).symm))
    · simp only [es, dif_neg hi, dif_neg hj, mem_mkEdge_iff] at hx hy
      let sa : Fin 6 := ⟨i.1 - 6, by omega⟩
      let sb : Fin 6 := ⟨j.1 - 6, by omega⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hc_inj h); dsimp [sa, sb] at this; omega))).elim
      · exact hss1 m i j hne (by omega) (by omega) (hchord sa sb h)
      · exact (hd_out _ _ h.symm).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hcd_eq sa sb h); dsimp [sa, sb] at this; omega))).elim
      · exact (hd_out _ _ h).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hcd_eq sb sa h.symm); dsimp [sa, sb] at this; omega))).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hd_inj h); dsimp [sa, sb] at this; omega))).elim
      · have hant := hd_antipodal sa sb h
        have hsb_eq : sb = ⟨(sa.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩ := by
          ext; dsimp [sa, sb] at hant ⊢; omega
        change G.Adj (d sa) (d sb) at h
        rw [hsb_eq] at h
        have hbit := hm_bit sa
        have htrue : ((m.1 / (2 ^ ((i.1 - 6) % 3))) % 2 == 1) = true := by
          have := hbit; dsimp only [sa] at this; rw [this]; exact decide_eq_true h
        have hne_val : (i.1 == j.1) = false := beq_false_of_ne (fun h => hne (Fin.ext h))
        have hi6 : 6 ≤ i.1 := by omega
        have hj6 : 6 ≤ j.1 := by omega
        unfold adjC6
        have hdiff3 : (j.1 - 6 + 6 - (i.1 - 6)) % 6 = 3 := hant
        simp [hne_val, hi, hj, hi6, hj6, hdiff3, htrue]
        right; omega
  · -- Verify forbidden-colour bound `card + capsC6 m i < 10`
    intro i
    by_cases hi : i.1 < 6
    · have hes : es i = mkEdge G (hstep ⟨i.1, hi⟩) := by simp [es, hi]
      have hcap : capsC6 m i = 5 := by simp [capsC6, hi]
      rw [hes, hcap]
      have hle4 := cycle_edge_out_conflicts_le_four G hΔ hg3 hstep hd_adj hd_out hd_set ⟨i.1, hi⟩
      dsimp only [H]; omega
    · let s : Fin 6 := ⟨i.1 - 6, by omega⟩
      have hes : es i = mkEdge G (hd_adj s) := by simp [es, hi, s]
      have hcap : capsC6 m i = 3 + if G.Adj (d s) (d ⟨(s.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩) then 1 else 0 := by
        unfold capsC6
        simp only [hi, ↓reduceIte]
        have hbit := hm_bit s
        dsimp only [s] at hbit ⊢
        rw [hbit]
        by_cases h : G.Adj (d ⟨i.1 - 6, by omega⟩) (d ⟨((i.1 - 6) + 3) % 6, Nat.mod_lt _ (by omega)⟩) <;> simp [h]
      rw [hes, hcap]
      have hcsH : c s ∈ H := Finset.mem_image_of_mem c (Finset.mem_univ s)
      have hdsH : d s ∉ H := fun h => by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out s k hk.symm
      have hle6 := card_out_conflicts_spoke_le G hΔ hcsH hdsH (hd_adj s) (cycle_only_out_nbr G hg3 hd_set s)
      by_cases hdiag : G.Adj (d s) (d ⟨(s.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩)
      · rw [if_pos hdiag]
        have hmem_f : d ⟨(s.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩ ∈
            (G.neighborFinset (d s) \ H).filter (fun w => ∃ h ∈ H, G.Adj w h) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hdiag, fun h => by
              obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out _ k hk.symm⟩,
            ⟨c ⟨(s.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩, Finset.mem_image_of_mem c (Finset.mem_univ _),
             (hd_adj _).symm⟩⟩
        have hpos : 1 ≤ ((G.neighborFinset (d s) \ H).filter (fun w => ∃ h ∈ H, G.Adj w h)).card :=
          Finset.card_pos.mpr ⟨_, hmem_f⟩
        omega
      · rw [if_neg hdiag]; omega

-- ============================================================================
-- Case g = 5: Shortest cycle C_5 (32 diagonal masks via certC5_ok)
-- ============================================================================

theorem color_cubic_c5 (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    {c : Fin 5 → V} (hc : IsCycle G 5 c)
    (hmin : ∀ k < 5, ¬ ∃ c' : Fin k → V, IsCycle G k c') :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  have hΔ : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  obtain ⟨d, hd_adj, hd_out, hd_set⟩ := exists_cycle_spokes G hreg (by omega) hc hmin
  rcases hc with ⟨hg3, hc_inj, hstep⟩
  have hd_inj := shortest_cycle_spokes_inj G (by omega) ⟨hg3, hc_inj, hstep⟩ hmin hd_adj hd_out
  have hcd_eq : ∀ i j : Fin 5, G.Adj (c i) (d j) → i = j := by
    intro i j hadj
    have hdjH : d j ∉ Finset.univ.image c := fun h => by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out j k hk.symm
    exact hd_inj (cycle_only_out_nbr G hg3 hd_set i (d j) hadj hdjH).symm
  have hd_diag : ∀ i j : Fin 5, G.Adj (d i) (d j) → cycDist 5 i j = 2 := by
    intro i j hdd
    have hdist := shortest_cycle_spoke_adj_dist G (by omega) ⟨hg3, hc_inj, hstep⟩ hmin hd_adj hd_out hdd
    have hdec : ∀ a b : Fin 5, 5 ≤ cycDist 5 a b + 3 → cycDist 5 a b = 2 := by decide
    exact hdec i j hdist
  let H : Finset V := Finset.univ.image c
  have hH_ne : H.Nonempty := ⟨c 0, Finset.mem_image_of_mem c (Finset.mem_univ 0)⟩
  obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ H hH_ne
  let E_out : Finset G.edgeSet := edgesOutside G H
  let b0 : Bool := decide (G.Adj (d 0) (d 2))
  let b1 : Bool := decide (G.Adj (d 1) (d 3))
  let b2 : Bool := decide (G.Adj (d 2) (d 4))
  let b3 : Bool := decide (G.Adj (d 3) (d 0))
  let b4 : Bool := decide (G.Adj (d 4) (d 1))
  let m : Fin 32 := ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0),
    by cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;> cases hb4 : b4 <;>
       simp [hb0, hb1, hb2, hb3, hb4]⟩
  have hbit5 : ∀ (a0 a1 a2 a3 a4 : Bool) (k : Fin 5),
      bitOn ((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
             (if a3 then 8 else 0) + (if a4 then 16 else 0)) k.1 =
      match k.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | _ => a4 := by decide
  have hdiag_iff : ∀ a b : Fin 5,
      diagC5 m a.1 b.1 = true ↔ G.Adj (d a) (d b) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hnd : ∀ i j : Fin 5, cycDist 5 i j ≠ 2 → ¬ G.Adj (d i) (d j) :=
      fun i j hne hadj => hne (hd_diag i j hadj)
    have hsym : ∀ i j : Fin 5, G.Adj (d i) (d j) ↔ G.Adj (d j) (d i) := fun _ _ => G.adj_comm _ _
    have h0 : bitOn m.1 0 = b0 := hbit5 b0 b1 b2 b3 b4 0
    have h1 : bitOn m.1 1 = b1 := hbit5 b0 b1 b2 b3 b4 1
    have h2 : bitOn m.1 2 = b2 := hbit5 b0 b1 b2 b3 b4 2
    have h3 : bitOn m.1 3 = b3 := hbit5 b0 b1 b2 b3 b4 3
    have h4 : bitOn m.1 4 = b4 := hbit5 b0 b1 b2 b3 b4 4
    unfold diagC5
    interval_cases a <;> interval_cases b <;>
      simp [h0, h1, h2, h3, h4, b0, b1, b2, b3, b4] <;>
      first | exact G.adj_comm _ _ | exact hnd _ _ (by decide)
  let es : Fin 10 → G.edgeSet := fun k =>
    if hk : k.1 < 5 then mkEdge G (hstep ⟨k.1, hk⟩)
    else mkEdge G (hd_adj ⟨k.1 - 5, by omega⟩)
  refine extend_by_cn_cert G hc₀ es ?_ ?_ (adjC5 m) (capsC5 m) (ordC5 m.1) (ordInvC5 m.1) (dC5 m.1) (certC5_ok m) ?_ ?_
  · intro e
    rcases cycle_edges_cover G hg3 hstep hd_adj hd_set e with hout | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl hout
    · exact Or.inr ⟨⟨i.1, by omega⟩, by simp [es, i.2]⟩
    · refine Or.inr ⟨⟨i.1 + 5, by omega⟩, ?_⟩
      have hge : ¬ (i.1 + 5 < 5) := by omega
      simp only [es, dif_neg hge]
  · intro k hk
    rw [mem_edgesOutside] at hk
    by_cases h5 : k.1 < 5
    · simp only [es, dif_pos h5] at hk
      exact hk (c ⟨k.1, h5⟩) (by simp [mkEdge]) (Finset.mem_image_of_mem c (Finset.mem_univ _))
    · simp only [es, dif_neg h5] at hk
      exact hk (c ⟨k.1 - 5, by omega⟩) (by simp [mkEdge]) (Finset.mem_image_of_mem c (Finset.mem_univ _))
  · intro i j hconf
    have hne : i ≠ j := fun h => hconf.1 (congrArg es h)
    obtain ⟨_, x, hx, y, hy, hxy⟩ := hconf
    have hchord : ∀ p q : Fin 5, G.Adj (c p) (c q) → cycDist 5 p q = 1 :=
      fun p q hadj => shortest_cycle_no_chord G ⟨hg3, hc_inj, hstep⟩ hmin hadj
    have hcs : ∀ (m' : Fin 32) (i j : Fin 10), (hi : i.1 < 5) → 5 ≤ j.1 →
        (let a : Fin 5 := ⟨i.1, hi⟩; let a1 : Fin 5 := ⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
         let sb : Fin 5 := ⟨j.1 - 5, by have := j.2; omega⟩
         (a = sb ∨ cycDist 5 a sb = 1 ∨ a1 = sb ∨ cycDist 5 a1 sb = 1) →
         adjC5 m' i j = true) := by decide
    have hsc : ∀ (m' : Fin 32) (i j : Fin 10), 5 ≤ i.1 → (hj : j.1 < 5) →
        (let sa : Fin 5 := ⟨i.1 - 5, by have := i.2; omega⟩
         let b : Fin 5 := ⟨j.1, hj⟩; let b1 : Fin 5 := ⟨(j.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
         (sa = b ∨ cycDist 5 sa b = 1 ∨ sa = b1 ∨ cycDist 5 sa b1 = 1) →
         adjC5 m' i j = true) := by decide
    have hss1 : ∀ (m' : Fin 32) (i j : Fin 10), i ≠ j → 5 ≤ i.1 → 5 ≤ j.1 →
        cycDist 5 ⟨i.1 - 5, by have := i.2; omega⟩ ⟨j.1 - 5, by have := j.2; omega⟩ = 1 → adjC5 m' i j = true := by decide
    by_cases hi : i.1 < 5 <;> by_cases hj : j.1 < 5
    · have hne_val : (i == j) = false := beq_false_of_ne hne
      simp [adjC5, hne_val, hi, hj]
    · simp only [es, dif_pos hi, dif_neg hj, mem_mkEdge_iff] at hx hy
      apply hcs m i j hi (by omega)
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
      · exact Or.inl (hc_inj h)
      · exact Or.inr (Or.inl (hchord _ _ h))
      · exact (hd_out _ _ h.symm).elim
      · exact Or.inl (hcd_eq _ _ h)
      · exact Or.inr (Or.inr (Or.inl (hc_inj h)))
      · exact Or.inr (Or.inr (Or.inr (hchord _ _ h)))
      · exact (hd_out _ _ h.symm).elim
      · exact Or.inr (Or.inr (Or.inl (hcd_eq _ _ h)))
    · simp only [es, dif_neg hi, dif_pos hj, mem_mkEdge_iff] at hx hy
      apply hsc m i j (by omega) hj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
      · exact Or.inl (hc_inj h)
      · exact Or.inr (Or.inl (hchord _ _ h))
      · exact Or.inr (Or.inr (Or.inl (hc_inj h)))
      · exact Or.inr (Or.inr (Or.inr (hchord _ _ h)))
      · exact (hd_out _ _ h).elim
      · exact Or.inl (hcd_eq _ _ h.symm).symm
      · exact (hd_out _ _ h).elim
      · exact Or.inr (Or.inr (Or.inl (hcd_eq _ _ h.symm).symm))
    · simp only [es, dif_neg hi, dif_neg hj, mem_mkEdge_iff] at hx hy
      let sa : Fin 5 := ⟨i.1 - 5, by omega⟩
      let sb : Fin 5 := ⟨j.1 - 5, by omega⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hc_inj h); dsimp [sa, sb] at this; omega))).elim
      · exact hss1 m i j hne (by omega) (by omega) (hchord sa sb h)
      · exact (hd_out _ _ h.symm).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hcd_eq sa sb h); dsimp [sa, sb] at this; omega))).elim
      · exact (hd_out _ _ h).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hcd_eq sb sa h.symm); dsimp [sa, sb] at this; omega))).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hd_inj h); dsimp [sa, sb] at this; omega))).elim
      · have hd := (hdiag_iff sa sb).mpr h
        have hne_val : (i == j) = false := beq_false_of_ne hne
        simp [adjC5, hne_val, hi, hj, sa, sb, hd]
  · intro i
    by_cases hi : i.1 < 5
    · have hes : es i = mkEdge G (hstep ⟨i.1, hi⟩) := by simp [es, hi]
      have hcap : capsC5 m i = 5 := by simp [capsC5, hi]
      rw [hes, hcap]
      have hle4 := cycle_edge_out_conflicts_le_four G hΔ hg3 hstep hd_adj hd_out hd_set ⟨i.1, hi⟩
      dsimp only [H]; omega
    · let s : Fin 5 := ⟨i.1 - 5, by omega⟩
      have hes : es i = mkEdge G (hd_adj s) := by simp [es, hi, s]
      have hcap : capsC5 m i = 3 + degDiagC5 m s.1 := by simp [capsC5, hi, s]
      rw [hes, hcap]
      have hcsH : c s ∈ H := Finset.mem_image_of_mem c (Finset.mem_univ s)
      have hdsH : d s ∉ H := fun h => by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out s k hk.symm
      have hle6 := card_out_conflicts_spoke_le G hΔ hcsH hdsH (hd_adj s) (cycle_only_out_nbr G hg3 hd_set s)
      -- Injection from `{b ∈ range 5 | diagC5 m s.1 b = true}` into `(N(d s) \ H).filter (∃ h ∈ H, ...)`
      have hdeg_le : degDiagC5 m s.1 ≤
          ((G.neighborFinset (d s) \ H).filter (fun w => ∃ h ∈ H, G.Adj w h)).card := by
        unfold degDiagC5
        have hnd : ((List.range 5).filter fun b => diagC5 m s.1 b).Nodup :=
          List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_le_card_of_injOn (fun b => if hb : b < 5 then d ⟨b, hb⟩ else d 0) ?_ ?_
        · intro b hb
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hb
          dsimp only; rw [dif_pos hb.1]
          have hadj : G.Adj (d s) (d ⟨b, hb.1⟩) := (hdiag_iff s ⟨b, hb.1⟩).mp hb.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, fun h => by
              obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out _ k hk.symm⟩,
            ⟨c ⟨b, hb.1⟩, Finset.mem_image_of_mem c (Finset.mem_univ _), (hd_adj _).symm⟩⟩
        · intro b1 hb1 b2 hb2 heq
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range] at hb1 hb2
          dsimp only at heq; rw [dif_pos hb1.1, dif_pos hb2.1] at heq
          exact congrArg Fin.val (hd_inj heq)
      omega

end CycleCases567

-- ============================================================================
-- Section 6B: Case g = 4 (triangle-free cubic graph containing a 4-cycle)
-- ============================================================================

section CaseC4

open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Helper: inserting one element into a finset increases any filtered cardinality by at most 1. -/
private lemma card_filter_insert_le {α : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (a : α) (s : Finset α) :
    ((insert a s).filter p).card ≤ (s.filter p).card + 1 := by
  have hsub : (insert a s).filter p ⊆ insert a (s.filter p) := by
    intro x hx
    obtain ⟨hxm, hxp⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_insert.mp hxm with rfl | hxs
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxs, hxp⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Helper: if `w ∉ H` has 2 distinct neighbours `h₁, h₂ ∈ H`, then `w` has at most `1` incident
edge in `edgesOutside G H`. -/
private lemma card_incEdges_inter_outside_le_one (hΔ : ∀ v, G.degree v ≤ 3) {H : Finset V}
    {w h₁ h₂ : V} (hw : w ∉ H) (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (hne : h₁ ≠ h₂)
    (ha₁ : G.Adj w h₁) (ha₂ : G.Adj w h₂) :
    (incEdges G w ∩ edgesOutside G H).card ≤ 1 := by
  rw [card_incEdges_inter_outside G hw]
  have hsub : G.neighborFinset w \ H ⊆ ((G.neighborFinset w).erase h₁).erase h₂ := by
    intro z hz
    obtain ⟨hzw, hzH⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_erase.mpr ⟨fun h => hzH (h ▸ hh₂),
      Finset.mem_erase.mpr ⟨fun h => hzH (h ▸ hh₁), hzw⟩⟩
  have hm1 : h₁ ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w h₁).mpr ha₁
  have hm2 : h₂ ∈ (G.neighborFinset w).erase h₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, (SimpleGraph.mem_neighborFinset G w h₂).mpr ha₂⟩
  calc (G.neighborFinset w \ H).card
      ≤ (((G.neighborFinset w).erase h₁).erase h₂).card := Finset.card_le_card hsub
    _ = G.degree w - 2 := by
        rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
          SimpleGraph.card_neighborFinset_eq_degree]; omega
    _ ≤ 1 := by have := hΔ w; omega

/-- Helper: if `x ∈ H`, `y ∉ H`, `G.Adj x y`, `y` is the ONLY outside neighbour of `x`, AND `y` has
another neighbour `h₂ ∈ H` (`h₂ ≠ x`), then `s(x, y)` conflicts with at most `3` edges in
`edgesOutside G H`. -/
private lemma card_out_conflicts_double_spoke_le (hΔ : ∀ v, G.degree v ≤ 3) {H : Finset V}
    {x h₂ y : V} (hx : x ∈ H) (hh₂ : h₂ ∈ H) (hy : y ∉ H) (hne : x ≠ h₂)
    (hxy : G.Adj x y) (hh₂y : G.Adj h₂ y)
    (hx_only : ∀ z, G.Adj x z → z ∉ H → z = y) :
    ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hxy) f)).card ≤ 3 := by
  let Ny : Finset V := G.neighborFinset y \ H
  let S : Finset G.edgeSet :=
    (incEdges G y ∩ edgesOutside G H) ∪
    Ny.biUnion (fun w =>
      if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅)
  have hsub : (edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hxy) f) ⊆ S := by
    intro f hf
    obtain ⟨hf_out, hconf⟩ := Finset.mem_filter.mp hf
    obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hxy hconf
    have hzH : z ∉ H := (mem_edgesOutside G).mp hf_out z ((mem_incEdges G).mp hfz)
    rcases hz with rfl | rfl | hxz | hyz
    · exact (hzH hx).elim
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hfz, hf_out⟩)
    · have hzy : z = y := hx_only z hxz hzH
      subst hzy; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hfz, hf_out⟩)
    · by_cases hfeq : f = mkEdge G hyz
      · subst hfeq
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨(mem_incEdges G).mpr (by simp [mkEdge]), hf_out⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,
          Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G y z).mpr hyz, hzH⟩, ?_⟩)
        rw [dif_pos hyz]
        exact Finset.mem_erase.mpr ⟨hfeq, Finset.mem_inter.mpr ⟨hfz, hf_out⟩⟩
  have h1 : (incEdges G y ∩ edgesOutside G H).card = Ny.card := card_incEdges_inter_outside G hy
  have hNy1 : Ny.card ≤ 1 := by
    rw [← h1]; exact card_incEdges_inter_outside_le_one G hΔ hy hx hh₂ hne hxy.symm hh₂y.symm
  have hbi : (Ny.biUnion (fun w =>
      if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅)).card ≤ 2 * Ny.card := by
    calc (Ny.biUnion _).card
        ≤ ∑ w ∈ Ny, (if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ Ny, 2 := by
          refine Finset.sum_le_sum fun w hw => ?_
          obtain ⟨hyw_m, hwH⟩ := Finset.mem_sdiff.mp hw
          have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp hyw_m
          rw [dif_pos hyw]
          have hmem_e : mkEdge G hyw ∈ incEdges G w ∩ edgesOutside G H :=
            Finset.mem_inter.mpr ⟨(mem_incEdges G).mpr (by simp [mkEdge]),
              (mem_edgesOutside G).mpr (fun z hz => by rw [mem_mkEdge_iff] at hz; rcases hz with rfl | rfl <;> assumption)⟩
          rw [Finset.card_erase_of_mem hmem_e]
          have hle3 : (incEdges G w ∩ edgesOutside G H).card ≤ 3 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (by rw [card_incEdges]; exact hΔ w)
          omega
      _ = 2 * Ny.card := by simp [mul_comm]
  have hle := Finset.card_le_card hsub
  have hun := Finset.card_union_le (incEdges G y ∩ edgesOutside G H)
    (Ny.biUnion (fun w =>
      if hyw : G.Adj y w then (incEdges G w ∩ edgesOutside G H).erase (mkEdge G hyw) else ∅))
  dsimp only [S] at hle
  omega

/-- Helper: greedily extend a partial colouring `hc₀` on `E_out` along a list `es : List G.edgeSet`
when at step `k`, `(E_out.filter (EdgesConflict G es[k])).card + k < 10`, and `E_out ∪ es = univ`. -/
private lemma extend_list_greedy {E_out : Finset G.edgeSet} {c₀ : G.edgeSet → Fin 10}
    (hc₀ : StrongOn G E_out c₀) (es : List G.edgeSet)
    (hcov : ∀ e : G.edgeSet, e ∈ E_out ∨ e ∈ es)
    (hbd : ∀ (k : ℕ) (hk : k < es.length),
      (E_out.filter (fun f => EdgesConflict G (es[k]'hk) f)).card + k < 10) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  have haux : ∀ (l : List G.edgeSet) (E : Finset G.edgeSet) (c : G.edgeSet → Fin 10),
      StrongOn G E c →
      (∀ (k : ℕ) (hk : k < l.length),
        (E.filter (fun f => EdgesConflict G (l[k]'hk) f)).card + k < 10) →
      ∃ c' : G.edgeSet → Fin 10, StrongOn G (E ∪ l.toFinset) c' := by
    intro l
    induction l with
    | nil => intro E c hc _; exact ⟨c, by simpa using hc⟩
    | cons e rest ih =>
      intro E c hc hb
      have h0 : (E.filter (fun f => EdgesConflict G e f)).card < 10 := by
        have := hb 0 (by simp); simpa using this
      obtain ⟨c₁, hc₁, _⟩ := extend_one G hc e h0
      have hb' : ∀ (k : ℕ) (hk : k < rest.length),
          ((insert e E).filter (fun f => EdgesConflict G (rest[k]'hk) f)).card + k < 10 := by
        intro k hk
        have h1 := card_filter_insert_le (fun f => EdgesConflict G (rest[k]'hk) f) e E
        have h2 := hb (k + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at h2
        omega
      obtain ⟨c₂, hc₂⟩ := ih (insert e E) c₁ hc₁ hb'
      refine ⟨c₂, ?_⟩
      have heq : E ∪ (e :: rest).toFinset = insert e E ∪ rest.toFinset := by
        ext x; simp [or_left_comm, or_comm]
      rw [heq]; exact hc₂
  obtain ⟨c', hc'⟩ := haux es E_out c₀ hc₀ hbd
  have huniv : E_out ∪ es.toFinset = Finset.univ := by
    ext e; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true]; exact hcov e
  rw [huniv] at hc'
  exact ⟨c', (strongOn_univ_iff G c').mp hc'⟩

/-- Helper: if `|G.edgeSet| ≤ 10`, any injection `G.edgeSet ↪ Fin 10` is a strong edge colouring. -/
private lemma color_of_card_edges_le_ten (hcard : Fintype.card G.edgeSet ≤ 10) :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  let e : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) := Fintype.equivFin G.edgeSet
  let col : G.edgeSet → Fin 10 := fun x => ⟨(e x).1, lt_of_lt_of_le (e x).2 hcard⟩
  refine ⟨col, (strongOn_univ_iff G col).mp fun e₁ _ e₂ _ hconf hcol => ?_⟩
  have hval : (e e₁).1 = (e e₂).1 := congrArg (Fin.val : Fin 10 → ℕ) hcol
  exact hconf.1 (e.injective (Fin.ext hval))

/-- Helper: internal edge `s(x, y)` (`x, y ∈ H`) has `0` conflicts in `E_out` if `N(x) ⊆ H` and `N(y) ⊆ H`. -/
private lemma card_out_conflicts_internal_zero {H : Finset V} {x y : V}
    (hx : x ∈ H) (hy : y ∈ H) (hxy : G.Adj x y)
    (hxH : ∀ z, G.Adj x z → z ∈ H) (hyH : ∀ z, G.Adj y z → z ∈ H) :
    ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hxy) f)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf hconf
  have hmem := out_conflicts_internal_subset G hx hy hxy (Finset.mem_filter.mpr ⟨hf, hconf⟩)
  obtain ⟨w, hw, _⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨hwU, hwH⟩ := Finset.mem_sdiff.mp hw
  rcases Finset.mem_union.mp hwU with h1 | h2
  · exact hwH (hxH w ((SimpleGraph.mem_neighborFinset G x w).mp h1))
  · exact hwH (hyH w ((SimpleGraph.mem_neighborFinset G y w).mp h2))

/-- Helper: internal edge `s(x, y)` (`x, y ∈ H`) with `(N(x) ∪ N(y)) \ H ⊆ {w}` has conflicts in
`E_out` bounded by `(incEdges G w ∩ edgesOutside G H).card`. -/
private lemma card_out_conflicts_internal_one_nbr {H : Finset V} {x y w : V}
    (hx : x ∈ H) (hy : y ∈ H) (hxy : G.Adj x y)
    (honly : ∀ z, (G.Adj x z ∨ G.Adj y z) → z ∉ H → z = w) :
    ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hxy) f)).card ≤
      (incEdges G w ∩ edgesOutside G H).card := by
  refine Finset.card_le_card fun f hf => ?_
  have hmem := out_conflicts_internal_subset G hx hy hxy hf
  obtain ⟨z, hz, hfz⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨hzU, hzH⟩ := Finset.mem_sdiff.mp hz
  have hzw : z = w := honly z (by
    rcases Finset.mem_union.mp hzU with h1 | h2
    · exact Or.inl ((SimpleGraph.mem_neighborFinset G x z).mp h1)
    · exact Or.inr ((SimpleGraph.mem_neighborFinset G y z).mp h2)) hzH
  rwa [hzw] at hfz

/-- Subcase 4A: `a' = c' ∧ b' = d'` (`K_{3,3}` or `K_{3,3} - e` with two boundary spokes). -/
lemma color_cubic_4A (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    {a b c d a' b' : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (haa' : G.Adj a a') (hca' : G.Adj c a') (hbb' : G.Adj b b') (hdb' : G.Adj d b')
    (haN : G.neighborFinset a = {b, d, a'}) (hbN : G.neighborFinset b = {c, a, b'})
    (hcN : G.neighborFinset c = {d, b, a'}) (hdN : G.neighborFinset d = {a, c, b'})
    (hac : a ≠ c) (hbd : b ≠ d) (ha'b' : a' ≠ b')
    (ha'_out : a' ∉ ({a, b, c, d} : Finset V)) (hb'_out : b' ∉ ({a, b, c, d} : Finset V)) :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  have hΔ : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  let H : Finset V := {a, b, c, d, a', b'}
  have haH : a ∈ H := by simp [H]
  have hbH : b ∈ H := by simp [H]
  have hcH : c ∈ H := by simp [H]
  have hdH : d ∈ H := by simp [H]
  have ha'H : a' ∈ H := by simp [H]
  have hb'H : b' ∈ H := by simp [H]
  have hNa : ∀ z, G.Adj a z → z ∈ H := fun z hz => by
    have hm : z ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a z).mpr hz
    rw [haN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [H]
  have hNb : ∀ z, G.Adj b z → z ∈ H := fun z hz => by
    have hm : z ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b z).mpr hz
    rw [hbN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [H]
  have hNc : ∀ z, G.Adj c z → z ∈ H := fun z hz => by
    have hm : z ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c z).mpr hz
    rw [hcN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [H]
  have hNd : ∀ z, G.Adj d z → z ∈ H := fun z hz => by
    have hm : z ∈ G.neighborFinset d := (SimpleGraph.mem_neighborFinset G d z).mpr hz
    rw [hdN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [H]
  obtain ⟨u, ha'u, hua, huc, ha'N⟩ := exists_third_nbr G (hreg a') haa'.symm hca'.symm hac
  obtain ⟨w, hb'w, hwb, hwd, hb'N⟩ := exists_third_nbr G (hreg b') hbb'.symm hdb'.symm hbd
  by_cases ha'b'_adj : G.Adj a' b'
  · -- `K_{3,3}`: `H` is closed under `G.Adj`, so `G.edgeSet` has ≤ 9 edges!
    have hclosed : ∀ x ∈ H, ∀ y, G.Adj x y → y ∈ H := by
      intro x hx y hxy
      have hm_b' : b' ∈ G.neighborFinset a' := (SimpleGraph.mem_neighborFinset G a' b').mpr ha'b'_adj
      rw [ha'N] at hm_b'
      have hu_eq : u = b' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_b'
        rcases hm_b' with h1 | h2 | h3
        · exact (hb'_out (by rw [h1]; simp)).elim
        · exact (hb'_out (by rw [h2]; simp)).elim
        · exact h3.symm
      have hm_a' : a' ∈ G.neighborFinset b' := (SimpleGraph.mem_neighborFinset G b' a').mpr ha'b'_adj.symm
      rw [hb'N] at hm_a'
      have hw_eq : w = a' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm_a'
        rcases hm_a' with h1 | h2 | h3
        · exact (ha'_out (by rw [h1]; simp)).elim
        · exact (ha'_out (by rw [h2]; simp)).elim
        · exact h3.symm
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx | hx | hx <;> rw [hx] at hxy
      · exact hNa y hxy
      · exact hNb y hxy
      · exact hNc y hxy
      · exact hNd y hxy
      · have hm : y ∈ G.neighborFinset a' := (SimpleGraph.mem_neighborFinset G a' y).mpr hxy
        rw [ha'N, hu_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [H]
      · have hm : y ∈ G.neighborFinset b' := (SimpleGraph.mem_neighborFinset G b' y).mpr hxy
        rw [hb'N, hw_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [H]
    have hV_sub : ∀ v : V, v ∈ H := by
      intro v
      by_contra hv
      obtain ⟨y, hy, x, hx, hyx⟩ := exists_adj_leaving G hconn ⟨a, haH⟩ (fun h => hv (h ▸ Finset.mem_univ v))
      exact hy (hclosed x hx y hyx.symm)
    have hE_card : Fintype.card G.edgeSet ≤ 10 := by
      let S9 : Finset G.edgeSet :=
        {mkEdge G hab, mkEdge G hbc, mkEdge G hcd, mkEdge G hda,
         mkEdge G haa', mkEdge G hca', mkEdge G hbb', mkEdge G hdb', mkEdge G ha'b'_adj}
      have hsub : (Finset.univ : Finset G.edgeSet) ⊆ S9 := by
        intro e _
        rcases e with ⟨e_val, he_mem⟩
        induction e_val using Sym2.ind with
        | _ x y =>
        have hadj : G.Adj x y := he_mem
        have he_mk : (⟨s(x, y), he_mem⟩ : G.edgeSet) = mkEdge G hadj := rfl
        have hxH := hV_sub x
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hxH
        rcases hxH with hx | hx | hx | hx | hx | hx
        · subst hx
          have hm : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
          rw [haN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [he_mk]; simp [S9]
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; left; exact Subtype.ext Sym2.eq_swap
          · rw [he_mk]; simp [S9]
        · subst hx
          have hm : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
          rw [hbN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [he_mk]; simp [S9]
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            left; exact Subtype.ext Sym2.eq_swap
          · rw [he_mk]; simp [S9]
        · subst hx
          have hm : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
          rw [hcN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [he_mk]; simp [S9]
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            right; left; exact Subtype.ext Sym2.eq_swap
          · rw [he_mk]; simp [S9]
        · subst hx
          have hm : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
          rw [hdN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [he_mk]; simp [S9]
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            right; right; left; exact Subtype.ext Sym2.eq_swap
          · rw [he_mk]; simp [S9]
        · subst hx
          have hm_b' : b' ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x b').mpr ha'b'_adj
          rw [ha'N] at hm_b'
          have hu_eq : u = b' := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm_b'
            rcases hm_b' with h1 | h2 | h3
            · exact (hb'_out (by rw [h1]; simp)).elim
            · exact (hb'_out (by rw [h2]; simp)).elim
            · exact h3.symm
          have hm : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
          rw [ha'N, hu_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; right; left; exact Subtype.ext Sym2.eq_swap
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; right; right; left; exact Subtype.ext Sym2.eq_swap
          · rw [he_mk]; simp [S9]
        · subst hx
          have hm_a' : a' ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x a').mpr ha'b'_adj.symm
          rw [hb'N] at hm_a'
          have hw_eq : w = a' := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm_a'
            rcases hm_a' with h1 | h2 | h3
            · exact (ha'_out (by rw [h1]; simp)).elim
            · exact (ha'_out (by rw [h2]; simp)).elim
            · exact h3.symm
          have hm : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hadj
          rw [hb'N, hw_eq] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; right; right; right; left; exact Subtype.ext Sym2.eq_swap
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; right; right; right; right; left; exact Subtype.ext Sym2.eq_swap
          · rw [he_mk]; simp only [S9, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; right; right; right; right; right; exact Subtype.ext Sym2.eq_swap
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ] at hle
      have hins : ∀ (z : G.edgeSet) (s : Finset G.edgeSet) (n : ℕ), s.card ≤ n → (insert z s).card ≤ n + 1 :=
        fun z s n h => (Finset.card_insert_le z s).trans (by omega)
      have hs9 : S9.card ≤ 9 := by
        dsimp only [S9]
        exact hins _ _ 8 (hins _ _ 7 (hins _ _ 6 (hins _ _ 5 (hins _ _ 4
          (hins _ _ 3 (hins _ _ 2 (hins _ _ 1 (by simp))))))))
      omega
    exact color_of_card_edges_le_ten G hE_card
  · -- `¬ G.Adj a' b'`: `u ∉ H` and `w ∉ H`; greedy extension of the 10 edges!
    have huH : u ∉ H := by
      intro hu; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu | hu | hu
      · exact hua hu
      · have hm : a' ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b a').mpr (hu ▸ ha'u).symm
        rw [hbN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact ha'_out (by rw [h1]; simp)
        · exact ha'_out (by rw [h2]; simp)
        · exact ha'b' h3
      · exact huc hu
      · have hm : a' ∈ G.neighborFinset d := (SimpleGraph.mem_neighborFinset G d a').mpr (hu ▸ ha'u).symm
        rw [hdN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact ha'_out (by rw [h1]; simp)
        · exact ha'_out (by rw [h2]; simp)
        · exact ha'b' h3
      · exact ha'u.ne hu.symm
      · exact ha'b'_adj (hu ▸ ha'u)
    have hwH : w ∉ H := by
      intro hw; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw | hw | hw | hw | hw
      · have hm : b' ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a b').mpr (hw ▸ hb'w).symm
        rw [haN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact hb'_out (by rw [h1]; simp)
        · exact hb'_out (by rw [h2]; simp)
        · exact ha'b' h3.symm
      · exact hwb hw
      · have hm : b' ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c b').mpr (hw ▸ hb'w).symm
        rw [hcN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact hb'_out (by rw [h1]; simp)
        · exact hb'_out (by rw [h2]; simp)
        · exact ha'b' h3.symm
      · exact hwd hw
      · exact ha'b'_adj (hw ▸ hb'w).symm
      · exact hb'w.ne hw.symm
    have ha'_only : ∀ z, G.Adj a' z → z ∉ H → z = u := fun z hz hzH => by
      have hm : z ∈ G.neighborFinset a' := (SimpleGraph.mem_neighborFinset G a' z).mpr hz
      rw [ha'N] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (hzH haH).elim
      · exact (hzH hcH).elim
      · rfl
    have hb'_only : ∀ z, G.Adj b' z → z ∉ H → z = w := fun z hz hzH => by
      have hm : z ∈ G.neighborFinset b' := (SimpleGraph.mem_neighborFinset G b' z).mpr hz
      rw [hb'N] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact (hzH hbH).elim
      · exact (hzH hdH).elim
      · rfl
    obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ H ⟨a, haH⟩
    let es : List G.edgeSet :=
      [mkEdge G ha'u, mkEdge G hb'w, mkEdge G haa', mkEdge G hca',
       mkEdge G hbb', mkEdge G hdb', mkEdge G hab, mkEdge G hbc, mkEdge G hcd, mkEdge G hda]
    refine extend_list_greedy G hc₀ es ?_ ?_
    · intro e
      by_cases hout : e ∈ edgesOutside G H
      · exact Or.inl hout
      · right; rw [mem_edgesOutside] at hout; push_neg at hout
        obtain ⟨x, hx_in, hxH⟩ := hout
        obtain ⟨y, hxy, heq⟩ := exists_adj_of_mem_edge G hx_in
        have hswap : ∀ {p q : V} (hpq : G.Adj p q), mkEdge G hpq.symm = mkEdge G hpq :=
          fun _ => Subtype.ext Sym2.eq_swap
        simp only [H, Finset.mem_insert, Finset.mem_singleton] at hxH
        rcases hxH with hx | hx | hx | hx | hx | hx <;> subst x
        · have hm : y ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a y).mpr hxy
          rw [haN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [es, Subtype.ext_iff, mkEdge, Sym2.eq_iff]
        · have hm : y ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b y).mpr hxy
          rw [hbN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [es, Subtype.ext_iff, mkEdge, Sym2.eq_iff]
        · have hm : y ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c y).mpr hxy
          rw [hcN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [es, Subtype.ext_iff, mkEdge, Sym2.eq_iff]
        · have hm : y ∈ G.neighborFinset d := (SimpleGraph.mem_neighborFinset G d y).mpr hxy
          rw [hdN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [es, Subtype.ext_iff, mkEdge, Sym2.eq_iff]
        · have hm : y ∈ G.neighborFinset a' := (SimpleGraph.mem_neighborFinset G a' y).mpr hxy
          rw [ha'N] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [es, Subtype.ext_iff, mkEdge, Sym2.eq_iff]
        · have hm : y ∈ G.neighborFinset b' := (SimpleGraph.mem_neighborFinset G b' y).mpr hxy
          rw [hb'N] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [es, Subtype.ext_iff, mkEdge, Sym2.eq_iff]
    · intro k hk
      have hk10 : k < 10 := by simpa [es] using hk
      have hu2 := card_incEdges_inter_outside_le_two G hΔ huH ha'H ha'u.symm
      have hw2 := card_incEdges_inter_outside_le_two G hΔ hwH hb'H hb'w.symm
      interval_cases k <;> simp only [es, List.getElem_cons_zero, List.getElem_cons_succ]
      · have := card_out_conflicts_spoke_le G hΔ ha'H huH ha'u ha'_only; omega
      · have := card_out_conflicts_spoke_le G hΔ hb'H hwH hb'w hb'_only; omega
      · have := card_out_conflicts_internal_one_nbr G haH ha'H haa'
          (fun z hz hzH => hz.elim (fun h => (hzH (hNa z h)).elim) (fun h => ha'_only z h hzH))
        omega
      · have := card_out_conflicts_internal_one_nbr G hcH ha'H hca'
          (fun z hz hzH => hz.elim (fun h => (hzH (hNc z h)).elim) (fun h => ha'_only z h hzH))
        omega
      · have := card_out_conflicts_internal_one_nbr G hbH hb'H hbb'
          (fun z hz hzH => hz.elim (fun h => (hzH (hNb z h)).elim) (fun h => hb'_only z h hzH))
        omega
      · have := card_out_conflicts_internal_one_nbr G hdH hb'H hdb'
          (fun z hz hzH => hz.elim (fun h => (hzH (hNd z h)).elim) (fun h => hb'_only z h hzH))
        omega
      · rw [card_out_conflicts_internal_zero G haH hbH hab hNa hNb]; omega
      · rw [card_out_conflicts_internal_zero G hbH hcH hbc hNb hNc]; omega
      · rw [card_out_conflicts_internal_zero G hcH hdH hcd hNc hNd]; omega
      · rw [card_out_conflicts_internal_zero G hdH haH hda hNd hNa]; omega

/-- Subcase 4B: `a' = c' ∧ b' ≠ d'` (`K_{2,3}` with 3 boundary spokes `bb', dd', a'u`). -/
lemma color_cubic_4B (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    (htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    {a b c d a' b' d' : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (haa' : G.Adj a a') (hca' : G.Adj c a') (hbb' : G.Adj b b') (hdd' : G.Adj d d')
    (haN : G.neighborFinset a = {b, d, a'}) (hbN : G.neighborFinset b = {c, a, b'})
    (hcN : G.neighborFinset c = {d, b, a'}) (hdN : G.neighborFinset d = {a, c, d'})
    (hac : a ≠ c) (hbd : b ≠ d) (hb'd' : b' ≠ d')
    (ha'_out : a' ∉ ({a, b, c, d} : Finset V))
    (hb'_out : b' ∉ ({a, b, c, d} : Finset V))
    (hd'_out : d' ∉ ({a, b, c, d} : Finset V))
    (ha'b' : a' ≠ b') (ha'd' : a' ≠ d') :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  have hΔ : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  let H : Finset V := {a, b, c, d, a'}
  have haH : a ∈ H := by simp [H]
  have hbH : b ∈ H := by simp [H]
  have hcH : c ∈ H := by simp [H]
  have hdH : d ∈ H := by simp [H]
  have ha'H : a' ∈ H := by simp [H]
  have hb'H : b' ∉ H := fun h => by
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact hb'_out (by rw [h]; simp)
    · exact hb'_out (by rw [h]; simp)
    · exact hb'_out (by rw [h]; simp)
    · exact hb'_out (by rw [h]; simp)
    · exact ha'b' h.symm
  have hd'H : d' ∉ H := fun h => by
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact hd'_out (by rw [h]; simp)
    · exact hd'_out (by rw [h]; simp)
    · exact hd'_out (by rw [h]; simp)
    · exact hd'_out (by rw [h]; simp)
    · exact ha'd' h.symm
  obtain ⟨u, ha'u, hua, huc, ha'N⟩ := exists_third_nbr G (hreg a') haa'.symm hca'.symm hac
  have huH : u ∉ H := by
    intro hu; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu | hu | hu
    · exact hua hu
    · exact htf a b a' hab (hu ▸ ha'u).symm haa'
    · exact huc hu
    · exact htf a d a' hda.symm (hu ▸ ha'u).symm haa'
    · exact ha'u.ne hu.symm
  have hNa : ∀ z, G.Adj a z → z ∈ H := fun z hz => by
    have hm : z ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a z).mpr hz
    rw [haN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [H]
  have hNc : ∀ z, G.Adj c z → z ∈ H := fun z hz => by
    have hm : z ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c z).mpr hz
    rw [hcN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> simp [H]
  have hb_only : ∀ z, G.Adj b z → z ∉ H → z = b' := fun z hz hzH => by
    have hm : z ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b z).mpr hz
    rw [hbN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact (hzH hcH).elim
    · exact (hzH haH).elim
    · rfl
  have hd_only : ∀ z, G.Adj d z → z ∉ H → z = d' := fun z hz hzH => by
    have hm : z ∈ G.neighborFinset d := (SimpleGraph.mem_neighborFinset G d z).mpr hz
    rw [hdN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact (hzH haH).elim
    · exact (hzH hcH).elim
    · rfl
  have ha'_only : ∀ z, G.Adj a' z → z ∉ H → z = u := fun z hz hzH => by
    have hm : z ∈ G.neighborFinset a' := (SimpleGraph.mem_neighborFinset G a' z).mpr hz
    rw [ha'N] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact (hzH haH).elim
    · exact (hzH hcH).elim
    · rfl
  obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ H ⟨a, haH⟩
  have hcov9 : ∀ e : G.edgeSet, e ∈ edgesOutside G H ∨
      e ∈ ([mkEdge G hab, mkEdge G hbc, mkEdge G hcd, mkEdge G hda,
            mkEdge G haa', mkEdge G hca', mkEdge G hbb', mkEdge G hdd', mkEdge G ha'u] : List G.edgeSet) := by
    intro e
    by_cases hout : e ∈ edgesOutside G H
    · exact Or.inl hout
    · right; rw [mem_edgesOutside] at hout; push_neg at hout
      obtain ⟨x, hx_in, hxH⟩ := hout
      obtain ⟨y, hxy, heq⟩ := exists_adj_of_mem_edge G hx_in
      have hswap : ∀ {p q : V} (hpq : G.Adj p q), mkEdge G hpq.symm = mkEdge G hpq :=
        fun _ => Subtype.ext Sym2.eq_swap
      simp only [H, Finset.mem_insert, Finset.mem_singleton] at hxH
      rcases hxH with hx | hx | hx | hx | hx <;> subst x
      · have hm : y ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a y).mpr hxy
        rw [haN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [Subtype.ext_iff, mkEdge, Sym2.eq_iff]
      · have hm : y ∈ G.neighborFinset b := (SimpleGraph.mem_neighborFinset G b y).mpr hxy
        rw [hbN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [Subtype.ext_iff, mkEdge, Sym2.eq_iff]
      · have hm : y ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c y).mpr hxy
        rw [hcN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [Subtype.ext_iff, mkEdge, Sym2.eq_iff]
      · have hm : y ∈ G.neighborFinset d := (SimpleGraph.mem_neighborFinset G d y).mpr hxy
        rw [hdN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [Subtype.ext_iff, mkEdge, Sym2.eq_iff]
      · have hm : y ∈ G.neighborFinset a' := (SimpleGraph.mem_neighborFinset G a' y).mpr hxy
        rw [ha'N] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> rw [heq] <;> simp [Subtype.ext_iff, mkEdge, Sym2.eq_iff]
  -- Check if `u = b'` or `u = d'`: both admit 1-pass greedy colouring of all 9 edges!
  by_cases hub' : u = b'
  · subst hub'
    have hba' : b ≠ a' := fun h => ha'_out (by rw [← h]; simp)
    have hu1 := card_incEdges_inter_outside_le_one G hΔ hb'H hbH ha'H hba' hbb'.symm ha'u.symm
    have hd2 := card_incEdges_inter_outside_le_two G hΔ hd'H hdH hdd'.symm
    let es : List G.edgeSet :=
      [mkEdge G hdd', mkEdge G hbb', mkEdge G ha'u, mkEdge G hcd, mkEdge G hda,
       mkEdge G hab, mkEdge G hbc, mkEdge G haa', mkEdge G hca']
    refine extend_list_greedy G hc₀ es (fun e => (hcov9 e).imp_right fun hm => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) ?_
    intro k hk
    have hk9 : k < 9 := by simpa [es] using hk
    interval_cases k <;> simp only [es, List.getElem_cons_zero, List.getElem_cons_succ]
    · have := card_out_conflicts_spoke_le G hΔ hdH hd'H hdd' hd_only; omega
    · have := card_out_conflicts_double_spoke_le G hΔ hbH ha'H hb'H hba' hbb' ha'u hb_only; omega
    · have := card_out_conflicts_double_spoke_le G hΔ ha'H hbH hb'H hba'.symm ha'u hbb' ha'_only; omega
    · have := card_out_conflicts_internal_one_nbr G hcH hdH hcd
        (fun z hz hzH => hz.elim (fun h => (hzH (hNc z h)).elim) (fun h => hd_only z h hzH))
      omega
    · have := card_out_conflicts_internal_one_nbr G hdH haH hda
        (fun z hz hzH => hz.elim (fun h => hd_only z h hzH) (fun h => (hzH (hNa z h)).elim))
      omega
    · have := card_out_conflicts_internal_one_nbr G haH hbH hab
        (fun z hz hzH => hz.elim (fun h => (hzH (hNa z h)).elim) (fun h => hb_only z h hzH))
      omega
    · have := card_out_conflicts_internal_one_nbr G hbH hcH hbc
        (fun z hz hzH => hz.elim (fun h => hb_only z h hzH) (fun h => (hzH (hNc z h)).elim))
      omega
    · have := card_out_conflicts_internal_one_nbr G haH ha'H haa'
        (fun z hz hzH => hz.elim (fun h => (hzH (hNa z h)).elim) (fun h => ha'_only z h hzH))
      omega
    · have := card_out_conflicts_internal_one_nbr G hcH ha'H hca'
        (fun z hz hzH => hz.elim (fun h => (hzH (hNc z h)).elim) (fun h => ha'_only z h hzH))
      omega
  · by_cases hud' : u = d'
    · subst hud'
      have hda' : d ≠ a' := fun h => ha'_out (by rw [← h]; simp)
      have hu1 := card_incEdges_inter_outside_le_one G hΔ hd'H hdH ha'H hda' hdd'.symm ha'u.symm
      have hb2 := card_incEdges_inter_outside_le_two G hΔ hb'H hbH hbb'.symm
      let es : List G.edgeSet :=
        [mkEdge G hbb', mkEdge G hdd', mkEdge G ha'u, mkEdge G hab, mkEdge G hbc,
         mkEdge G hcd, mkEdge G hda, mkEdge G haa', mkEdge G hca']
      refine extend_list_greedy G hc₀ es (fun e => (hcov9 e).imp_right fun hm => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) ?_
      intro k hk
      have hk9 : k < 9 := by simpa [es] using hk
      interval_cases k <;> simp only [es, List.getElem_cons_zero, List.getElem_cons_succ]
      · have := card_out_conflicts_spoke_le G hΔ hbH hb'H hbb' hb_only; omega
      · have := card_out_conflicts_double_spoke_le G hΔ hdH ha'H hd'H hda' hdd' ha'u hd_only; omega
      · have := card_out_conflicts_double_spoke_le G hΔ ha'H hdH hd'H hda'.symm ha'u hdd' ha'_only; omega
      · have := card_out_conflicts_internal_one_nbr G haH hbH hab
          (fun z hz hzH => hz.elim (fun h => (hzH (hNa z h)).elim) (fun h => hb_only z h hzH))
        omega
      · have := card_out_conflicts_internal_one_nbr G hbH hcH hbc
          (fun z hz hzH => hz.elim (fun h => hb_only z h hzH) (fun h => (hzH (hNc z h)).elim))
        omega
      · have := card_out_conflicts_internal_one_nbr G hcH hdH hcd
          (fun z hz hzH => hz.elim (fun h => (hzH (hNc z h)).elim) (fun h => hd_only z h hzH))
        omega
      · have := card_out_conflicts_internal_one_nbr G hdH haH hda
          (fun z hz hzH => hz.elim (fun h => hd_only z h hzH) (fun h => (hzH (hNa z h)).elim))
        omega
      · have := card_out_conflicts_internal_one_nbr G haH ha'H haa'
          (fun z hz hzH => hz.elim (fun h => (hzH (hNa z h)).elim) (fun h => ha'_only z h hzH))
        omega
      · have := card_out_conflicts_internal_one_nbr G hcH ha'H hca'
          (fun z hz hzH => hz.elim (fun h => (hzH (hNc z h)).elim) (fun h => ha'_only z h hzH))
        omega
    · -- `b', d', u` are pairwise distinct outside `H`! Apply `cert4B_ok m` (`m : Fin 7`).
      let e0 : Bool := decide (G.Adj b' d')
      let e1 : Bool := decide (G.Adj b' u)
      let e2 : Bool := decide (G.Adj d' u)
      have hnot7 : ¬ (e0 = true ∧ e1 = true ∧ e2 = true) := by
        rintro ⟨h0, h1, h2⟩
        exact htf b' d' u (of_decide_eq_true h0) (of_decide_eq_true h2) (of_decide_eq_true h1)
      let m : Fin 7 := ⟨(if e0 then 1 else 0) + (if e1 then 2 else 0) + (if e2 then 4 else 0), by
        cases h0 : e0 <;> cases h1 : e1 <;> cases h2 : e2
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
        · simp [h0, h1, h2]
        · exact (hnot7 ⟨h0, h1, h2⟩).elim⟩
      have hbit3 : ∀ (a0 a1 a2 : Bool) (k : Fin 3),
          bitOn ((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)) k.1 =
          match k.1 with | 0 => a0 | 1 => a1 | _ => a2 := by decide
      have hm0 : bitOn m.1 0 = e0 := hbit3 e0 e1 e2 0
      have hm1 : bitOn m.1 1 = e1 := hbit3 e0 e1 e2 1
      have hm2 : bitOn m.1 2 = e2 := hbit3 e0 e1 e2 2
      let es : Fin 9 → G.edgeSet :=
        ![mkEdge G hab, mkEdge G hbc, mkEdge G hcd, mkEdge G hda,
          mkEdge G haa', mkEdge G hca', mkEdge G hbb', mkEdge G hdd', mkEdge G ha'u]
      refine extend_by_cn_cert G hc₀ es ?_ ?_ (adj4B m) (caps4B m) (ord4B m.1) (ordInv4B m.1) (d4B m.1) (cert4B_ok m) ?_ ?_
      · intro e
        rcases hcov9 e with hout | hmem
        · exact Or.inl hout
        · right
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
          · exact ⟨6, rfl⟩
          · exact ⟨7, rfl⟩
          · exact ⟨8, rfl⟩
      · intro i hi
        rw [mem_edgesOutside] at hi
        fin_cases i <;> simp only [es, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi
        · exact hi a (by simp [mkEdge]) haH
        · exact hi b (by simp [mkEdge]) hbH
        · exact hi c (by simp [mkEdge]) hcH
        · exact hi d (by simp [mkEdge]) hdH
        · exact hi a (by simp [mkEdge]) haH
        · exact hi c (by simp [mkEdge]) hcH
        · exact hi b (by simp [mkEdge]) hbH
        · exact hi d (by simp [mkEdge]) hdH
        · exact hi a' (by simp [mkEdge]) ha'H
      · -- `EdgesConflict G (es i) (es j) → adj4B m i j = true`
        intro i j hconf
        have hne : i ≠ j := fun h => hconf.1 (congrArg es h)
        have hne_b : (i == j) = false := beq_false_of_ne hne
        unfold adj4B
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : i.1 < 6 ∨ j.1 < 6
        · rcases hlt with hi | hj
          · simp [hi]
          · simp [hj]
        · have hi6 : ¬ (i.1 < 6) := fun h => hlt (Or.inl h)
          have hj6 : ¬ (j.1 < 6) := fun h => hlt (Or.inr h)
          simp only [hi6, hj6, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          -- Both `i, j ∈ {6, 7, 8}` (the 3 spokes `bb', dd', a'u`), with `b, d, a'` pairwise non-adjacent!
          have hbd_na : ¬ G.Adj b d := fun h => htf a b d hab h hda.symm
          have hba'_na : ¬ G.Adj b a' := fun h => htf a b a' hab h haa'
          have hda'_na : ¬ G.Adj d a' := fun h => htf a d a' hda.symm h haa'
          have hba'_ne : b ≠ a' := fun h => ha'_out (by rw [← h]; simp)
          have hda'_ne : d ≠ a' := fun h => ha'_out (by rw [← h]; simp)
          have hbd'_na : ¬ G.Adj b d' := fun h => hb'd' (hb_only d' h hd'H).symm
          have hbu_na : ¬ G.Adj b u := fun h => hub' (hb_only u h huH)
          have hdb'_na : ¬ G.Adj d b' := fun h => hb'd' (hd_only b' h hb'H)
          have hdu_na : ¬ G.Adj d u := fun h => hud' (hd_only u h huH)
          have ha'b'_na : ¬ G.Adj a' b' := fun h => hub' (ha'_only b' h hb'H).symm
          have ha'd'_na : ¬ G.Adj a' d' := fun h => hud' (ha'_only d' h hd'H).symm
          have hi_ge : 6 ≤ i.1 := by omega
          have hj_ge : 6 ≤ j.1 := by omega
          have hes6 : ∀ h : 6 < 9, es ⟨6, h⟩ = mkEdge G hbb' := fun _ => rfl
          have hes7 : ∀ h : 7 < 9, es ⟨7, h⟩ = mkEdge G hdd' := fun _ => rfl
          have hes8 : ∀ h : 8 < 9, es ⟨8, h⟩ = mkEdge G ha'u := fun _ => rfl
          rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
          dsimp only at hi_ge hj_ge
          obtain ⟨_, x, hx, y, hy, hxy⟩ := hconf
          interval_cases iv <;> interval_cases jv
          all_goals
            first
            | exact (hne rfl).elim
            | (simp only [hes6, hes7, hes8, mem_mkEdge_iff] at hx hy;
               simp only [spkAdj4B, hm0, hm1, hm2, e0, e1, e2,
                 Nat.sub_self, Nat.reduceSub, Nat.reduceBEq,
                 Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
                 Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true,
                 Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq];
               rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h <;>
                 first
                 | exact h | exact h.symm
                 | exact (hbd h).elim | exact (hbd h.symm).elim
                 | exact (hba'_ne h).elim | exact (hba'_ne h.symm).elim
                 | exact (hda'_ne h).elim | exact (hda'_ne h.symm).elim
                 | exact (hb'd' h).elim | exact (hb'd' h.symm).elim
                 | exact (hub' h).elim | exact (hub' h.symm).elim
                 | exact (hud' h).elim | exact (hud' h.symm).elim
                 | exact (hb'H (h ▸ hbH)).elim | exact (hb'H (h.symm ▸ hbH)).elim
                 | exact (hb'H (h ▸ hdH)).elim | exact (hb'H (h.symm ▸ hdH)).elim
                 | exact (hb'H (h ▸ ha'H)).elim | exact (hb'H (h.symm ▸ ha'H)).elim
                 | exact (hd'H (h ▸ hbH)).elim | exact (hd'H (h.symm ▸ hbH)).elim
                 | exact (hd'H (h ▸ hdH)).elim | exact (hd'H (h.symm ▸ hdH)).elim
                 | exact (hd'H (h ▸ ha'H)).elim | exact (hd'H (h.symm ▸ ha'H)).elim
                 | exact (huH (h ▸ hbH)).elim | exact (huH (h.symm ▸ hbH)).elim
                 | exact (huH (h ▸ hdH)).elim | exact (huH (h.symm ▸ hdH)).elim
                 | exact (huH (h ▸ ha'H)).elim | exact (huH (h.symm ▸ ha'H)).elim
                 | exact (hbd_na h).elim | exact (hbd_na h.symm).elim
                 | exact (hba'_na h).elim | exact (hba'_na h.symm).elim
                 | exact (hda'_na h).elim | exact (hda'_na h.symm).elim
                 | exact (hbd'_na h).elim | exact (hbd'_na h.symm).elim
                 | exact (hbu_na h).elim | exact (hbu_na h.symm).elim
                 | exact (hdb'_na h).elim | exact (hdb'_na h.symm).elim
                 | exact (hdu_na h).elim | exact (hdu_na h.symm).elim
                 | exact (ha'b'_na h).elim | exact (ha'b'_na h.symm).elim
                 | exact (ha'd'_na h).elim | exact (ha'd'_na h.symm).elim)
      · -- Forbidden colour bound: internal edges have ≤ 2 (`2 + 7 < 10`), spokes have `≤ 6 - deg` (`6-deg + 3+deg < 10`)!
        intro i
        have hb2 := card_incEdges_inter_outside_le_two G hΔ hb'H hbH hbb'.symm
        have hd2 := card_incEdges_inter_outside_le_two G hΔ hd'H hdH hdd'.symm
        have hu2 := card_incEdges_inter_outside_le_two G hΔ huH ha'H ha'u.symm
        have hcap_lt : ∀ j : Fin 9, j.1 < 6 → caps4B m j = 7 := fun j hj => by simp [caps4B, hj]
        fin_cases i
        · rw [hcap_lt _ (by decide)]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hab) f)).card + 7 < 10
          have := card_out_conflicts_internal_one_nbr G haH hbH hab
            (fun z hz hzH => hz.elim (fun h => (hzH (hNa z h)).elim) (fun h => hb_only z h hzH))
          omega
        · rw [hcap_lt _ (by decide)]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hbc) f)).card + 7 < 10
          have := card_out_conflicts_internal_one_nbr G hbH hcH hbc
            (fun z hz hzH => hz.elim (fun h => hb_only z h hzH) (fun h => (hzH (hNc z h)).elim))
          omega
        · rw [hcap_lt _ (by decide)]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hcd) f)).card + 7 < 10
          have := card_out_conflicts_internal_one_nbr G hcH hdH hcd
            (fun z hz hzH => hz.elim (fun h => (hzH (hNc z h)).elim) (fun h => hd_only z h hzH))
          omega
        · rw [hcap_lt _ (by decide)]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hda) f)).card + 7 < 10
          have := card_out_conflicts_internal_one_nbr G hdH haH hda
            (fun z hz hzH => hz.elim (fun h => hd_only z h hzH) (fun h => (hzH (hNa z h)).elim))
          omega
        · rw [hcap_lt _ (by decide)]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G haa') f)).card + 7 < 10
          have := card_out_conflicts_internal_one_nbr G haH ha'H haa'
            (fun z hz hzH => hz.elim (fun h => (hzH (hNa z h)).elim) (fun h => ha'_only z h hzH))
          omega
        · rw [hcap_lt _ (by decide)]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hca') f)).card + 7 < 10
          have := card_out_conflicts_internal_one_nbr G hcH ha'H hca'
            (fun z hz hzH => hz.elim (fun h => (hzH (hNc z h)).elim) (fun h => ha'_only z h hzH))
          omega
        · -- Spoke 6 (`bb'`): `caps = 3 + [b'~d'] + [b'~u]`
          have h6 := card_out_conflicts_spoke_le G hΔ hbH hb'H hbb' hb_only
          have hsub : (if G.Adj b' d' then ({d'} : Finset V) else ∅) ∪
                      (if G.Adj b' u then ({u} : Finset V) else ∅) ⊆
                      (G.neighborFinset b' \ H).filter (fun w => ∃ h ∈ H, G.Adj w h) := by
            intro z hz
            rcases Finset.mem_union.mp hz with h1 | h2
            · split_ifs at h1 with hadj
              · rw [Finset.mem_singleton.mp h1]
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, hd'H⟩, ⟨d, hdH, hdd'.symm⟩⟩
              · cases h1
            · split_ifs at h2 with hadj
              · rw [Finset.mem_singleton.mp h2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, huH⟩, ⟨a', ha'H, ha'u.symm⟩⟩
              · cases h2
          have hdisj : Disjoint (if G.Adj b' d' then ({d'} : Finset V) else ∅)
              (if G.Adj b' u then ({u} : Finset V) else ∅) := by
            split_ifs <;> simp [Ne.symm hud']
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at hle
          have hcap6 : caps4B m ⟨6, by omega⟩ =
              3 + (if G.Adj b' d' then 1 else 0) + (if G.Adj b' u then 1 else 0) := by
            simp only [caps4B, spkAdj4B, hm0, hm1, e0, e1]
            by_cases h1 : G.Adj b' d' <;> by_cases h2 : G.Adj b' u <;> simp [h1, h2]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hbb') f)).card +
              caps4B m ⟨6, by omega⟩ < 10
          rw [hcap6]
          by_cases h1 : G.Adj b' d' <;> by_cases h2 : G.Adj b' u <;>
            simp only [h1, h2, ↓reduceIte, Finset.card_singleton, Finset.card_empty] at hle ⊢ <;> omega
        · -- Spoke 7 (`dd'`): `caps = 3 + [b'~d'] + [d'~u]`
          have h7 := card_out_conflicts_spoke_le G hΔ hdH hd'H hdd' hd_only
          have hsub : (if G.Adj b' d' then ({b'} : Finset V) else ∅) ∪
                      (if G.Adj d' u then ({u} : Finset V) else ∅) ⊆
                      (G.neighborFinset d' \ H).filter (fun w => ∃ h ∈ H, G.Adj w h) := by
            intro z hz
            rcases Finset.mem_union.mp hz with h1 | h2
            · split_ifs at h1 with hadj
              · rw [Finset.mem_singleton.mp h1]
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm, hb'H⟩, ⟨b, hbH, hbb'.symm⟩⟩
              · cases h1
            · split_ifs at h2 with hadj
              · rw [Finset.mem_singleton.mp h2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, huH⟩, ⟨a', ha'H, ha'u.symm⟩⟩
              · cases h2
          have hdisj : Disjoint (if G.Adj b' d' then ({b'} : Finset V) else ∅)
              (if G.Adj d' u then ({u} : Finset V) else ∅) := by
            split_ifs <;> simp [Ne.symm hub']
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at hle
          have hcap7 : caps4B m ⟨7, by omega⟩ =
              3 + (if G.Adj b' d' then 1 else 0) + (if G.Adj d' u then 1 else 0) := by
            simp only [caps4B, spkAdj4B, hm0, hm2, e0, e2]
            by_cases h1 : G.Adj b' d' <;> by_cases h2 : G.Adj d' u <;> simp [h1, h2]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G hdd') f)).card +
              caps4B m ⟨7, by omega⟩ < 10
          rw [hcap7]
          by_cases h1 : G.Adj b' d' <;> by_cases h2 : G.Adj d' u <;>
            simp only [h1, h2, ↓reduceIte, Finset.card_singleton, Finset.card_empty] at hle ⊢ <;> omega
        · -- Spoke 8 (`a'u`): `caps = 3 + [b'~u] + [d'~u]`
          have h8 := card_out_conflicts_spoke_le G hΔ ha'H huH ha'u ha'_only
          have hsub : (if G.Adj b' u then ({b'} : Finset V) else ∅) ∪
                      (if G.Adj d' u then ({d'} : Finset V) else ∅) ⊆
                      (G.neighborFinset u \ H).filter (fun w => ∃ h ∈ H, G.Adj w h) := by
            intro z hz
            rcases Finset.mem_union.mp hz with h1 | h2
            · split_ifs at h1 with hadj
              · rw [Finset.mem_singleton.mp h1]
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm, hb'H⟩, ⟨b, hbH, hbb'.symm⟩⟩
              · cases h1
            · split_ifs at h2 with hadj
              · rw [Finset.mem_singleton.mp h2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
                  ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj.symm, hd'H⟩, ⟨d, hdH, hdd'.symm⟩⟩
              · cases h2
          have hdisj : Disjoint (if G.Adj b' u then ({b'} : Finset V) else ∅)
              (if G.Adj d' u then ({d'} : Finset V) else ∅) := by
            split_ifs <;> simp [hb'd']
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at hle
          have hcap8 : caps4B m ⟨8, by omega⟩ =
              3 + (if G.Adj b' u then 1 else 0) + (if G.Adj d' u then 1 else 0) := by
            simp only [caps4B, spkAdj4B, hm1, hm2, e1, e2]
            by_cases h1 : G.Adj b' u <;> by_cases h2 : G.Adj d' u <;> simp [h1, h2]
          change ((edgesOutside G H).filter (fun f => EdgesConflict G (mkEdge G ha'u) f)).card +
              caps4B m ⟨8, by omega⟩ < 10
          rw [hcap8]
          by_cases h1 : G.Adj b' u <;> by_cases h2 : G.Adj d' u <;>
            simp only [h1, h2, ↓reduceIte, Finset.card_singleton, Finset.card_empty] at hle ⊢ <;> omega

/-- Subcase 4C-0: `a', b', c', d'` pairwise distinct, `¬ G.Adj a' c' ∧ ¬ G.Adj b' d'` (via `certC4_0_ok`). -/
lemma color_cubic_4C0 (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    {c : Fin 4 → V} (hc : IsCycle G 4 c)
    (hmin : ∀ k < 4, ¬ ∃ c' : Fin k → V, IsCycle G k c')
    {d : Fin 4 → V} (hd_adj : ∀ i, G.Adj (c i) (d i))
    (hd_out : ∀ i j, d i ≠ c j)
    (hd_set : ∀ i, G.neighborFinset (c i) =
      {c ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by omega)⟩,
       c ⟨(i.1 + 4 - 1) % 4, Nat.mod_lt _ (by omega)⟩, d i})
    (hd_inj : Function.Injective d)
    (h02 : ¬ G.Adj (d 0) (d 2)) (h13 : ¬ G.Adj (d 1) (d 3)) :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  have hΔ : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  rcases hc with ⟨hg3, hc_inj, hstep⟩
  let H : Finset V := Finset.univ.image c
  obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ H ⟨c 0, Finset.mem_image_of_mem c (Finset.mem_univ 0)⟩
  let es : Fin 8 → G.edgeSet := fun k =>
    if hk : k.1 < 4 then mkEdge G (hstep ⟨k.1, hk⟩)
    else mkEdge G (hd_adj ⟨k.1 - 4, by omega⟩)
  have hcd_eq : ∀ i j : Fin 4, G.Adj (c i) (d j) → i = j := by
    intro i j hadj
    have hdjH : d j ∉ H := fun h => by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out j k hk.symm
    exact hd_inj (cycle_only_out_nbr G hg3 hd_set i (d j) hadj hdjH).symm
  refine extend_by_cn_cert G hc₀ es ?_ ?_ adjC4_0 capsC4_0 ordC4_0 ordInvC4_0 dC4_0 certC4_0_ok ?_ ?_
  · intro e
    rcases cycle_edges_cover G hg3 hstep hd_adj hd_set e with hout | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl hout
    · exact Or.inr ⟨⟨i.1, by omega⟩, by simp [es, i.2]⟩
    · refine Or.inr ⟨⟨i.1 + 4, by omega⟩, ?_⟩
      have hge : ¬ (i.1 + 4 < 4) := by omega
      simp only [es, dif_neg hge]
  · intro k hk
    rw [mem_edgesOutside] at hk
    by_cases h4 : k.1 < 4
    · simp only [es, dif_pos h4] at hk
      exact hk (c ⟨k.1, h4⟩) (by simp [mkEdge]) (Finset.mem_image_of_mem c (Finset.mem_univ _))
    · simp only [es, dif_neg h4] at hk
      exact hk (c ⟨k.1 - 4, by omega⟩) (by simp [mkEdge]) (Finset.mem_image_of_mem c (Finset.mem_univ _))
  · intro i j hconf
    have hne : i ≠ j := fun h => hconf.1 (congrArg es h)
    have hne_b : (i == j) = false := beq_false_of_ne hne
    unfold adjC4_0
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : i.1 < 4 ∨ j.1 < 4
    · rcases hlt with hi | hj
      · simp [hi]
      · simp [hj]
    · have hi4 : ¬ (i.1 < 4) := fun h => hlt (Or.inl h)
      have hj4 : ¬ (j.1 < 4) := fun h => hlt (Or.inr h)
      simp only [hi4, hj4, decide_false, Bool.and_self, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hchord : ∀ p q : Fin 4, G.Adj (c p) (c q) → cycDist 4 p q = 1 :=
        fun p q hadj => shortest_cycle_no_chord G ⟨hg3, hc_inj, hstep⟩ hmin hadj
      have hss1 : ∀ (a b : Fin 4), cycDist 4 a b = 1 →
          ((a.1 + 1) % 4 == b.1 || (b.1 + 1) % 4 == a.1) = true := by decide
      obtain ⟨_, x, hx, y, hy, hxy⟩ := hconf
      simp only [es, dif_neg hi4, dif_neg hj4, mem_mkEdge_iff] at hx hy
      let sa : Fin 4 := ⟨i.1 - 4, by omega⟩
      let sb : Fin 4 := ⟨j.1 - 4, by omega⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hc_inj h); dsimp [sa, sb] at this; omega))).elim
      · exact hss1 sa sb (hchord sa sb h)
      · exact (hd_out _ _ h.symm).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hcd_eq sa sb h); dsimp [sa, sb] at this; omega))).elim
      · exact (hd_out _ _ h).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hcd_eq sb sa h.symm); dsimp [sa, sb] at this; omega))).elim
      · exact (hne (Fin.ext (by have := congrArg Fin.val (hd_inj h); dsimp [sa, sb] at this; omega))).elim
      · have hdiag4 : ∀ p q : Fin 4, p ≠ q → G.Adj (d p) (d q) →
            ((p.1 + 1) % 4 == q.1 || (q.1 + 1) % 4 == p.1) = true := by
          intro p q hpq hpqa
          fin_cases p <;> fin_cases q <;>
            first
            | decide
            | exact (hpq rfl).elim
            | exact (h02 hpqa).elim
            | exact (h02 hpqa.symm).elim
            | exact (h13 hpqa).elim
            | exact (h13 hpqa.symm).elim
        exact hdiag4 sa sb (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; dsimp [sa, sb] at this; omega))) h
  · intro i
    by_cases hi : i.1 < 4
    · have hes : es i = mkEdge G (hstep ⟨i.1, hi⟩) := by simp [es, hi]
      have hcap : capsC4_0 i = 5 := by
        have hc : ∀ j : Fin 8, j.1 < 4 → capsC4_0 j = 5 := by decide
        exact hc i hi
      rw [hes, hcap]
      have hle4 := cycle_edge_out_conflicts_le_four G hΔ hg3 hstep hd_adj hd_out hd_set ⟨i.1, hi⟩
      dsimp only [H]; omega
    · let s : Fin 4 := ⟨i.1 - 4, by omega⟩
      have hes : es i = mkEdge G (hd_adj s) := by simp [es, hi, s]
      have hcap : capsC4_0 i = 3 := by
        have hc : ∀ j : Fin 8, ¬ j.1 < 4 → capsC4_0 j = 3 := by decide
        exact hc i hi
      rw [hes, hcap]
      have hcsH : c s ∈ H := Finset.mem_image_of_mem c (Finset.mem_univ s)
      have hdsH : d s ∉ H := fun h => by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hd_out s k hk.symm
      have hle6 := card_out_conflicts_spoke_le G hΔ hcsH hdsH (hd_adj s) (cycle_only_out_nbr G hg3 hd_set s)
      omega

private lemma edgeEnds4C1_fst_lt (outerMap : Fin 4 → ℕ) (j : Fin 11) :
    (edgeEnds4C1 outerMap j).1 < 6 := by
  rcases j with ⟨j, hj⟩
  interval_cases j <;> dsimp [edgeEnds4C1] <;> omega

private lemma edgeEnds4C1_snd_cases {nOut : ℕ} (outerMap : Fin 4 → ℕ)
    (hmap_lt : ∀ k : Fin 4, outerMap k < nOut) (j : Fin 11) :
    (j.1 < 7 ∧ (edgeEnds4C1 outerMap j).2 < 6) ∨
    (¬ j.1 < 7 ∧ 6 ≤ (edgeEnds4C1 outerMap j).2 ∧ (edgeEnds4C1 outerMap j).2 - 6 < nOut) := by
  have hm0 := hmap_lt 0; have hm1 := hmap_lt 1; have hm2 := hmap_lt 2; have hm3 := hmap_lt 3
  rcases j with ⟨j, hj⟩
  interval_cases j <;> dsimp [edgeEnds4C1] <;> omega

private lemma edgeEnds4C1_ge7 (outerMap : Fin 4 → ℕ) (j : Fin 11) (hge : ¬ j.1 < 7) :
    ((edgeEnds4C1 outerMap j).1 = 1 ∧ (edgeEnds4C1 outerMap j).2 = 6 + outerMap 0) ∨
    ((edgeEnds4C1 outerMap j).1 = 3 ∧ (edgeEnds4C1 outerMap j).2 = 6 + outerMap 1) ∨
    ((edgeEnds4C1 outerMap j).1 = 4 ∧ (edgeEnds4C1 outerMap j).2 = 6 + outerMap 2) ∨
    ((edgeEnds4C1 outerMap j).1 = 5 ∧ (edgeEnds4C1 outerMap j).2 = 6 + outerMap 3) := by
  rcases j with ⟨j, hj⟩
  dsimp only at hge
  have hj7 : 7 ≤ j := by omega
  interval_cases j <;> simp [edgeEnds4C1]

private lemma extAdj4C1_lt6_lt6 (outerMap : Fin 4 → ℕ) (outerAdj : ℕ → ℕ → Bool)
    (u v : Fin 6) :
    extAdj4C1 outerMap outerAdj u.1 v.1 = true ↔
      (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 3 ∨ v.1 = 4)) ∨
      (u.1 = 1 ∧ (v.1 = 0 ∨ v.1 = 2)) ∨
      (u.1 = 2 ∧ (v.1 = 1 ∨ v.1 = 3 ∨ v.1 = 5)) ∨
      (u.1 = 3 ∧ (v.1 = 2 ∨ v.1 = 0)) ∨
      (u.1 = 4 ∧ (v.1 = 0 ∨ v.1 = 5)) ∨
      (u.1 = 5 ∧ (v.1 = 2 ∨ v.1 = 4)) := by
  dsimp only [extAdj4C1]
  have h1 : ¬ (u.1 ≥ 6 ∧ v.1 ≥ 6) := by have := u.2; omega
  have h2 : ¬ (6 ≤ u.1 ∧ 6 ≤ v.1) := by have := u.2; omega
  have hnv : ∀ m : ℕ, v.1 ≠ 6 + m := fun m => by have := v.2; omega
  have hnu : ∀ m : ℕ, u.1 ≠ 6 + m := fun m => by have := u.2; omega
  simp only [decide_eq_true_eq, h1, h2, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.false_eq_true, or_false, hnv, hnu, and_false, false_and]
  have hdec : ∀ a b : Fin 6,
      (((((((((((((a.1 = 0 ∧ b.1 = 1 ∨ a.1 = 1 ∧ b.1 = 0) ∨ a.1 = 1 ∧ b.1 = 2) ∨ a.1 = 2 ∧ b.1 = 1) ∨
        a.1 = 2 ∧ b.1 = 3) ∨ a.1 = 3 ∧ b.1 = 2) ∨ a.1 = 3 ∧ b.1 = 0) ∨ a.1 = 0 ∧ b.1 = 3) ∨
        a.1 = 0 ∧ b.1 = 4) ∨ a.1 = 4 ∧ b.1 = 0) ∨ a.1 = 2 ∧ b.1 = 5) ∨ a.1 = 5 ∧ b.1 = 2) ∨
        a.1 = 4 ∧ b.1 = 5) ∨ a.1 = 5 ∧ b.1 = 4) ↔
      (a.1 = 0 ∧ (b.1 = 1 ∨ b.1 = 3 ∨ b.1 = 4)) ∨
      (a.1 = 1 ∧ (b.1 = 0 ∨ b.1 = 2)) ∨
      (a.1 = 2 ∧ (b.1 = 1 ∨ b.1 = 3 ∨ b.1 = 5)) ∨
      (a.1 = 3 ∧ (b.1 = 2 ∨ b.1 = 0)) ∨
      (a.1 = 4 ∧ (b.1 = 0 ∨ b.1 = 5)) ∨
      (a.1 = 5 ∧ (b.1 = 2 ∨ b.1 = 4)) := by decide
  exact hdec u v

private def vert4C1 {V : Type*} {nOut : ℕ} (hv : Fin 6 → V) (outer : Fin nOut → V)
    (u : ℕ) (hu : u < 6 + nOut) : V :=
  if h6 : u < 6 then hv ⟨u, h6⟩ else outer ⟨u - 6, by omega⟩

private lemma extAdj4C1_props (hreg : ∀ v : V, G.degree v = 3)
    (htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    {hv : Fin 6 → V} (hhv_inj : Function.Injective hv)
    {nOut : ℕ} (outer : Fin nOut → V) (houter_inj : Function.Injective outer)
    (hdisj : ∀ (i : Fin 6) (w : Fin nOut), hv i ≠ outer w)
    (outerMap : Fin 4 → ℕ) (hmap_lt : ∀ k : Fin 4, outerMap k < nOut)
    (hs0 : G.Adj (hv 1) (outer ⟨outerMap 0, hmap_lt 0⟩))
    (hs1 : G.Adj (hv 3) (outer ⟨outerMap 1, hmap_lt 1⟩))
    (hs2 : G.Adj (hv 4) (outer ⟨outerMap 2, hmap_lt 2⟩))
    (hs3 : G.Adj (hv 5) (outer ⟨outerMap 3, hmap_lt 3⟩))
    (hN0 : G.neighborFinset (hv 0) = {hv 1, hv 3, hv 4})
    (hN1 : G.neighborFinset (hv 1) = {hv 0, hv 2, outer ⟨outerMap 0, hmap_lt 0⟩})
    (hN2 : G.neighborFinset (hv 2) = {hv 1, hv 3, hv 5})
    (hN3 : G.neighborFinset (hv 3) = {hv 2, hv 0, outer ⟨outerMap 1, hmap_lt 1⟩})
    (hN4 : G.neighborFinset (hv 4) = {hv 0, hv 5, outer ⟨outerMap 2, hmap_lt 2⟩})
    (hN5 : G.neighborFinset (hv 5) = {hv 2, hv 4, outer ⟨outerMap 3, hmap_lt 3⟩})
    (outerAdj : ℕ → ℕ → Bool)
    (hoadj : ∀ a b : Fin nOut, outerAdj a.1 b.1 = true ↔ G.Adj (outer a) (outer b)) :
    (∀ u1 u2 (h1 : u1 < 6 + nOut) (h2 : u2 < 6 + nOut),
      vert4C1 hv outer u1 h1 = vert4C1 hv outer u2 h2 → u1 = u2) ∧
    (∀ u v (hu : u < 6 + nOut) (hv' : v < 6 + nOut),
      extAdj4C1 outerMap outerAdj u v = true ↔ G.Adj (vert4C1 hv outer u hu) (vert4C1 hv outer v hv')) ∧
    (∀ w : Fin nOut,
      degToH4C1 outerMap w.1 + degOut4C1 nOut outerAdj w.1 =
        (G.neighborFinset (outer w) ∩ (Finset.univ.image hv ∪ Finset.univ.image outer)).card) ∧
    valid4C1 nOut outerMap outerAdj = true := by
  have hΔ : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  let H : Finset V := Finset.univ.image hv
  let W : Finset V := Finset.univ.image outer
  let vert := vert4C1 hv outer
  have hvert_inj : ∀ u1 u2 (h1 : u1 < 6 + nOut) (h2 : u2 < 6 + nOut),
      vert u1 h1 = vert u2 h2 → u1 = u2 := by
    intro u1 u2 h1 h2 heq
    dsimp only [vert, vert4C1] at heq
    split_ifs at heq with ha hb hb
    · exact congrArg Fin.val (hhv_inj heq)
    · exact (hdisj _ _ heq).elim
    · exact (hdisj _ _ heq.symm).elim
    · have := congrArg Fin.val (houter_inj heq); dsimp at this; omega
  have hea_iff : ∀ u v (hu : u < 6 + nOut) (hv' : v < 6 + nOut),
      extAdj4C1 outerMap outerAdj u v = true ↔ G.Adj (vert u hu) (vert v hv') := by
    intro u v hu hv'
    -- Helper: neighbours of `hv i` inside `vert`
    have hH_adj : ∀ (i : Fin 6) (w : ℕ) (hw : w < 6 + nOut),
        G.Adj (hv i) (vert w hw) ↔
          (i.1 = 0 ∧ (w = 1 ∨ w = 3 ∨ w = 4)) ∨
          (i.1 = 1 ∧ (w = 0 ∨ w = 2 ∨ w = 6 + outerMap 0)) ∨
          (i.1 = 2 ∧ (w = 1 ∨ w = 3 ∨ w = 5)) ∨
          (i.1 = 3 ∧ (w = 2 ∨ w = 0 ∨ w = 6 + outerMap 1)) ∨
          (i.1 = 4 ∧ (w = 0 ∨ w = 5 ∨ w = 6 + outerMap 2)) ∨
          (i.1 = 5 ∧ (w = 2 ∨ w = 4 ∨ w = 6 + outerMap 3)) := by
      intro i w hw
      have hmem_iff : G.Adj (hv i) (vert w hw) ↔ vert w hw ∈ G.neighborFinset (hv i) :=
        (SimpleGraph.mem_neighborFinset G _ _).symm
      rw [hmem_iff]
      have hvw_eq : ∀ (k : ℕ) (hk : k < 6 + nOut), vert w hw = vert k hk ↔ w = k :=
        fun k hk => ⟨fun h => hvert_inj w k hw hk h, fun h => by subst h; rfl⟩
      fin_cases i
      · change vert w hw ∈ G.neighborFinset (hv 0) ↔ _; rw [hN0]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simpa [vert, vert4C1] using (show vert w hw = vert 1 (by omega) ∨ vert w hw = vert 3 (by omega) ∨
          vert w hw = vert 4 (by omega) ↔ w = 1 ∨ w = 3 ∨ w = 4 by
            rw [hvw_eq 1 (by omega), hvw_eq 3 (by omega), hvw_eq 4 (by omega)])
      · change vert w hw ∈ G.neighborFinset (hv 1) ↔ _; rw [hN1]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hm0 := hmap_lt 0
        have heq0 : outer ⟨outerMap 0, hm0⟩ = vert (6 + outerMap 0) (by omega) := by
          dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
        rw [heq0]
        simpa [vert, vert4C1] using (show vert w hw = vert 0 (by omega) ∨ vert w hw = vert 2 (by omega) ∨
          vert w hw = vert (6 + outerMap 0) (by omega) ↔ w = 0 ∨ w = 2 ∨ w = 6 + outerMap 0 by
            rw [hvw_eq 0 (by omega), hvw_eq 2 (by omega), hvw_eq (6 + outerMap 0) (by omega)])
      · change vert w hw ∈ G.neighborFinset (hv 2) ↔ _; rw [hN2]; simp only [Finset.mem_insert, Finset.mem_singleton]
        simpa [vert, vert4C1] using (show vert w hw = vert 1 (by omega) ∨ vert w hw = vert 3 (by omega) ∨
          vert w hw = vert 5 (by omega) ↔ w = 1 ∨ w = 3 ∨ w = 5 by
            rw [hvw_eq 1 (by omega), hvw_eq 3 (by omega), hvw_eq 5 (by omega)])
      · change vert w hw ∈ G.neighborFinset (hv 3) ↔ _; rw [hN3]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hm1 := hmap_lt 1
        have heq1 : outer ⟨outerMap 1, hm1⟩ = vert (6 + outerMap 1) (by omega) := by
          dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
        rw [heq1]
        simpa [vert, vert4C1] using (show vert w hw = vert 2 (by omega) ∨ vert w hw = vert 0 (by omega) ∨
          vert w hw = vert (6 + outerMap 1) (by omega) ↔ w = 2 ∨ w = 0 ∨ w = 6 + outerMap 1 by
            rw [hvw_eq 2 (by omega), hvw_eq 0 (by omega), hvw_eq (6 + outerMap 1) (by omega)])
      · change vert w hw ∈ G.neighborFinset (hv 4) ↔ _; rw [hN4]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hm2 := hmap_lt 2
        have heq2 : outer ⟨outerMap 2, hm2⟩ = vert (6 + outerMap 2) (by omega) := by
          dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
        rw [heq2]
        simpa [vert, vert4C1] using (show vert w hw = vert 0 (by omega) ∨ vert w hw = vert 5 (by omega) ∨
          vert w hw = vert (6 + outerMap 2) (by omega) ↔ w = 0 ∨ w = 5 ∨ w = 6 + outerMap 2 by
            rw [hvw_eq 0 (by omega), hvw_eq 5 (by omega), hvw_eq (6 + outerMap 2) (by omega)])
      · change vert w hw ∈ G.neighborFinset (hv 5) ↔ _; rw [hN5]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hm3 := hmap_lt 3
        have heq3 : outer ⟨outerMap 3, hm3⟩ = vert (6 + outerMap 3) (by omega) := by
          dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
        rw [heq3]
        simpa [vert, vert4C1] using (show vert w hw = vert 2 (by omega) ∨ vert w hw = vert 4 (by omega) ∨
          vert w hw = vert (6 + outerMap 3) (by omega) ↔ w = 2 ∨ w = 4 ∨ w = 6 + outerMap 3 by
            rw [hvw_eq 2 (by omega), hvw_eq 4 (by omega), hvw_eq (6 + outerMap 3) (by omega)])
    by_cases hu6 : u < 6
    · have hv_u : vert u hu = hv ⟨u, hu6⟩ := dif_pos hu6
      rw [hv_u, hH_adj ⟨u, hu6⟩ v hv']
      by_cases hv6 : v < 6
      · rw [extAdj4C1_lt6_lt6 outerMap outerAdj ⟨u, hu6⟩ ⟨v, hv6⟩]
        have hnv : ∀ m : ℕ, v ≠ 6 + m := fun m => by omega
        simp only [hnv, or_false]
      · dsimp only [extAdj4C1]
        have hnot_ge : ¬ (u ≥ 6 ∧ v ≥ 6) := by omega
        have hnot_le : ¬ (6 ≤ u ∧ 6 ≤ v) := by omega
        have hnv0 : v ≠ 0 := by omega
        have hnv1 : v ≠ 1 := by omega
        have hnv2 : v ≠ 2 := by omega
        have hnv3 : v ≠ 3 := by omega
        have hnv4 : v ≠ 4 := by omega
        have hnv5 : v ≠ 5 := by omega
        have hnu6 : ∀ m : ℕ, u ≠ 6 + m := fun m => by omega
        simp only [decide_eq_true_eq, hnot_ge, hnot_le, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          Bool.false_eq_true, hnv0, hnv1, hnv2, hnv3, hnv4, hnv5, hnu6,
          and_false, false_and, or_false, false_or, or_assoc]
    · by_cases hv6 : v < 6
      · have hv_v : vert v hv' = hv ⟨v, hv6⟩ := dif_pos hv6
        rw [SimpleGraph.adj_comm, hv_v, hH_adj ⟨v, hv6⟩ u hu]
        dsimp only [extAdj4C1]
        have hnot_ge : ¬ (u ≥ 6 ∧ v ≥ 6) := by omega
        have hnot_le : ¬ (6 ≤ u ∧ 6 ≤ v) := by omega
        have hnu0 : u ≠ 0 := by omega
        have hnu1 : u ≠ 1 := by omega
        have hnu2 : u ≠ 2 := by omega
        have hnu3 : u ≠ 3 := by omega
        have hnu4 : u ≠ 4 := by omega
        have hnu5 : u ≠ 5 := by omega
        have hnv6 : ∀ m : ℕ, v ≠ 6 + m := fun m => by omega
        simp only [decide_eq_true_eq, hnot_ge, hnot_le, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          Bool.false_eq_true, hnu0, hnu1, hnu2, hnu3, hnu4, hnu5, hnv6,
          and_false, false_and, or_false, false_or, or_assoc]
      · have hv_u : vert u hu = outer ⟨u - 6, by omega⟩ := dif_neg hu6
        have hv_v : vert v hv' = outer ⟨v - 6, by omega⟩ := dif_neg hv6
        rw [hv_u, hv_v, ← hoadj ⟨u - 6, by omega⟩ ⟨v - 6, by omega⟩]
        unfold extAdj4C1
        have hge : u ≥ 6 ∧ v ≥ 6 := ⟨by omega, by omega⟩
        simp only [hge, and_self, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ((h | h) | h)
          · omega
          · omega
          · exact h
        · intro h; exact Or.inr h
  -- Count `degToH` and `degOut` for each `w : Fin nOut`
  have hdeg_sum_w : ∀ w : Fin nOut,
      degToH4C1 outerMap w.1 + degOut4C1 nOut outerAdj w.1 = (G.neighborFinset (outer w) ∩ (H ∪ W)).card := by
    intro w
    have hdisjHW : Disjoint (G.neighborFinset (outer w) ∩ H) (G.neighborFinset (outer w) ∩ W) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx1).2
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx2).2
      exact hdisj i j hj.symm
    rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisjHW]
    congr 1
    · -- `degToH4C1 outerMap w.1 = (G.neighborFinset (outer w) ∩ H).card`
      have hcardH : (G.neighborFinset (outer w) ∩ H).card =
          (Finset.univ.filter fun k : Fin 4 => outerMap k = w.1).card := by
        let idx : Fin 4 → Fin 6 := ![1, 3, 4, 5]
        have hidx_inj : Function.Injective idx := by decide
        refine Finset.card_bij (fun x hx => by
            have hxH := (Finset.mem_inter.mp hx).2
            have hxw : G.Adj (outer w) x := (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_inter.mp hx).1
            exact if x = hv 1 then 0 else if x = hv 3 then 1 else if x = hv 4 then 2 else 3) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxw_m, hxH⟩ := Finset.mem_inter.mp hx
          have hxw : G.Adj x (outer w) := ((SimpleGraph.mem_neighborFinset G _ _).mp hxw_m).symm
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxH
          have hiw := (hea_iff i.1 (6 + w.1) (by have := i.2; omega) (by have := w.2; omega)).mpr (by
            have h1 : vert i.1 (by have := i.2; omega) = hv i := dif_pos i.2
            have h2 : vert (6 + w.1) (by have := w.2; omega) = outer w := by
              dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
            rw [h1, h2]; exact hxw)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hne_i : ∀ a b : Fin 6, a ≠ b → hv a ≠ hv b := fun a b h heq => h (hhv_inj heq)
          fin_cases i
          · exfalso; unfold extAdj4C1 at hiw; simp at hiw; omega
          · change outerMap (if hv 1 = hv 1 then 0 else _) = w.1
            simp only [↓reduceIte]; unfold extAdj4C1 at hiw; simp at hiw; omega
          · exfalso; unfold extAdj4C1 at hiw; simp at hiw; omega
          · change outerMap (if hv 3 = hv 1 then 0 else if hv 3 = hv 3 then 1 else _) = w.1
            simp only [hne_i 3 1 (by decide), ↓reduceIte]; unfold extAdj4C1 at hiw; simp at hiw; omega
          · change outerMap (if hv 4 = hv 1 then 0 else if hv 4 = hv 3 then 1 else if hv 4 = hv 4 then 2 else 3) = w.1
            simp only [hne_i 4 1 (by decide), hne_i 4 3 (by decide), ↓reduceIte]; unfold extAdj4C1 at hiw; simp at hiw; omega
          · change outerMap (if hv 5 = hv 1 then 0 else if hv 5 = hv 3 then 1 else if hv 5 = hv 4 then 2 else 3) = w.1
            simp only [hne_i 5 1 (by decide), hne_i 5 3 (by decide), hne_i 5 4 (by decide), ↓reduceIte]
            unfold extAdj4C1 at hiw; simp at hiw; omega
        · intro x1 hx1 x2 hx2 heq
          obtain ⟨h1_m, h1H⟩ := Finset.mem_inter.mp hx1
          obtain ⟨h2_m, h2H⟩ := Finset.mem_inter.mp hx2
          have h1_adj : G.Adj x1 (outer w) := ((SimpleGraph.mem_neighborFinset G _ _).mp h1_m).symm
          have h2_adj : G.Adj x2 (outer w) := ((SimpleGraph.mem_neighborFinset G _ _).mp h2_m).symm
          obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp h1H
          obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp h2H
          have hin : ∀ i : Fin 6, G.Adj (hv i) (outer w) → i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
            intro i hadj
            have h' := (hea_iff i.1 (6 + w.1) (by have := i.2; omega) (by have := w.2; omega)).mpr (by
              have h1 : vert i.1 (by have := i.2; omega) = hv i := dif_pos i.2
              have h2 : vert (6 + w.1) (by have := w.2; omega) = outer w := by
                dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
              rw [h1, h2]; exact hadj)
            fin_cases i
            · exfalso; unfold extAdj4C1 at h'; simp at h'; omega
            · exact Or.inl rfl
            · exfalso; unfold extAdj4C1 at h'; simp at h'; omega
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          have hne_i : ∀ a b : Fin 6, a ≠ b → hv a ≠ hv b := fun a b h heq => h (hhv_inj heq)
          have h1in := hin i1 h1_adj
          have h2in := hin i2 h2_adj
          dsimp only at heq
          rcases h1in with rfl | rfl | rfl | rfl <;> rcases h2in with rfl | rfl | rfl | rfl
          all_goals
            first
            | rfl
            | (simp only [hne_i 3 1 (by decide), hne_i 4 1 (by decide), hne_i 4 3 (by decide),
                hne_i 5 1 (by decide), hne_i 5 3 (by decide), hne_i 5 4 (by decide), ↓reduceIte] at heq;
               exact absurd heq (by decide))
        · intro k hk
          have hmk : outerMap k = w.1 := (Finset.mem_filter.mp hk).2
          have hfin_w : (⟨outerMap k, hmap_lt k⟩ : Fin nOut) = w := Fin.ext hmk
          have hne_i : ∀ a b : Fin 6, a ≠ b → hv a ≠ hv b := fun a b h heq => h (hhv_inj heq)
          fin_cases k
          · refine ⟨hv 1, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              (by rw [← hfin_w]; exact hs0.symm), Finset.mem_image_of_mem hv (Finset.mem_univ 1)⟩, by simp⟩
          · refine ⟨hv 3, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              (by rw [← hfin_w]; exact hs1.symm), Finset.mem_image_of_mem hv (Finset.mem_univ 3)⟩,
              by simp [hne_i 3 1 (by decide)]⟩
          · refine ⟨hv 4, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              (by rw [← hfin_w]; exact hs2.symm), Finset.mem_image_of_mem hv (Finset.mem_univ 4)⟩,
              by simp [hne_i 4 1 (by decide), hne_i 4 3 (by decide)]⟩
          · refine ⟨hv 5, Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
              (by rw [← hfin_w]; exact hs3.symm), Finset.mem_image_of_mem hv (Finset.mem_univ 5)⟩,
              by simp [hne_i 5 1 (by decide), hne_i 5 3 (by decide), hne_i 5 4 (by decide)]⟩
      rw [hcardH, degToH4C1]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_four]
      simp [beq_iff_eq]
    · -- `degOut4C1 nOut outerAdj w.1 = (G.neighborFinset (outer w) ∩ W).card`
      unfold degOut4C1
      rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      refine Finset.card_bij (fun z hz =>
        outer ⟨z, (List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hz)).1)⟩) ?_ ?_ ?_
      · intro z hz
        have hz' := List.mem_filter.mp (List.mem_toFinset.mp hz)
        have hlt := List.mem_range.mp hz'.1
        exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr
          ((hoadj w ⟨z, hlt⟩).mp hz'.2), Finset.mem_image_of_mem outer (Finset.mem_univ _)⟩
      · intro z1 hz1 z2 hz2 heq
        exact congrArg Fin.val (houter_inj heq)
      · intro y hy
        obtain ⟨hy_adj, hyW⟩ := Finset.mem_inter.mp hy
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hyW
        exact ⟨z.1, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr z.2, (hoadj w z).mpr ((SimpleGraph.mem_neighborFinset G _ _).mp hy_adj)⟩), rfl⟩
  -- Prove `valid4C1 nOut outerMap outerAdj = true`!
  have hvalid : valid4C1 nOut outerMap outerAdj = true := by
    unfold valid4C1
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
      Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_⟩
    · intro w hw
      rw [hdeg_sum_w ⟨w, hw⟩]
      exact (Finset.card_le_card Finset.inter_subset_left).trans (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hΔ _)
    · intro u hu v hv'
      by_cases huv : extAdj4C1 outerMap outerAdj u v = true
      · right
        intro w hw
        by_contra hboth
        simp only [Bool.and_eq_false_iff, not_or, Bool.eq_false_iff, not_not, Bool.and_eq_true] at hboth
        have h1 := (hea_iff u v hu hv').mp huv
        have h2 := (hea_iff u w hu hw).mp hboth.1
        have h3 := (hea_iff v w hv' hw).mp hboth.2
        exact htf (vert u hu) (vert v hv') (vert w hw) h1 h3 h2
      · left; cases h : extAdj4C1 outerMap outerAdj u v <;> simp_all
  exact ⟨hvert_inj, hea_iff, hdeg_sum_w, hvalid⟩

/-- Unified engine for Subcase 4C-1 (`H = {a, b, c, d, a', c'}` with `a' ~ c'`, 11 edges,
parameterized over `P0`, `P1`, `P2` via `nOut`, `outer`, `outerMap`, `outerAdj`). -/
lemma color_cubic_4C1_unified (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    (htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    {hv : Fin 6 → V} (hhv_inj : Function.Injective hv)
    (he0 : G.Adj (hv 0) (hv 1)) (he1 : G.Adj (hv 1) (hv 2))
    (he2 : G.Adj (hv 2) (hv 3)) (he3 : G.Adj (hv 3) (hv 0))
    (he4 : G.Adj (hv 0) (hv 4)) (he5 : G.Adj (hv 2) (hv 5)) (he6 : G.Adj (hv 4) (hv 5))
    {nOut : ℕ} (outer : Fin nOut → V) (houter_inj : Function.Injective outer)
    (hdisj : ∀ (i : Fin 6) (w : Fin nOut), hv i ≠ outer w)
    (outerMap : Fin 4 → ℕ) (hmap_lt : ∀ k : Fin 4, outerMap k < nOut)
    (hs0 : G.Adj (hv 1) (outer ⟨outerMap 0, hmap_lt 0⟩))
    (hs1 : G.Adj (hv 3) (outer ⟨outerMap 1, hmap_lt 1⟩))
    (hs2 : G.Adj (hv 4) (outer ⟨outerMap 2, hmap_lt 2⟩))
    (hs3 : G.Adj (hv 5) (outer ⟨outerMap 3, hmap_lt 3⟩))
    (hN0 : G.neighborFinset (hv 0) = {hv 1, hv 3, hv 4})
    (hN1 : G.neighborFinset (hv 1) = {hv 0, hv 2, outer ⟨outerMap 0, hmap_lt 0⟩})
    (hN2 : G.neighborFinset (hv 2) = {hv 1, hv 3, hv 5})
    (hN3 : G.neighborFinset (hv 3) = {hv 2, hv 0, outer ⟨outerMap 1, hmap_lt 1⟩})
    (hN4 : G.neighborFinset (hv 4) = {hv 0, hv 5, outer ⟨outerMap 2, hmap_lt 2⟩})
    (hN5 : G.neighborFinset (hv 5) = {hv 2, hv 4, outer ⟨outerMap 3, hmap_lt 3⟩})
    (outerAdj : ℕ → ℕ → Bool)
    (hoadj : ∀ a b : Fin nOut, outerAdj a.1 b.1 = true ↔ G.Adj (outer a) (outer b))
    (ord ordInv : Fin 11 → Fin 11) (dOrd : Fin 11 → ℕ)
    (hcert : valid4C1 nOut outerMap outerAdj = true →
      checkCNCert (adj4C1 outerMap outerAdj) (caps4C1 nOut outerMap outerAdj) ord ordInv dOrd = true) :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  have hΔ : ∀ v : V, G.degree v ≤ 3 := fun v => le_of_eq (hreg v)
  let H : Finset V := Finset.univ.image hv
  let W : Finset V := Finset.univ.image outer
  let vert := vert4C1 hv outer
  obtain ⟨hvert_inj, hea_iff, hdeg_sum_w, hvalid⟩ :=
    extAdj4C1_props G hreg htf hhv_inj outer houter_inj hdisj outerMap hmap_lt
      hs0 hs1 hs2 hs3 hN0 hN1 hN2 hN3 hN4 hN5 outerAdj hoadj
  change ∀ u1 u2 (h1 : u1 < 6 + nOut) (h2 : u2 < 6 + nOut), vert u1 h1 = vert u2 h2 → u1 = u2 at hvert_inj
  change ∀ u v (hu : u < 6 + nOut) (hv' : v < 6 + nOut),
    extAdj4C1 outerMap outerAdj u v = true ↔ G.Adj (vert u hu) (vert v hv') at hea_iff
  change ∀ w : Fin nOut,
    degToH4C1 outerMap w.1 + degOut4C1 nOut outerAdj w.1 = (G.neighborFinset (outer w) ∩ (H ∪ W)).card at hdeg_sum_w
  -- Define the 11 edges `es : Fin 11 → G.edgeSet` and apply `extend_by_cn_cert`!
  obtain ⟨c₀, hc₀⟩ := color_outside_nonempty G hconn hΔ H ⟨hv 0, Finset.mem_image_of_mem hv (Finset.mem_univ 0)⟩
  let E_out : Finset G.edgeSet := edgesOutside G H
  let es : Fin 11 → G.edgeSet :=
    ![mkEdge G he0, mkEdge G he1, mkEdge G he2, mkEdge G he3,
      mkEdge G he4, mkEdge G he5, mkEdge G he6,
      mkEdge G hs0, mkEdge G hs1, mkEdge G hs2, mkEdge G hs3]
  have hes_ends : ∀ i : Fin 11,
      let (u, v) := edgeEnds4C1 outerMap i
      ∃ (hu : u < 6 + nOut) (hv' : v < 6 + nOut), (es i : Sym2 V) = s(vert u hu, vert v hv') := by
    intro i
    have hm0 := hmap_lt 0; have hm1 := hmap_lt 1; have hm2 := hmap_lt 2; have hm3 := hmap_lt 3
    fin_cases i
    · exact ⟨by omega, by omega, rfl⟩
    · exact ⟨by omega, by omega, rfl⟩
    · exact ⟨by omega, by omega, rfl⟩
    · exact ⟨by omega, by omega, rfl⟩
    · exact ⟨by omega, by omega, rfl⟩
    · exact ⟨by omega, by omega, rfl⟩
    · exact ⟨by omega, by omega, rfl⟩
    · refine ⟨by omega, by omega, ?_⟩
      dsimp [es, edgeEnds4C1, vert, vert4C1, mkEdge]; rw [dif_neg (by omega)]; congr 2; ext; dsimp; omega
    · refine ⟨by omega, by omega, ?_⟩
      dsimp [es, edgeEnds4C1, vert, vert4C1, mkEdge]; rw [dif_neg (by omega)]; congr 2; ext; dsimp; omega
    · refine ⟨by omega, by omega, ?_⟩
      dsimp [es, edgeEnds4C1, vert, vert4C1, mkEdge]; rw [dif_neg (by omega)]; congr 2; ext; dsimp; omega
    · refine ⟨by omega, by omega, ?_⟩
      dsimp [es, edgeEnds4C1, vert, vert4C1, mkEdge]; rw [dif_neg (by omega)]; congr 2; ext; dsimp; omega
  refine extend_by_cn_cert G hc₀ es ?_ ?_ (adj4C1 outerMap outerAdj) (caps4C1 nOut outerMap outerAdj)
      ord ordInv dOrd (hcert hvalid) ?_ ?_
  · -- Cover all edges of `G`
    intro e
    by_cases hout : e ∈ E_out
    · exact Or.inl hout
    · right; rw [mem_edgesOutside] at hout; push_neg at hout
      obtain ⟨x, hx_in, hxH⟩ := hout
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxH
      obtain ⟨y, hxy, heq⟩ := exists_adj_of_mem_edge G hx_in
      have hswap : ∀ {p q : V} (hpq : G.Adj p q), mkEdge G hpq.symm = mkEdge G hpq :=
        fun _ => Subtype.ext Sym2.eq_swap
      have hm : y ∈ G.neighborFinset (hv i) := (SimpleGraph.mem_neighborFinset G _ _).mpr hxy
      fin_cases i
      · change y ∈ G.neighborFinset (hv 0) at hm; rw [hN0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨0, heq⟩
        · exact ⟨3, heq.trans (hswap he3)⟩
        · exact ⟨4, heq⟩
      · change y ∈ G.neighborFinset (hv 1) at hm; rw [hN1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨0, heq.trans (hswap he0)⟩
        · exact ⟨1, heq⟩
        · exact ⟨7, heq⟩
      · change y ∈ G.neighborFinset (hv 2) at hm; rw [hN2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨1, heq.trans (hswap he1)⟩
        · exact ⟨2, heq⟩
        · exact ⟨5, heq⟩
      · change y ∈ G.neighborFinset (hv 3) at hm; rw [hN3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨2, heq.trans (hswap he2)⟩
        · exact ⟨3, heq⟩
        · exact ⟨8, heq⟩
      · change y ∈ G.neighborFinset (hv 4) at hm; rw [hN4] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨4, heq.trans (hswap he4)⟩
        · exact ⟨6, heq⟩
        · exact ⟨9, heq⟩
      · change y ∈ G.neighborFinset (hv 5) at hm; rw [hN5] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨5, heq.trans (hswap he5)⟩
        · exact ⟨6, heq.trans (hswap he6)⟩
        · exact ⟨10, heq⟩
  · -- `es i ∉ E_out`
    intro i hi
    rw [mem_edgesOutside] at hi
    fin_cases i <;> simp only [es, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hi
    · exact hi (hv 0) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 0))
    · exact hi (hv 1) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 1))
    · exact hi (hv 2) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 2))
    · exact hi (hv 3) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 3))
    · exact hi (hv 0) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 0))
    · exact hi (hv 2) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 2))
    · exact hi (hv 4) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 4))
    · exact hi (hv 1) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 1))
    · exact hi (hv 3) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 3))
    · exact hi (hv 4) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 4))
    · exact hi (hv 5) (by simp [mkEdge]) (Finset.mem_image_of_mem hv (Finset.mem_univ 5))
  · -- `EdgesConflict G (es i) (es j) → adj4C1 outerMap outerAdj i j = true`
    intro i j hconf
    have hne : i ≠ j := fun h => hconf.1 (congrArg es h)
    have hne_b : (i == j) = false := beq_false_of_ne hne
    obtain ⟨hu1, hv1, he1_eq⟩ := hes_ends i
    obtain ⟨hu2, hv2, he2_eq⟩ := hes_ends j
    obtain ⟨_, x, hx, y, hy, hxy⟩ := hconf
    rw [he1_eq, Sym2.mem_iff] at hx
    rw [he2_eq, Sym2.mem_iff] at hy
    unfold adj4C1
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h | h
    · left; left; left; left; left; left; left; exact hvert_inj _ _ hu1 hu2 h
    · left; left; left; right; exact (hea_iff _ _ hu1 hu2).mpr h
    · left; left; left; left; left; left; right; exact hvert_inj _ _ hu1 hv2 h
    · left; left; right; exact (hea_iff _ _ hu1 hv2).mpr h
    · left; left; left; left; left; right; exact hvert_inj _ _ hv1 hu2 h
    · left; right; exact (hea_iff _ _ hv1 hu2).mpr h
    · left; left; left; left; right; exact hvert_inj _ _ hv1 hv2 h
    · right; exact (hea_iff _ _ hv1 hv2).mpr h
  · -- Forbidden-colour bound: `card (E_out.filter (EdgesConflict G (es i))) + caps4C1 ≤ 9`!
    intro i
    have hx6 : (edgeEnds4C1 outerMap i).1 < 6 := edgeEnds4C1_fst_lt outerMap i
    have hy_case : (i.1 < 7 ∧ (edgeEnds4C1 outerMap i).2 < 6) ∨
        (¬ i.1 < 7 ∧ 6 ≤ (edgeEnds4C1 outerMap i).2 ∧ (edgeEnds4C1 outerMap i).2 - 6 < nOut) :=
      edgeEnds4C1_snd_cases outerMap hmap_lt i
    obtain ⟨hx_lt, hy_lt, he_eq⟩ := hes_ends i
    let xN := (edgeEnds4C1 outerMap i).1
    let yN := (edgeEnds4C1 outerMap i).2
    have hxy_adj : G.Adj (vert xN hx_lt) (vert yN hy_lt) := by
      have h := (es i).2; rw [he_eq] at h; exact h
    have hes_mk : es i = mkEdge G hxy_adj := Subtype.ext he_eq
    -- Compute `rem4C1 w = (G.neighborFinset (outer w) \ (H ∪ W)).card`!
    have hrem_eq : ∀ w : Fin nOut,
        rem4C1 nOut outerMap outerAdj w.1 = (G.neighborFinset (outer w) \ (H ∪ W)).card := by
      intro w
      unfold rem4C1
      rw [hdeg_sum_w w]
      have htot := Finset.card_sdiff_add_card_inter (G.neighborFinset (outer w)) (H ∪ W)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg (outer w)] at htot
      omega
    -- Partition `E_out.filter (EdgesConflict G (es i))` into 3 parts matching `oeCnt`, `remSum`, `extra`!
    let inS : ℕ → Bool := fun w =>
      if i.1 < 7 then extAdj4C1 outerMap outerAdj xN (6 + w) || extAdj4C1 outerMap outerAdj yN (6 + w)
      else extAdj4C1 outerMap outerAdj xN (6 + w) || (6 + w == yN) || extAdj4C1 outerMap outerAdj yN (6 + w)
    let E_WW : Finset G.edgeSet :=
      (((outerPairs nOut).filter fun p => outerAdj p.1 p.2 && (inS p.1 || inS p.2)).toFinset).biUnion
        (fun p => if h1 : p.1 < nOut then if h2 : p.2 < nOut then
            if h3 : G.Adj (outer ⟨p.1, h1⟩) (outer ⟨p.2, h2⟩)
            then {mkEdge G h3} else ∅ else ∅ else ∅)
    let E_WR : Finset G.edgeSet :=
      (((List.range nOut).filter inS).toFinset).biUnion
        (fun w => if hw : w < nOut then
            (G.neighborFinset (outer ⟨w, hw⟩) \ (H ∪ W)).biUnion (fun z =>
              if h : G.Adj (outer ⟨w, hw⟩) z then {mkEdge G h} else ∅)
          else ∅)
    let E_RR : Finset G.edgeSet :=
      if hge : ¬ i.1 < 7 then
        let w₀ : Fin nOut := ⟨yN - 6, hy_case.elim (fun h => (hge h.1).elim) (fun h => h.2.2)⟩
        (G.neighborFinset (outer w₀) \ (H ∪ W)).biUnion (fun z =>
          if h : G.Adj (outer w₀) z then (incEdges G z).erase (mkEdge G h) else ∅)
      else ∅
    have hsub : E_out.filter (fun f => EdgesConflict G (es i) f) ⊆ E_WW ∪ (E_WR ∪ E_RR) := by
      intro f hf
      obtain ⟨hf_out, hconf⟩ := Finset.mem_filter.mp hf
      rw [hes_mk] at hconf
      obtain ⟨z, hz, hfz⟩ := conflict_mem_inc_union G hxy_adj hconf
      have hzH : z ∉ H := (mem_edgesOutside G).mp hf_out z ((mem_incEdges G).mp hfz)
      obtain ⟨z', hzz', hfeq⟩ := exists_adj_of_mem_edge G ((mem_incEdges G).mp hfz)
      have hz'H : z' ∉ H := (mem_edgesOutside G).mp hf_out z' (by rw [hfeq]; simp [mkEdge])
      -- Helper: any neighbour of `hv k` outside `H` is in `W`!
      have hH_nbr_W : ∀ (k : Fin 6) (v : V), G.Adj (hv k) v → v ∉ H → ∃ w : Fin nOut, v = outer w := by
        intro k v hkv hvH
        have hm := (SimpleGraph.mem_neighborFinset G _ _).mpr hkv
        fin_cases k
        · change v ∈ G.neighborFinset (hv 0) at hm; rw [hN0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
        · change v ∈ G.neighborFinset (hv 1) at hm; rw [hN1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
          · exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
          · exact ⟨⟨outerMap 0, hmap_lt 0⟩, rfl⟩
        · change v ∈ G.neighborFinset (hv 2) at hm; rw [hN2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
        · change v ∈ G.neighborFinset (hv 3) at hm; rw [hN3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
          · exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
          · exact ⟨⟨outerMap 1, hmap_lt 1⟩, rfl⟩
        · change v ∈ G.neighborFinset (hv 4) at hm; rw [hN4] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
          · exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
          · exact ⟨⟨outerMap 2, hmap_lt 2⟩, rfl⟩
        · change v ∈ G.neighborFinset (hv 5) at hm; rw [hN5] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
          · exact (hvH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
          · exact ⟨⟨outerMap 3, hmap_lt 3⟩, rfl⟩
      -- Helper: if `z = outer w` with `inS w.1 = true`, then `f ∈ E_WW ∪ E_WR`!
      have hmem_WW_WR : ∀ w : Fin nOut, z = outer w → inS w.1 = true → f ∈ E_WW ∪ (E_WR ∪ E_RR) := by
        intro w hzw hwin
        subst hzw
        by_cases hz'W : z' ∈ W
        · obtain ⟨w', _, rfl⟩ := Finset.mem_image.mp hz'W
          have hne : w ≠ w' := fun h => hzz'.ne (congrArg outer h)
          refine Finset.mem_union_left _ ?_
          have hmem_pair : ∀ (a b : Fin nOut), a.1 < b.1 → ∀ (hadj : G.Adj (outer a) (outer b)),
              (inS a.1 || inS b.1) = true → mkEdge G hadj ∈ E_WW := by
            intro a b hab hadj hor
            refine Finset.mem_biUnion.mpr ⟨(a.1, b.1), ?_, ?_⟩
            · rw [List.mem_toFinset, List.mem_filter]
              refine ⟨?_, by simp [(hoadj a b).mpr hadj, hor]⟩
              unfold outerPairs
              rw [List.mem_flatMap]
              refine ⟨a.1, List.mem_range.mpr a.2, List.mem_map.mpr
                ⟨b.1, List.mem_filter.mpr ⟨List.mem_range.mpr b.2, decide_eq_true hab⟩, rfl⟩⟩
            · dsimp only; rw [dif_pos a.2, dif_pos b.2, dif_pos hadj]; exact Finset.mem_singleton_self _
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · rw [hfeq]; exact hmem_pair w w' hlt hzz' (by simp [hwin])
          · have hswap : f = mkEdge G hzz'.symm := hfeq.trans (Subtype.ext Sym2.eq_swap)
            rw [hswap]; exact hmem_pair w' w hgt hzz'.symm (by simp [hwin])
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          refine Finset.mem_biUnion.mpr ⟨w.1, List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨List.mem_range.mpr w.2, hwin⟩), ?_⟩
          rw [dif_pos w.2]
          refine Finset.mem_biUnion.mpr ⟨z', Finset.mem_sdiff.mpr
            ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hzz', fun h => (Finset.mem_union.mp h).elim hz'H hz'W⟩, ?_⟩
          rw [dif_pos hzz', hfeq]; exact Finset.mem_singleton_self _
      -- Dispatch on `hz : z = vert xN ∨ z = vert yN ∨ G.Adj (vert xN) z ∨ G.Adj (vert yN) z`
      have hvx : vert xN hx_lt = hv ⟨xN, hx6⟩ := dif_pos hx6
      rcases hz with rfl | rfl | hxz | hyz
      · exact (hzH (by rw [hvx]; exact Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
      · rcases hy_case with ⟨_, hy6⟩ | ⟨hge, hyge, hylt⟩
        · exact (hzH (by dsimp only [vert, vert4C1]; rw [dif_pos hy6]; exact Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
        · let w₀ : Fin nOut := ⟨yN - 6, hylt⟩
          have hvy : vert yN hy_lt = outer w₀ := dif_neg (by omega)
          exact hmem_WW_WR w₀ hvy (by
            dsimp only [inS]; rw [if_neg hge]
            have heq : (6 + w₀.1 == yN) = true := beq_iff_eq.mpr (by dsimp [w₀]; omega)
            simp [heq])
      · rw [hvx] at hxz
        obtain ⟨w, rfl⟩ := hH_nbr_W ⟨xN, hx6⟩ z hxz hzH
        have hea : extAdj4C1 outerMap outerAdj xN (6 + w.1) = true :=
          (hea_iff xN (6 + w.1) hx_lt (by have := w.2; omega)).mpr (by
            rw [hvx]; have hwv : vert (6 + w.1) (by have := w.2; omega) = outer w := by
              dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
            rw [hwv]; exact hxz)
        exact hmem_WW_WR w rfl (by dsimp [inS]; split_ifs <;> simp [hea])
      · rcases hy_case with ⟨hi7, hy6⟩ | ⟨hge, hyge, hylt⟩
        · have hvy : vert yN hy_lt = hv ⟨yN, hy6⟩ := dif_pos hy6
          rw [hvy] at hyz
          obtain ⟨w, rfl⟩ := hH_nbr_W ⟨yN, hy6⟩ z hyz hzH
          have hea : extAdj4C1 outerMap outerAdj yN (6 + w.1) = true :=
            (hea_iff yN (6 + w.1) hy_lt (by have := w.2; omega)).mpr (by
              rw [hvy]; have hwv : vert (6 + w.1) (by have := w.2; omega) = outer w := by
                dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
              rw [hwv]; exact hyz)
          exact hmem_WW_WR w rfl (by dsimp [inS]; rw [if_pos hi7]; simp [hea])
        · let w₀ : Fin nOut := ⟨yN - 6, hylt⟩
          have hvy : vert yN hy_lt = outer w₀ := dif_neg (by omega)
          rw [hvy] at hyz
          by_cases hzW : z ∈ W
          · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hzW
            have hea : extAdj4C1 outerMap outerAdj yN (6 + w.1) = true :=
              (hea_iff yN (6 + w.1) hy_lt (by have := w.2; omega)).mpr (by
                rw [hvy]; have hwv : vert (6 + w.1) (by have := w.2; omega) = outer w := by
                  dsimp [vert, vert4C1]; rw [dif_neg (by omega)]; congr 1; ext; dsimp; omega
                rw [hwv]; exact hyz)
            exact hmem_WW_WR w rfl (by dsimp [inS]; rw [if_neg hge]; simp [hea])
          · by_cases hfeq_yz : f = mkEdge G hyz
            · -- `f = s(outer w₀, z)` belongs to `E_WR` at `w₀`!
              refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
              have hwin : inS w₀.1 = true := by
                dsimp only [inS]; rw [if_neg hge]
                have heq : (6 + w₀.1 == yN) = true := beq_iff_eq.mpr (by dsimp [w₀]; omega)
                simp [heq]
              refine Finset.mem_biUnion.mpr ⟨w₀.1, List.mem_toFinset.mpr
                (List.mem_filter.mpr ⟨List.mem_range.mpr w₀.2, hwin⟩), ?_⟩
              rw [dif_pos w₀.2]
              refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr
                ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hyz, fun h => (Finset.mem_union.mp h).elim hzH hzW⟩, ?_⟩
              rw [dif_pos hyz, hfeq_yz]; exact Finset.mem_singleton_self _
            · -- `f ≠ s(outer w₀, z)` belongs to `E_RR` at `z`!
              refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
              dsimp only [E_RR]
              rw [dif_pos hge]
              refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr
                ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hyz, fun h => (Finset.mem_union.mp h).elim hzH hzW⟩, ?_⟩
              rw [dif_pos hyz]
              exact Finset.mem_erase.mpr ⟨hfeq_yz, hfz⟩
    -- Bound the cardinalities of `E_WW`, `E_WR`, `E_RR`!
    have hc_WW : E_WW.card ≤
        ((outerPairs nOut).filter fun p => outerAdj p.1 p.2 && (inS p.1 || inS p.2)).length := by
      calc E_WW.card
          ≤ ∑ p ∈ ((outerPairs nOut).filter fun p => outerAdj p.1 p.2 && (inS p.1 || inS p.2)).toFinset,
              (if h1 : p.1 < nOut then if h2 : p.2 < nOut then
                 if h3 : G.Adj (outer ⟨p.1, h1⟩) (outer ⟨p.2, h2⟩)
                 then ({mkEdge G h3} : Finset G.edgeSet) else ∅ else ∅ else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ ((outerPairs nOut).filter fun p => outerAdj p.1 p.2 && (inS p.1 || inS p.2)).toFinset, 1 := by
            refine Finset.sum_le_sum fun p _ => ?_; split_ifs <;> simp
        _ = (((outerPairs nOut).filter fun p => outerAdj p.1 p.2 && (inS p.1 || inS p.2)).toFinset).card := by simp
        _ ≤ ((outerPairs nOut).filter fun p => outerAdj p.1 p.2 && (inS p.1 || inS p.2)).length :=
            List.toFinset_card_le _
    have hc_WR : E_WR.card ≤
        (((List.range nOut).filter inS).map fun w => rem4C1 nOut outerMap outerAdj w).sum := by
      have hnd : ((List.range nOut).filter inS).Nodup := List.Nodup.filter _ List.nodup_range
      calc E_WR.card
          ≤ ∑ w ∈ ((List.range nOut).filter inS).toFinset,
              (if hw : w < nOut then
                (G.neighborFinset (outer ⟨w, hw⟩) \ (H ∪ W)).biUnion (fun z =>
                  if h : G.Adj (outer ⟨w, hw⟩) z then ({mkEdge G h} : Finset G.edgeSet) else ∅)
               else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ w ∈ ((List.range nOut).filter inS).toFinset, rem4C1 nOut outerMap outerAdj w := by
            refine Finset.sum_le_sum fun w hw => ?_
            have hlt : w < nOut := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).1
            rw [dif_pos hlt, hrem_eq ⟨w, hlt⟩]
            calc ((G.neighborFinset (outer ⟨w, hlt⟩) \ (H ∪ W)).biUnion _).card
                ≤ ∑ z ∈ G.neighborFinset (outer ⟨w, hlt⟩) \ (H ∪ W),
                    (if h : G.Adj (outer ⟨w, hlt⟩) z then ({mkEdge G h} : Finset G.edgeSet) else ∅).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _z ∈ G.neighborFinset (outer ⟨w, hlt⟩) \ (H ∪ W), 1 :=
                  Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
              _ = (G.neighborFinset (outer ⟨w, hlt⟩) \ (H ∪ W)).card := by simp
        _ = (((List.range nOut).filter inS).map fun w => rem4C1 nOut outerMap outerAdj w).sum := by
            rw [List.sum_toFinset _ hnd]
    have hc_RR : E_RR.card ≤ if i.1 < 7 then 0 else 2 * rem4C1 nOut outerMap outerAdj (yN - 6) := by
      by_cases hi7 : i.1 < 7
      · simp [E_RR, hi7]
      · simp only [E_RR, hi7, not_false_eq_true, ↓reduceDIte, ↓reduceIte]
        have hylt : yN - 6 < nOut := hy_case.elim (fun h => (hi7 h.1).elim) (fun h => h.2.2)
        let w₀ : Fin nOut := ⟨yN - 6, hylt⟩
        rw [hrem_eq w₀]
        calc ((G.neighborFinset (outer w₀) \ (H ∪ W)).biUnion _).card
            ≤ ∑ z ∈ G.neighborFinset (outer w₀) \ (H ∪ W),
                (if h : G.Adj (outer w₀) z then (incEdges G z).erase (mkEdge G h) else ∅).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ G.neighborFinset (outer w₀) \ (H ∪ W), 2 := by
              refine Finset.sum_le_sum fun z hz => ?_
              have hadj : G.Adj (outer w₀) z :=
                (SimpleGraph.mem_neighborFinset G _ _).mp (Finset.mem_sdiff.mp hz).1
              rw [dif_pos hadj]
              have hmem : mkEdge G hadj ∈ incEdges G z := (mem_incEdges G).mpr (by simp [mkEdge])
              rw [Finset.card_erase_of_mem hmem, card_incEdges]; have := hΔ z; omega
          _ = 2 * (G.neighborFinset (outer w₀) \ (H ∪ W)).card := by simp [mul_comm]
    have hle := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le E_WW (E_WR ∪ E_RR)
    have hu2 := Finset.card_union_le E_WR E_RR
    have hcap_def : caps4C1 nOut outerMap outerAdj i =
        9 - (((outerPairs nOut).filter fun p => outerAdj p.1 p.2 && (inS p.1 || inS p.2)).length +
             (((List.range nOut).filter inS).map fun w => rem4C1 nOut outerMap outerAdj w).sum +
             if i.1 < 7 then 0 else 2 * rem4C1 nOut outerMap outerAdj (yN - 6)) := rfl
    rw [hcap_def]
    have hcard_le_6 : (E_out.filter (fun f => EdgesConflict G (es i) f)).card ≤ 6 := by
      clear E_WW E_WR E_RR hsub hc_WW hc_WR hc_RR hle hu1 hu2 hcap_def inS hrem_eq hvalid
      rw [hes_mk]
      have hdeg_out_le1 : ∀ k : Fin 6, (G.neighborFinset (hv k) \ H).card ≤ 1 := by
        intro k; fin_cases k
        · change (G.neighborFinset (hv 0) \ H).card ≤ 1
          rw [hN0]; have : ({hv 1, hv 3, hv 4} : Finset V) \ H = ∅ := by
            ext z; simp [H]; rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
          rw [this]; simp
        · change (G.neighborFinset (hv 1) \ H).card ≤ 1
          rw [hN1]; have : ({hv 0, hv 2, outer ⟨outerMap 0, hmap_lt 0⟩} : Finset V) \ H ⊆ {outer ⟨outerMap 0, hmap_lt 0⟩} := by
            intro z hz; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz.1 with rfl | rfl | rfl
            · exact (hz.2 (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · exact (hz.2 (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · rfl
          exact (Finset.card_le_card this).trans (by simp)
        · change (G.neighborFinset (hv 2) \ H).card ≤ 1
          rw [hN2]; have : ({hv 1, hv 3, hv 5} : Finset V) \ H = ∅ := by
            ext z; simp [H]; rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
          rw [this]; simp
        · change (G.neighborFinset (hv 3) \ H).card ≤ 1
          rw [hN3]; have : ({hv 2, hv 0, outer ⟨outerMap 1, hmap_lt 1⟩} : Finset V) \ H ⊆ {outer ⟨outerMap 1, hmap_lt 1⟩} := by
            intro z hz; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz.1 with rfl | rfl | rfl
            · exact (hz.2 (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · exact (hz.2 (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · rfl
          exact (Finset.card_le_card this).trans (by simp)
        · change (G.neighborFinset (hv 4) \ H).card ≤ 1
          rw [hN4]; have : ({hv 0, hv 5, outer ⟨outerMap 2, hmap_lt 2⟩} : Finset V) \ H ⊆ {outer ⟨outerMap 2, hmap_lt 2⟩} := by
            intro z hz; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz.1 with rfl | rfl | rfl
            · exact (hz.2 (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · exact (hz.2 (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · rfl
          exact (Finset.card_le_card this).trans (by simp)
        · change (G.neighborFinset (hv 5) \ H).card ≤ 1
          rw [hN5]; have : ({hv 2, hv 4, outer ⟨outerMap 3, hmap_lt 3⟩} : Finset V) \ H ⊆ {outer ⟨outerMap 3, hmap_lt 3⟩} := by
            intro z hz; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz.1 with rfl | rfl | rfl
            · exact (hz.2 (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · exact (hz.2 (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · rfl
          exact (Finset.card_le_card this).trans (by simp)
      have htrans : ∀ v₁ v₂ : V, v₁ = v₂ → (G.neighborFinset v₁ \ H).card ≤ 1 → (G.neighborFinset v₂ \ H).card ≤ 1 :=
        fun _ _ heq h => heq ▸ h
      rcases hy_case with ⟨_, hy6⟩ | ⟨hge, hyge, hylt⟩
      · have hvx' : vert xN hx_lt ∈ H := by dsimp only [vert, vert4C1]; rw [dif_pos hx6]; exact Finset.mem_image_of_mem hv (Finset.mem_univ _)
        have hvy' : vert yN hy_lt ∈ H := by dsimp only [vert, vert4C1]; rw [dif_pos hy6]; exact Finset.mem_image_of_mem hv (Finset.mem_univ _)
        have hsub_i := out_conflicts_internal_subset G hvx' hvy' hxy_adj
        have h2nbr : ((G.neighborFinset (vert xN hx_lt) ∪ G.neighborFinset (vert yN hy_lt)) \ H).card ≤ 2 := by
          have h1 : (G.neighborFinset (vert xN hx_lt) \ H).card ≤ 1 :=
            htrans (hv ⟨xN, hx6⟩) (vert xN hx_lt) (by dsimp [vert, vert4C1]; rw [dif_pos hx6]) (hdeg_out_le1 ⟨xN, hx6⟩)
          have h2 : (G.neighborFinset (vert yN hy_lt) \ H).card ≤ 1 :=
            htrans (hv ⟨yN, hy6⟩) (vert yN hy_lt) (by dsimp [vert, vert4C1]; rw [dif_pos hy6]) (hdeg_out_le1 ⟨yN, hy6⟩)
          rw [Finset.union_sdiff_distrib]
          exact (Finset.card_union_le _ _).trans (by omega)
        calc (E_out.filter (fun f => EdgesConflict G (mkEdge G hxy_adj) f)).card
            ≤ (((G.neighborFinset (vert xN hx_lt) ∪ G.neighborFinset (vert yN hy_lt)) \ H).biUnion
                (fun w => incEdges G w ∩ edgesOutside G H)).card := Finset.card_le_card hsub_i
          _ ≤ ∑ w ∈ (G.neighborFinset (vert xN hx_lt) ∪ G.neighborFinset (vert yN hy_lt)) \ H,
                (incEdges G w ∩ edgesOutside G H).card := Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ (G.neighborFinset (vert xN hx_lt) ∪ G.neighborFinset (vert yN hy_lt)) \ H, 3 :=
              Finset.sum_le_sum fun w _ => (Finset.card_le_card Finset.inter_subset_left).trans
                (by rw [card_incEdges]; exact hΔ w)
          _ ≤ 6 := by simp; omega
      · have hvx' : vert xN hx_lt ∈ H := by dsimp only [vert, vert4C1]; rw [dif_pos hx6]; exact Finset.mem_image_of_mem hv (Finset.mem_univ _)
        have hvy' : vert yN hy_lt ∉ H := by
          dsimp only [vert, vert4C1]; rw [dif_neg (by omega)]; intro h
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h; exact hdisj k _ hk
        have hx_only : ∀ z, G.Adj (vert xN hx_lt) z → z ∉ H → z = vert yN hy_lt := by
          intro z hxz hzH
          have hv_eq : vert xN hx_lt = hv ⟨xN, hx6⟩ := by dsimp [vert, vert4C1]; exact dif_pos hx6
          have hvy_eq : vert yN hy_lt = outer ⟨yN - 6, hylt⟩ := by dsimp [vert, vert4C1]; exact dif_neg (by omega)
          rw [hv_eq] at hxz
          have hm := (SimpleGraph.mem_neighborFinset G _ _).mpr hxz
          rcases edgeEnds4C1_ge7 outerMap i hge with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
          · have hfx : (⟨xN, hx6⟩ : Fin 6) = 1 := Fin.ext hx1
            rw [hfx, hN1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (hzH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · exact (hzH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · rw [hvy_eq]; congr 1; ext; dsimp [yN]; omega
          · have hfx : (⟨xN, hx6⟩ : Fin 6) = 3 := Fin.ext hx1
            rw [hfx, hN3] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (hzH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · exact (hzH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · rw [hvy_eq]; congr 1; ext; dsimp [yN]; omega
          · have hfx : (⟨xN, hx6⟩ : Fin 6) = 4 := Fin.ext hx1
            rw [hfx, hN4] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (hzH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · exact (hzH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · rw [hvy_eq]; congr 1; ext; dsimp [yN]; omega
          · have hfx : (⟨xN, hx6⟩ : Fin 6) = 5 := Fin.ext hx1
            rw [hfx, hN5] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl
            · exact (hzH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · exact (hzH (Finset.mem_image_of_mem hv (Finset.mem_univ _))).elim
            · rw [hvy_eq]; congr 1; ext; dsimp [yN]; omega
        have := card_out_conflicts_spoke_le G hΔ hvx' hvy' hxy_adj hx_only
        dsimp only [E_out]; omega
    dsimp only [E_out] at hle hcard_le_6; omega

/-- Subcase 4C-1 dispatcher: given `a', b', c', d'` distinct with `G.Adj a' c'`, dispatches to P0/P1/P2. -/
lemma color_cubic_4C1 (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    (htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    {a b c d a' b' c' d' : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (haa' : G.Adj a a') (hbb' : G.Adj b b') (hcc' : G.Adj c c') (hdd' : G.Adj d d')
    (ha'c' : G.Adj a' c')
    (haN : G.neighborFinset a = {b, d, a'}) (hbN : G.neighborFinset b = {c, a, b'})
    (hcN : G.neighborFinset c = {d, b, c'}) (hdN : G.neighborFinset d = {a, c, d'})
    (hH_inj : Function.Injective (![a, b, c, d, a', c'] : Fin 6 → V))
    (hb'_out : ∀ i : Fin 6, (![a, b, c, d, a', c'] : Fin 6 → V) i ≠ b')
    (hd'_out : ∀ i : Fin 6, (![a, b, c, d, a', c'] : Fin 6 → V) i ≠ d')
    (hb'd' : b' ≠ d') :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  let hv : Fin 6 → V := ![a, b, c, d, a', c']
  have ha_ne_c' : a ≠ c' := fun h => by
    have := hH_inj (show hv 0 = hv 5 from h); exact absurd this (by decide)
  have hc_ne_a' : c ≠ a' := fun h => by
    have := hH_inj (show hv 2 = hv 4 from h); exact absurd this (by decide)
  obtain ⟨u, ha'u, hua, huc', ha'N⟩ := exists_third_nbr G (hreg a') haa'.symm ha'c' ha_ne_c'
  obtain ⟨w, hc'w, hwc, hwa', hc'N⟩ := exists_third_nbr G (hreg c') hcc'.symm ha'c'.symm hc_ne_a'
  have hu_out : ∀ i : Fin 6, hv i ≠ u := by
    intro i hi; fin_cases i
    · change a = u at hi; exact hua hi.symm
    · change b = u at hi; exact htf a b a' hab (hi ▸ ha'u.symm) haa'
    · change c = u at hi
      have hm : a' ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c a').mpr (hi ▸ ha'u.symm)
      rw [hcN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · exact absurd (hH_inj (show hv 4 = hv 3 from h1)) (by decide)
      · exact absurd (hH_inj (show hv 4 = hv 1 from h2)) (by decide)
      · exact absurd (hH_inj (show hv 4 = hv 5 from h3)) (by decide)
    · change d = u at hi; exact htf a d a' hda.symm (hi ▸ ha'u.symm) haa'
    · change a' = u at hi; exact ha'u.ne hi
    · change c' = u at hi; exact huc' hi.symm
  have hw_out : ∀ i : Fin 6, hv i ≠ w := by
    intro i hi; fin_cases i
    · change a = w at hi
      have hm : c' ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a c').mpr (hi ▸ hc'w.symm)
      rw [haN] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3
      · exact absurd (hH_inj (show hv 5 = hv 1 from h1)) (by decide)
      · exact absurd (hH_inj (show hv 5 = hv 3 from h2)) (by decide)
      · exact absurd (hH_inj (show hv 5 = hv 4 from h3)) (by decide)
    · change b = w at hi; exact htf c b c' hbc.symm (hi ▸ hc'w.symm) hcc'
    · change c = w at hi; exact hwc hi.symm
    · change d = w at hi; exact htf c d c' hcd (hi ▸ hc'w.symm) hcc'
    · change a' = w at hi; exact hwa' hi.symm
    · change c' = w at hi; exact hc'w.ne hi
  have huw : u ≠ w := fun h => htf a' c' u ha'c' (h ▸ hc'w) ha'u
  -- Helper: run P2 when `u = b' ∧ w = d'` (up to symmetries `b ↔ d` and `(a,a',u) ↔ (c,c',w)`)
  have hrun_P2 : ∀ (hv' : Fin 6 → V), Function.Injective hv' →
      G.Adj (hv' 0) (hv' 1) → G.Adj (hv' 1) (hv' 2) → G.Adj (hv' 2) (hv' 3) → G.Adj (hv' 3) (hv' 0) →
      G.Adj (hv' 0) (hv' 4) → G.Adj (hv' 2) (hv' 5) → G.Adj (hv' 4) (hv' 5) →
      ∀ (o0 o1 : V), o0 ≠ o1 → (∀ i, hv' i ≠ o0) → (∀ i, hv' i ≠ o1) →
      G.Adj (hv' 1) o0 → G.Adj (hv' 3) o1 → G.Adj (hv' 4) o0 → G.Adj (hv' 5) o1 →
      G.neighborFinset (hv' 0) = {hv' 1, hv' 3, hv' 4} →
      G.neighborFinset (hv' 1) = {hv' 0, hv' 2, o0} →
      G.neighborFinset (hv' 2) = {hv' 1, hv' 3, hv' 5} →
      G.neighborFinset (hv' 3) = {hv' 2, hv' 0, o1} →
      G.neighborFinset (hv' 4) = {hv' 0, hv' 5, o0} →
      G.neighborFinset (hv' 5) = {hv' 2, hv' 4, o1} →
      ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
    intro hv' hinj' e0 e1 e2 e3 e4 e5 e6 o0 o1 ho01 ho0 ho1 s0 s1 s2 s3 N0 N1 N2 N3 N4 N5
    let outer : Fin 2 → V := ![o0, o1]
    have hoinj : Function.Injective outer := by
      intro x y hxy; fin_cases x <;> fin_cases y
      · rfl
      · exact absurd (show o0 = o1 from hxy) ho01
      · exact absurd (show o1 = o0 from hxy) ho01.symm
      · rfl
    have hdisj : ∀ (i : Fin 6) (k : Fin 2), hv' i ≠ outer k := by
      intro i k; fin_cases k
      · exact ho0 i
      · exact ho1 i
    let m : Fin 2 := ⟨if G.Adj o0 o1 then 1 else 0, by split_ifs <;> omega⟩
    have hlt2 : ∀ k : Fin 4, omapP2 k < 2 := by intro k; fin_cases k <;> decide
    refine color_cubic_4C1_unified G hconn hreg htf hinj' e0 e1 e2 e3 e4 e5 e6 outer hoinj hdisj
      omapP2 hlt2
      (show G.Adj (hv' 1) (outer ⟨omapP2 0, hlt2 0⟩) from s0)
      (show G.Adj (hv' 3) (outer ⟨omapP2 1, hlt2 1⟩) from s1)
      (show G.Adj (hv' 4) (outer ⟨omapP2 2, hlt2 2⟩) from s2)
      (show G.Adj (hv' 5) (outer ⟨omapP2 3, hlt2 3⟩) from s3)
      N0
      (show G.neighborFinset (hv' 1) = {hv' 0, hv' 2, outer ⟨omapP2 0, hlt2 0⟩} from N1)
      N2
      (show G.neighborFinset (hv' 3) = {hv' 2, hv' 0, outer ⟨omapP2 1, hlt2 1⟩} from N3)
      (show G.neighborFinset (hv' 4) = {hv' 0, hv' 5, outer ⟨omapP2 2, hlt2 2⟩} from N4)
      (show G.neighborFinset (hv' 5) = {hv' 2, hv' 4, outer ⟨omapP2 3, hlt2 3⟩} from N5)
      (oadjP2 m) ?_
      (ordP2 m.1) (ordInvP2 m.1) (dP2 m.1) (fun _ => certP2_ok m)
    intro x y; fin_cases x <;> fin_cases y
    · simp [oadjP2, outer]
    · simp only [oadjP2, bitOn, m, outer, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases h : G.Adj o0 o1 <;> simp [h]
    · simp only [oadjP2, bitOn, m, outer, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsym : G.Adj o1 o0 ↔ G.Adj o0 o1 := G.adj_comm _ _
      by_cases h : G.Adj o0 o1 <;> simp [h, hsym]
    · simp [oadjP2, outer]
  -- Helper: run P1 when `u = b'` and `w ≠ b', w ≠ d'` (up to symmetries)
  have hrun_P1 : ∀ (hv' : Fin 6 → V), Function.Injective hv' →
      G.Adj (hv' 0) (hv' 1) → G.Adj (hv' 1) (hv' 2) → G.Adj (hv' 2) (hv' 3) → G.Adj (hv' 3) (hv' 0) →
      G.Adj (hv' 0) (hv' 4) → G.Adj (hv' 2) (hv' 5) → G.Adj (hv' 4) (hv' 5) →
      ∀ (o0 o1 o2 : V), o0 ≠ o1 → o0 ≠ o2 → o1 ≠ o2 →
      (∀ i, hv' i ≠ o0) → (∀ i, hv' i ≠ o1) → (∀ i, hv' i ≠ o2) →
      G.Adj (hv' 1) o0 → G.Adj (hv' 3) o1 → G.Adj (hv' 4) o0 → G.Adj (hv' 5) o2 →
      G.neighborFinset (hv' 0) = {hv' 1, hv' 3, hv' 4} →
      G.neighborFinset (hv' 1) = {hv' 0, hv' 2, o0} →
      G.neighborFinset (hv' 2) = {hv' 1, hv' 3, hv' 5} →
      G.neighborFinset (hv' 3) = {hv' 2, hv' 0, o1} →
      G.neighborFinset (hv' 4) = {hv' 0, hv' 5, o0} →
      G.neighborFinset (hv' 5) = {hv' 2, hv' 4, o2} →
      ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
    intro hv' hinj' e0 e1 e2 e3 e4 e5 e6 o0 o1 o2 h01 h02 h12 ho0 ho1 ho2 s0 s1 s2 s3 N0 N1 N2 N3 N4 N5
    let outer : Fin 3 → V := ![o0, o1, o2]
    have hoinj : Function.Injective outer := by
      intro x y hxy; fin_cases x <;> fin_cases y
      · rfl
      · exact absurd (show o0 = o1 from hxy) h01
      · exact absurd (show o0 = o2 from hxy) h02
      · exact absurd (show o1 = o0 from hxy) h01.symm
      · rfl
      · exact absurd (show o1 = o2 from hxy) h12
      · exact absurd (show o2 = o0 from hxy) h02.symm
      · exact absurd (show o2 = o1 from hxy) h12.symm
      · rfl
    have hdisj : ∀ (i : Fin 6) (k : Fin 3), hv' i ≠ outer k := by
      intro i k; fin_cases k
      · exact ho0 i
      · exact ho1 i
      · exact ho2 i
    let b0 : Bool := decide (G.Adj o0 o1)
    let b1 : Bool := decide (G.Adj o0 o2)
    let b2 : Bool := decide (G.Adj o1 o2)
    have hlt8 : ∀ a0 a1 a2 : Bool, (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) < 8 := by decide
    let m : Fin 8 := ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0), hlt8 b0 b1 b2⟩
    have hbit3 : ∀ (a0 a1 a2 : Bool) (k : Fin 3),
        bitOn ((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0)) k.1 =
        match k.1 with | 0 => a0 | 1 => a1 | _ => a2 := by decide
    have hm0 : bitOn m.1 0 = b0 := hbit3 b0 b1 b2 0
    have hm1 : bitOn m.1 1 = b1 := hbit3 b0 b1 b2 1
    have hm2 : bitOn m.1 2 = b2 := hbit3 b0 b1 b2 2
    have hlt3 : ∀ k : Fin 4, omapP1 k < 3 := by intro k; fin_cases k <;> decide
    refine color_cubic_4C1_unified G hconn hreg htf hinj' e0 e1 e2 e3 e4 e5 e6 outer hoinj hdisj
      omapP1 hlt3
      (show G.Adj (hv' 1) (outer ⟨omapP1 0, hlt3 0⟩) from s0)
      (show G.Adj (hv' 3) (outer ⟨omapP1 1, hlt3 1⟩) from s1)
      (show G.Adj (hv' 4) (outer ⟨omapP1 2, hlt3 2⟩) from s2)
      (show G.Adj (hv' 5) (outer ⟨omapP1 3, hlt3 3⟩) from s3)
      N0
      (show G.neighborFinset (hv' 1) = {hv' 0, hv' 2, outer ⟨omapP1 0, hlt3 0⟩} from N1)
      N2
      (show G.neighborFinset (hv' 3) = {hv' 2, hv' 0, outer ⟨omapP1 1, hlt3 1⟩} from N3)
      (show G.neighborFinset (hv' 4) = {hv' 0, hv' 5, outer ⟨omapP1 2, hlt3 2⟩} from N4)
      (show G.neighborFinset (hv' 5) = {hv' 2, hv' 4, outer ⟨omapP1 3, hlt3 3⟩} from N5)
      (oadjP1 m) ?_
      (ordP1 m.1) (ordInvP1 m.1) (dP1 m.1) (certP1_ok m)
    intro x y; fin_cases x <;> fin_cases y <;>
      simp [oadjP1, hm0, hm1, hm2, b0, b1, b2, outer, SimpleGraph.adj_comm]
  -- Helper: set equality for 3-element sets
  have hset3 : ∀ {x y z : V}, ({x, y, z} : Finset V) = {y, x, z} := fun {x y z} => by ext t; simp; tauto
  -- Dispatch on the equalities between `{u, w}` and `{b', d'}`!
  by_cases hub' : u = b'
  · by_cases hwd' : w = d'
    · subst u; subst w
      exact hrun_P2 hv hH_inj hab hbc hcd hda haa' hcc' ha'c' b' d' hb'd' hb'_out hd'_out
        hbb' hdd' ha'u hc'w haN (hbN.trans hset3) (hcN.trans hset3) (hdN.trans hset3) ha'N hc'N
    · have hwb' : w ≠ b' := fun h => huw (hub'.trans h.symm)
      subst u
      exact hrun_P1 hv hH_inj hab hbc hcd hda haa' hcc' ha'c' b' d' w hb'd' (Ne.symm hwb') (Ne.symm hwd')
        hb'_out hd'_out hw_out hbb' hdd' ha'u hc'w
        haN (hbN.trans hset3) (hcN.trans hset3) (hdN.trans hset3) ha'N hc'N
  · by_cases hud' : u = d'
    · by_cases hwb' : w = b'
      · -- Swap `b ↔ d` (`hv' = ![a, d, c, b, a', c']`), now `u = d'` = new `o0`, `w = b'` = new `o1`!
        subst u; subst w
        let hv' : Fin 6 → V := ![a, d, c, b, a', c']
        have hinj' : Function.Injective hv' := by
          intro x y hxy
          let perm : Fin 6 → Fin 6 := ![0, 3, 2, 1, 4, 5]
          have hpeq : ∀ k, hv' k = hv (perm k) := fun k => by fin_cases k <;> rfl
          have hpinj : Function.Injective perm := by decide
          rw [hpeq x, hpeq y] at hxy
          exact hpinj (hH_inj hxy)
        exact hrun_P2 hv' hinj' hda.symm hcd.symm hbc.symm hab.symm haa' hcc' ha'c'
          d' b' hb'd'.symm
          (fun i => by fin_cases i <;> [exact hd'_out 0; exact hd'_out 3; exact hd'_out 2; exact hd'_out 1; exact hd'_out 4; exact hd'_out 5])
          (fun i => by fin_cases i <;> [exact hb'_out 0; exact hb'_out 3; exact hb'_out 2; exact hb'_out 1; exact hb'_out 4; exact hb'_out 5])
          hdd' hbb' ha'u hc'w (haN.trans hset3) hdN hcN hbN ha'N hc'N
      · -- Swap `b ↔ d`, now `u = d'` = new `o0`, `w ∉ {d', b'}` = new `o2`!
        have hwd' : w ≠ d' := fun h => huw (hud'.trans h.symm)
        subst u
        let hv' : Fin 6 → V := ![a, d, c, b, a', c']
        have hinj' : Function.Injective hv' := by
          intro x y hxy
          let perm : Fin 6 → Fin 6 := ![0, 3, 2, 1, 4, 5]
          have hpeq : ∀ k, hv' k = hv (perm k) := fun k => by fin_cases k <;> rfl
          have hpinj : Function.Injective perm := by decide
          rw [hpeq x, hpeq y] at hxy
          exact hpinj (hH_inj hxy)
        exact hrun_P1 hv' hinj' hda.symm hcd.symm hbc.symm hab.symm haa' hcc' ha'c'
          d' b' w hb'd'.symm (Ne.symm hwd') (Ne.symm hwb')
          (fun i => by fin_cases i <;> [exact hd'_out 0; exact hd'_out 3; exact hd'_out 2; exact hd'_out 1; exact hd'_out 4; exact hd'_out 5])
          (fun i => by fin_cases i <;> [exact hb'_out 0; exact hb'_out 3; exact hb'_out 2; exact hb'_out 1; exact hb'_out 4; exact hb'_out 5])
          (fun i => by fin_cases i <;> [exact hw_out 0; exact hw_out 3; exact hw_out 2; exact hw_out 1; exact hw_out 4; exact hw_out 5])
          hdd' hbb' ha'u hc'w (haN.trans hset3) hdN hcN hbN ha'N hc'N
    · by_cases hwb' : w = b'
      · -- Swap `(a, a', u) ↔ (c, c', w)` (`hv' = ![c, b, a, d, c', a']`), now `w = b'` = new `o0`, `u` = new `o2`!
        subst w
        let hv' : Fin 6 → V := ![c, b, a, d, c', a']
        have hinj' : Function.Injective hv' := by
          intro x y hxy
          let perm : Fin 6 → Fin 6 := ![2, 1, 0, 3, 5, 4]
          have hpeq : ∀ k, hv' k = hv (perm k) := fun k => by fin_cases k <;> rfl
          have hpinj : Function.Injective perm := by decide
          rw [hpeq x, hpeq y] at hxy
          exact hpinj (hH_inj hxy)
        exact hrun_P1 hv' hinj' hbc.symm hab.symm hda.symm hcd.symm hcc' haa' ha'c'.symm
          b' d' u hb'd' (Ne.symm hub') (Ne.symm hud')
          (fun i => by fin_cases i <;> [exact hb'_out 2; exact hb'_out 1; exact hb'_out 0; exact hb'_out 3; exact hb'_out 5; exact hb'_out 4])
          (fun i => by fin_cases i <;> [exact hd'_out 2; exact hd'_out 1; exact hd'_out 0; exact hd'_out 3; exact hd'_out 5; exact hd'_out 4])
          (fun i => by fin_cases i <;> [exact hu_out 2; exact hu_out 1; exact hu_out 0; exact hu_out 3; exact hu_out 5; exact hu_out 4])
          hbb' hdd' hc'w ha'u (hcN.trans hset3) hbN haN hdN hc'N ha'N
      · by_cases hwd' : w = d'
        · -- Swap BOTH `b ↔ d` AND `(a,a',u) ↔ (c,c',w)` (`hv' = ![c, d, a, b, c', a']`)!
          subst w
          let hv' : Fin 6 → V := ![c, d, a, b, c', a']
          have hinj' : Function.Injective hv' := by
            intro x y hxy
            let perm : Fin 6 → Fin 6 := ![2, 3, 0, 1, 5, 4]
            have hpeq : ∀ k, hv' k = hv (perm k) := fun k => by fin_cases k <;> rfl
            have hpinj : Function.Injective perm := by decide
            rw [hpeq x, hpeq y] at hxy
            exact hpinj (hH_inj hxy)
          exact hrun_P1 hv' hinj' hcd hda hab hbc hcc' haa' ha'c'.symm
            d' b' u hb'd'.symm (Ne.symm hud') (Ne.symm hub')
            (fun i => by fin_cases i <;> [exact hd'_out 2; exact hd'_out 3; exact hd'_out 0; exact hd'_out 1; exact hd'_out 5; exact hd'_out 4])
            (fun i => by fin_cases i <;> [exact hb'_out 2; exact hb'_out 3; exact hb'_out 0; exact hb'_out 1; exact hb'_out 5; exact hb'_out 4])
            (fun i => by fin_cases i <;> [exact hu_out 2; exact hu_out 3; exact hu_out 0; exact hu_out 1; exact hu_out 5; exact hu_out 4])
            hdd' hbb' hc'w ha'u hcN (hdN.trans hset3) (haN.trans hset3) (hbN.trans hset3) hc'N ha'N
        · -- P0: `b', d', u, w` are all 4 pairwise distinct outside `H`!
          let outer : Fin 4 → V := ![b', d', u, w]
          have hoinj : Function.Injective outer := by
            intro x y hxy; fin_cases x <;> fin_cases y
            · rfl
            · exact absurd (show b' = d' from hxy) hb'd'
            · exact absurd (show b' = u from hxy) (Ne.symm hub')
            · exact absurd (show b' = w from hxy) (Ne.symm hwb')
            · exact absurd (show d' = b' from hxy) hb'd'.symm
            · rfl
            · exact absurd (show d' = u from hxy) (Ne.symm hud')
            · exact absurd (show d' = w from hxy) (Ne.symm hwd')
            · exact absurd (show u = b' from hxy) hub'
            · exact absurd (show u = d' from hxy) hud'
            · rfl
            · exact absurd (show u = w from hxy) huw
            · exact absurd (show w = b' from hxy) hwb'
            · exact absurd (show w = d' from hxy) hwd'
            · exact absurd (show w = u from hxy) huw.symm
            · rfl
          have hdisj : ∀ (i : Fin 6) (k : Fin 4), hv i ≠ outer k := by
            intro i k; fin_cases k
            · exact hb'_out i
            · exact hd'_out i
            · exact hu_out i
            · exact hw_out i
          let e0 : Bool := decide (G.Adj b' d')
          let e1 : Bool := decide (G.Adj b' u)
          let e2 : Bool := decide (G.Adj b' w)
          let e3 : Bool := decide (G.Adj d' u)
          let e4 : Bool := decide (G.Adj d' w)
          let e5 : Bool := decide (G.Adj u w)
          have hlt64 : ∀ a0 a1 a2 a3 a4 a5 : Bool,
              (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
              (if a3 then 8 else 0) + (if a4 then 16 else 0) + (if a5 then 32 else 0) < 64 := by decide
          let m : Fin 64 := ⟨(if e0 then 1 else 0) + (if e1 then 2 else 0) + (if e2 then 4 else 0) +
              (if e3 then 8 else 0) + (if e4 then 16 else 0) + (if e5 then 32 else 0),
            hlt64 e0 e1 e2 e3 e4 e5⟩
          have hbit6 : ∀ (a0 a1 a2 a3 a4 a5 : Bool) (k : Fin 6),
              bitOn ((if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
                     (if a3 then 8 else 0) + (if a4 then 16 else 0) + (if a5 then 32 else 0)) k.1 =
              match k.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5 := by decide
          have hm0 : bitOn m.1 0 = e0 := hbit6 e0 e1 e2 e3 e4 e5 0
          have hm1 : bitOn m.1 1 = e1 := hbit6 e0 e1 e2 e3 e4 e5 1
          have hm2 : bitOn m.1 2 = e2 := hbit6 e0 e1 e2 e3 e4 e5 2
          have hm3 : bitOn m.1 3 = e3 := hbit6 e0 e1 e2 e3 e4 e5 3
          have hm4 : bitOn m.1 4 = e4 := hbit6 e0 e1 e2 e3 e4 e5 4
          have hm5 : bitOn m.1 5 = e5 := hbit6 e0 e1 e2 e3 e4 e5 5
          have hlt4 : ∀ k : Fin 4, omapP0 k < 4 := by intro k; fin_cases k <;> decide
          refine color_cubic_4C1_unified G hconn hreg htf hH_inj hab hbc hcd hda haa' hcc' ha'c'
            outer hoinj hdisj omapP0 hlt4
            (show G.Adj (hv 1) (outer ⟨omapP0 0, hlt4 0⟩) from hbb')
            (show G.Adj (hv 3) (outer ⟨omapP0 1, hlt4 1⟩) from hdd')
            (show G.Adj (hv 4) (outer ⟨omapP0 2, hlt4 2⟩) from ha'u)
            (show G.Adj (hv 5) (outer ⟨omapP0 3, hlt4 3⟩) from hc'w)
            haN
            (show G.neighborFinset (hv 1) = {hv 0, hv 2, outer ⟨omapP0 0, hlt4 0⟩} from hbN.trans hset3)
            (hcN.trans hset3)
            (show G.neighborFinset (hv 3) = {hv 2, hv 0, outer ⟨omapP0 1, hlt4 1⟩} from hdN.trans hset3)
            (show G.neighborFinset (hv 4) = {hv 0, hv 5, outer ⟨omapP0 2, hlt4 2⟩} from ha'N)
            (show G.neighborFinset (hv 5) = {hv 2, hv 4, outer ⟨omapP0 3, hlt4 3⟩} from hc'N)
            (oadjP0 m) ?_
            (ordP0 m.1) (ordInvP0 m.1) (dP0 m.1) (certP0_ok m)
          intro x y; fin_cases x <;> fin_cases y <;>
            simp [oadjP0, hm0, hm1, hm2, hm3, hm4, hm5, e0, e1, e2, e3, e4, e5, outer, SimpleGraph.adj_comm]

/-- Master Case `g = 4`: any triangle-free connected 3-regular graph with a 4-cycle is strongly 10-edge-colourable. -/
theorem color_cubic_c4 (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 3)
    {c : Fin 4 → V} (hc : IsCycle G 4 c)
    (hmin : ∀ k < 4, ¬ ∃ c' : Fin k → V, IsCycle G k c') :
    ∃ col : G.edgeSet → Fin 10, IsStrongEdgeColouring G col := by
  have htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z := by
    intro x y z hxy hyz hxz
    let tri : Fin 3 → V := ![x, y, z]
    have htri : IsCycle G 3 tri := by
      refine ⟨le_rfl, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [tri, hxy.ne, hyz.ne, hxz.ne, hxy.ne.symm, hyz.ne.symm, hxz.ne.symm]
      · intro i; fin_cases i
        · exact hxy
        · exact hyz
        · exact hxz.symm
    exact hmin 3 (by omega) ⟨tri, htri⟩
  obtain ⟨d, hd_adj, hd_out, hd_set⟩ := exists_cycle_spokes G hreg le_rfl hc hmin
  rcases hc with ⟨_, hc_inj, hstep⟩
  let a := c 0; let b := c 1; let c₀ := c 2; let d₀ := c 3
  let a' := d 0; let b' := d 1; let c' := d 2; let d' := d 3
  have hab : G.Adj a b := hstep 0
  have hbc : G.Adj b c₀ := hstep 1
  have hcd : G.Adj c₀ d₀ := hstep 2
  have hda : G.Adj d₀ a := hstep 3
  have haN : G.neighborFinset a = {b, d₀, a'} := hd_set 0
  have hbN : G.neighborFinset b = {c₀, a, b'} := hd_set 1
  have hcN : G.neighborFinset c₀ = {d₀, b, c'} := hd_set 2
  have hdN : G.neighborFinset d₀ = {a, c₀, d'} := hd_set 3
  have hac : a ≠ c₀ := fun h => absurd (hc_inj h) (by decide)
  have hbd : b ≠ d₀ := fun h => absurd (hc_inj h) (by decide)
  -- Adjacent spokes cannot share their outer endpoint (triangle-free!)
  have ha'b' : a' ≠ b' := fun h => htf a b a' hab (h.symm ▸ hd_adj 1) (hd_adj 0)
  have hb'c' : b' ≠ c' := fun h => htf b c₀ b' hbc (h.symm ▸ hd_adj 2) (hd_adj 1)
  have hc'd' : c' ≠ d' := fun h => htf c₀ d₀ c' hcd (h.symm ▸ hd_adj 3) (hd_adj 2)
  have hd'a' : d' ≠ a' := fun h => htf d₀ a d' hda (h.symm ▸ hd_adj 0) (hd_adj 3)
  have hout4 : ∀ i : Fin 4, d i ∉ ({a, b, c₀, d₀} : Finset V) := fun i h => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hd_out i 0 h
    · exact hd_out i 1 h
    · exact hd_out i 2 h
    · exact hd_out i 3 h
  by_cases ha'c'_eq : a' = c'
  · by_cases hb'd'_eq : b' = d'
    · -- Subcase 4A: `a' = c' ∧ b' = d'`
      exact color_cubic_4A G hconn hreg hab hbc hcd hda (hd_adj 0)
        (by change G.Adj c₀ a'; rw [ha'c'_eq]; exact hd_adj 2)
        (hd_adj 1)
        (by change G.Adj d₀ b'; rw [hb'd'_eq]; exact hd_adj 3)
        haN hbN
        (by change G.neighborFinset c₀ = {d₀, b, a'}; rw [ha'c'_eq]; exact hcN)
        (by change G.neighborFinset d₀ = {a, c₀, b'}; rw [hb'd'_eq]; exact hdN)
        hac hbd ha'b' (hout4 0) (hout4 1)
    · -- Subcase 4B: `a' = c' ∧ b' ≠ d'`
      exact color_cubic_4B G hconn hreg htf hab hbc hcd hda (hd_adj 0)
        (by change G.Adj c₀ a'; rw [ha'c'_eq]; exact hd_adj 2)
        (hd_adj 1) (hd_adj 3) haN hbN
        (by change G.neighborFinset c₀ = {d₀, b, a'}; rw [ha'c'_eq]; exact hcN)
        hdN hac hbd hb'd'_eq
        (hout4 0) (hout4 1) (hout4 3) ha'b' hd'a'.symm
  · by_cases hb'd'_eq : b' = d'
    · -- Subcase 4B rotated by 1: `b' = d' ∧ a' ≠ c'`
      exact color_cubic_4B G hconn hreg htf hbc hcd hda hab (hd_adj 1)
        (by change G.Adj d₀ b'; rw [hb'd'_eq]; exact hd_adj 3)
        (hd_adj 2) (hd_adj 0) hbN hcN
        (by change G.neighborFinset d₀ = {a, c₀, b'}; rw [hb'd'_eq]; exact hdN)
        haN hbd hac.symm (Ne.symm ha'c'_eq)
        (by intro h; apply hout4 1; simp at h ⊢; tauto)
        (by intro h; apply hout4 2; simp at h ⊢; tauto)
        (by intro h; apply hout4 0; simp at h ⊢; tauto)
        hb'c' ha'b'.symm
    · -- `a', b', c', d'` are all 4 pairwise distinct!
      have hd_inj : Function.Injective d := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first
          | rfl
          | exact (ha'b' hij).elim | exact (ha'b' hij.symm).elim
          | exact (hb'c' hij).elim | exact (hb'c' hij.symm).elim
          | exact (hc'd' hij).elim | exact (hc'd' hij.symm).elim
          | exact (hd'a' hij).elim | exact (hd'a' hij.symm).elim
          | exact (ha'c'_eq hij).elim | exact (ha'c'_eq hij.symm).elim
          | exact (hb'd'_eq hij).elim | exact (hb'd'_eq hij.symm).elim
      by_cases ha'c'_adj : G.Adj a' c'
      · -- Subcase 4C-1: `G.Adj a' c'`
        have hH_inj : Function.Injective (![a, b, c₀, d₀, a', c'] : Fin 6 → V) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;>
            first
            | rfl
            | exact (absurd (hc_inj hij) (by decide))
            | exact (hd_out _ _ hij).elim
            | exact (hd_out _ _ hij.symm).elim
            | exact (ha'c'_eq hij).elim
            | exact (ha'c'_eq hij.symm).elim
        exact color_cubic_4C1 G hconn hreg htf hab hbc hcd hda (hd_adj 0) (hd_adj 1) (hd_adj 2) (hd_adj 3)
          ha'c'_adj haN hbN hcN hdN hH_inj
          (fun i => by fin_cases i <;> [exact (hd_out 1 0).symm; exact (hd_out 1 1).symm; exact (hd_out 1 2).symm; exact (hd_out 1 3).symm; exact ha'b'; exact hb'c'.symm])
          (fun i => by fin_cases i <;> [exact (hd_out 3 0).symm; exact (hd_out 3 1).symm; exact (hd_out 3 2).symm; exact (hd_out 3 3).symm; exact hd'a'.symm; exact hc'd'])
          hb'd'_eq
      · by_cases hb'd'_adj : G.Adj b' d'
        · -- Subcase 4C-1 rotated by 1: `G.Adj b' d'`
          have hH_inj : Function.Injective (![b, c₀, d₀, a, b', d'] : Fin 6 → V) := by
            intro i j hij
            fin_cases i <;> fin_cases j <;>
              first
              | rfl
              | exact (absurd (hc_inj hij) (by decide))
              | exact (hd_out _ _ hij).elim
              | exact (hd_out _ _ hij.symm).elim
              | exact (hb'd'_eq hij).elim
              | exact (hb'd'_eq hij.symm).elim
          exact color_cubic_4C1 G hconn hreg htf hbc hcd hda hab (hd_adj 1) (hd_adj 2) (hd_adj 3) (hd_adj 0)
            hb'd'_adj hbN hcN hdN haN hH_inj
            (fun i => by fin_cases i <;> [exact (hd_out 2 1).symm; exact (hd_out 2 2).symm; exact (hd_out 2 3).symm; exact (hd_out 2 0).symm; exact hb'c'; exact hc'd'.symm])
            (fun i => by fin_cases i <;> [exact (hd_out 0 1).symm; exact (hd_out 0 2).symm; exact (hd_out 0 3).symm; exact (hd_out 0 0).symm; exact ha'b'.symm; exact hd'a'])
            (Ne.symm ha'c'_eq)
        · -- Subcase 4C-0: neither opposite pair is adjacent!
          exact color_cubic_4C0 G hconn hreg ⟨by omega, hc_inj, hstep⟩ hmin hd_adj hd_out hd_set hd_inj
            ha'c'_adj hb'd'_adj

end CaseC4

-- ============================================================================
-- Section 7: Final assembly and `OMA.solution`
-- ============================================================================

/-- Every finite connected graph with maximum degree at most 3 admits a strong 10-edge-colouring. -/
theorem color_connected_subcubic {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hΔ : ∀ v : V, G.degree v ≤ 3) :
    ∃ c : G.edgeSet → Fin 10, IsStrongEdgeColouring G c := by
  by_cases hnotreg : ∃ v₀ : V, G.degree v₀ ≤ 2
  · obtain ⟨v₀, hv₀⟩ := hnotreg
    exact color_subcubic_not_regular G hconn hΔ hv₀
  · push_neg at hnotreg
    have hreg : ∀ v : V, G.degree v = 3 := fun v => by have := hΔ v; have := hnotreg v; omega
    obtain ⟨g, ⟨c, hc⟩, hmin⟩ := exists_shortest_cycle G hreg hconn.nonempty
    have hg3 : 3 ≤ g := hc.1
    by_cases hg_eq3 : g = 3
    · subst hg_eq3
      exact color_cubic_triangle G hconn hreg (hc.2.2 0) (hc.2.2 1) (hc.2.2 2).symm
    by_cases hg_eq4 : g = 4
    · subst hg_eq4
      exact color_cubic_c4 G hconn hreg hc hmin
    by_cases hg_eq5 : g = 5
    · subst hg_eq5
      exact color_cubic_c5 G hconn hreg hc hmin
    by_cases hg_eq6 : g = 6
    · subst hg_eq6
      exact color_cubic_c6 G hconn hreg hc hmin
    exact color_cubic_ge_7 G hconn hreg (by omega) hc hmin

end OMA.StrongEdgeColouringH1

/-- Solution to `opg-strong-edge-colouring-conjecture.R1.H1`:
Every finite simple graph of maximum degree `Δ ∈ {2, 3}` admits a strong edge-colouring with at
most `5` colours (for `Δ = 2`) or `10` colours (for `Δ = 3`). -/
theorem OMA.solution : OMA.R_opg_strong_edge_colouring_conjecture_R1.H1 := by
  intro V _ G _ h2 h3
  have hΔ : ∀ v : V, G.degree v ≤ G.maxDegree := fun v => G.degree_le_maxDegree v
  by_cases hdeg2 : G.maxDegree = 2
  · obtain ⟨c, hc⟩ := OMA.StrongEdgeColouringH1.strong_col_deg_le_two G (fun v => by have := hΔ v; omega)
    refine ⟨5, c, hc, ?_, ?_⟩
    · intro _; rw [hdeg2]; norm_num
    · intro hodd; rw [hdeg2] at hodd; exact absurd hodd (by decide)
  · have hdeg3 : G.maxDegree = 3 := by omega
    obtain ⟨c, hc⟩ := OMA.StrongEdgeColouringH1.strong_col_of_connected
      (fun W _ H _ hconn hHΔ => OMA.StrongEdgeColouringH1.color_connected_subcubic H hconn hHΔ)
      V G (fun v => by have := hΔ v; omega)
    refine ⟨10, c, hc, ?_, ?_⟩
    · intro hev; rw [hdeg3] at hev; exact absurd hev (by decide)
    · intro _; rw [hdeg3]; norm_num
