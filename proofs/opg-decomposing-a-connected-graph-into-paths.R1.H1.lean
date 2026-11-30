import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R1
import Mathlib

/-!
# Gallai's path decomposition conjecture for 2-degenerate graphs

Credit: @mht77

This proves step `H1` of `opg-decomposing-a-connected-graph-into-paths.R1`: every connected
graph on `n` vertices in which every nonempty vertex set contains a vertex with at most two
neighbours inside the set (a 2-degenerate graph) is the edge-disjoint union of `m` paths with
`2 * m ≤ n + 1`.

Literature. This is a known theorem; the file is a formalization, not new mathematics. It is
due to N. Anto and M. Basavaraju, Gallai's Path Decomposition for 2-degenerate Graphs,
Discrete Mathematics and Theoretical Computer Science vol. 25:1 (2023), arXiv 2211.07159,
whose source was read in full. They prove that a connected 2-degenerate graph on `n` vertices
decomposes into at most `n / 2` (rounded down) paths unless it is a triangle. The remainder of
Gallai's conjecture (graphs that are not 2-degenerate) is hypothesis `H2` of the reduction and
is not touched here.

What is formalized. Graphs live on a fixed finite vertex type and may have isolated vertices;
`nz G` counts the non-isolated ones. A path is a duplicate-free list of vertices, `E l` is its
list of edges, and `Dec G k` says that `G` is the edge-disjoint union of at most `k` paths.
The main statement `main_thm` is: a 2-degenerate graph with no component that is a triangle
satisfies `Dec G k` for some `k` with `2 * k ≤ nz G`. It is proved by strong induction on
`nz G` (`IH`), not by a minimal counterexample; the paper's Observation 1 is the induction
hypothesis applied to a subgraph. The case distinction follows the paper: Claim 1 (`claim1`:
two vertices of degree at most 2), Claim 2 (`pend`: a pendant vertex), Claims 3 and 4
(`deg2_cut`, `nbr_cut`, `reach_nbrs`), Cases 1, 2.1 and 2.2 (`case1`, `case21`, `case22`),
put together in `deg2_core`, `unique_low` and `step`.

Differences from the paper, and repairs.

* Lemma 1 (a path `P` and the triangle components of `G - E(P)`) is proved one triangle at a
  time against an arbitrary decomposition (`Dec.abs_tri`): a triangle that is edge-disjoint
  from a decomposed graph and has a vertex on one of its edges costs one more path. A triangle
  meeting the chosen path in one or two vertices is handled by one rotation (`Dec.rot`), which
  is simpler than the paper's Case 2; three vertices on the path is the paper's Case 1
  (`tri3_perm`). The paper's remark that `G - E(Q)` has no triangle component is not needed.
* Repair: the paper's proof of Lemma 1 takes the first triangle met along `P`, which assumes
  that every triangle component of `G - E(P)` meets `P`. The lemma is then applied to graphs
  `G'` obtained from `G` by deleting edges, where this holds only because `G'` has no triangle
  component, which the paper argues in some cases and leaves unsaid in others (its Cases 1 and
  2.1). Here all these applications go through one lemma, `reduce`: from a graph `G` without
  triangle components remove a path `P` and a pendant path `w :: us` so that `w` keeps exactly
  one edge, the vertices of `us` keep none and two vertices of `G` become isolated; then `G`
  needs at most one path more than the rest. Every triangle component of the rest meets `P`
  because the vertices of the pendant path keep at most one edge; this is shown in `reduce`,
  and `absorb` then moves the triangle components to the decomposed part one at a time.
* Claim 1, the cycle cases. When `G - E(C)` has a triangle component the paper decomposes the
  union of the cycle and the triangle by hand (Subclaim 2) after arguing that there is at most
  one such triangle. Here these two configurations are instances of `reduce`, with the paths
  `[u, v, c, a, b]`, and `[u, c, v, p, a]` together with the pendant path `[c, p, u]`. The
  closest pair of low vertices is replaced by: an adjacent pair of low vertices if there is
  one, and otherwise any pair with a shortest path between them.
* Claim 2, Case 2 (the neighbour `x` of the pendant vertex `v` separates its other two
  neighbours `w`, `z`). The paper uses a parity argument (Observation 2) with two subcases.
  This is replaced by a shorter argument (`pend_cut`): the edges meeting the component `J` of
  `w` form a graph on `|J| + 1` vertices, the remaining edges other than `vx` a graph on at
  most `n - |J| - 1` vertices in which `x` has the single neighbour `z`; decompose both by
  induction and extend the path ending at `x` by `v`. Observation 2 and the paper's subcases
  2.1 and 2.2 of Claim 2 are therefore not formalized.
* Steps the paper settles by symmetry or without loss of generality are proved for both
  labellings: in Claim 2, Case 1 the neighbour of `x` with three neighbours may be `w` or `z`;
  Claim 4 and Case 1 are also needed for the second neighbour `y` of `v` in Case 2.1, where the
  paper says the case is similar. The assumptions `x has no neighbour of degree 3` and
  `d(y) ≥ 4` of Cases 2.1 and 2.2 are replaced by a case distinction on the vertex that
  2-degeneracy provides in `G - {v, x}` and in `G - {v, x, y}`.
* A triangle is the only connected exception; it has 3 vertices and 2 paths, which is within
  the bound `2 * m ≤ n + 1` of the target.
-/

namespace OMA.Gallai

variable {V : Type}

/-- The edges of the path that visits the vertices of `l` in order. -/
def E : List V → List (Sym2 V)
  | a :: b :: l => s(a, b) :: E (b :: l)
  | _ => []

@[simp] theorem E_nil : E ([] : List V) = [] := by simp [E]
@[simp] theorem E_single (a : V) : E [a] = [] := by simp [E]
@[simp] theorem E_cons_cons (a b : V) (l : List V) : E (a :: b :: l) = s(a, b) :: E (b :: l) := by
  simp [E]

theorem mem_E_mem {l : List V} {x y : V} (h : s(x, y) ∈ E l) : x ∈ l ∧ y ∈ l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      simp only [E_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1, List.mem_cons_of_mem _ (ih h).2⟩

theorem E_append (l1 : List V) (a : V) (l2 : List V) :
    E (l1 ++ a :: l2) = E (l1 ++ [a]) ++ E (a :: l2) := by
  induction l1 with
  | nil => simp
  | cons b t ih =>
    cases t with
    | nil => simp
    | cons c t => simpa using ih

theorem E_reverse (l : List V) : E l.reverse = (E l).reverse := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      have h1 : (a :: b :: t).reverse = t.reverse ++ b :: [a] := by simp
      rw [h1, E_append, ← List.reverse_cons, ih]
      simp [Sym2.eq_swap]

theorem mem_E_reverse {l : List V} {e : Sym2 V} : e ∈ E l.reverse ↔ e ∈ E l := by
  rw [E_reverse, List.mem_reverse]

theorem nodup_E {l : List V} (h : l.Nodup) : (E l).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      rw [E_cons_cons, List.nodup_cons]
      exact ⟨fun hm => (List.nodup_cons.mp h).1 (mem_E_mem hm).1, ih (List.nodup_cons.mp h).2⟩

theorem ne_of_mem_E {l : List V} (h : l.Nodup) {x y : V} (hm : s(x, y) ∈ E l) : x ≠ y := by
  induction l with
  | nil => simp at hm
  | cons a t ih =>
    cases t with
    | nil => simp at hm
    | cons b t =>
      simp only [E_cons_cons, List.mem_cons] at hm
      have hab : a ≠ b := fun hab => (List.nodup_cons.mp h).1 (hab ▸ List.mem_cons_self)
      rcases hm with hm | hm
      · rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab
        · exact hab.symm
      · exact ih (List.nodup_cons.mp h).2 hm

theorem E_head {a b : V} {r : List V} (h : (a :: b :: r).Nodup) (c : V) :
    s(a, c) ∈ E (a :: b :: r) ↔ c = b := by
  rw [E_cons_cons, List.mem_cons]
  constructor
  · rintro (h1 | h1)
    · rcases Sym2.eq_iff.mp h1 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · exact absurd (mem_E_mem h1).1 (List.nodup_cons.mp h).1
  · rintro rfl
    exact Or.inl rfl

theorem E_last {a b : V} {r : List V} (h : (r ++ [b, a]).Nodup) (c : V) :
    s(a, c) ∈ E (r ++ [b, a]) ↔ c = b := by
  have h1 : r ++ [b, a] = (a :: b :: r.reverse).reverse := by simp
  rw [h1, mem_E_reverse]
  refine E_head ?_ c
  have := List.nodup_reverse.mpr h
  simpa using this

theorem E_mid {a p n : V} {r1 r2 : List V} (h : (r1 ++ p :: a :: n :: r2).Nodup) (c : V) :
    s(a, c) ∈ E (r1 ++ p :: a :: n :: r2) ↔ c = p ∨ c = n := by
  rw [E_append, E_cons_cons, E_cons_cons]
  simp only [List.mem_append, List.mem_cons]
  have ha1 : a ∉ r1 ++ [p] := by
    intro hm
    have := List.nodup_append.mp h
    simp only [List.mem_append, List.mem_singleton] at hm
    grind
  have ha2 : a ∉ n :: r2 := by
    have := List.nodup_append.mp h
    grind
  constructor
  · rintro (h1 | h1 | h1 | h1)
    · exact absurd (mem_E_mem h1).1 ha1
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact absurd (by simp) ha1
      · exact Or.inl rfl
    · rcases Sym2.eq_iff.mp h1 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr rfl
      · exact absurd (by simp) ha2
    · exact absurd (mem_E_mem h1).1 ha2
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem not_mem_E {l : List V} {a : V} (h : a ∉ l) (c : V) : s(a, c) ∉ E l :=
  fun hm => h (mem_E_mem hm).1

theorem mem_E_append {l1 l2 : List V} {a : V} {e : Sym2 V} :
    e ∈ E (l1 ++ a :: l2) ↔ e ∈ E (l1 ++ [a]) ∨ e ∈ E (a :: l2) := by
  rw [E_append, List.mem_append]

/-- A vertex of a path with at least one edge lies on an edge of the path. -/
theorem exists_mem_E {l : List V} (hne : E l ≠ []) {u : V} (hu : u ∈ l) : ∃ c, s(u, c) ∈ E l := by
  induction l with
  | nil => simp at hu
  | cons a t ih =>
    cases t with
    | nil => simp at hne
    | cons b t =>
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨b, by simp⟩
      · cases t with
        | nil =>
          have : u = b := by simpa using hu'
          subst this
          exact ⟨a, by simp [Sym2.eq_swap]⟩
        | cons c t =>
          obtain ⟨d, hd⟩ := ih (by simp) hu'
          exact ⟨d, List.mem_cons_of_mem _ hd⟩

/-- `G` is the edge-disjoint union of at most `k` paths. -/
def Dec (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ L : List (List V), L.length ≤ k ∧ (∀ l ∈ L, l.Nodup) ∧ (L.flatMap E).Nodup ∧
    ∀ x y, s(x, y) ∈ L.flatMap E ↔ G.Adj x y

theorem Dec.mono {G : SimpleGraph V} {k k' : ℕ} (h : Dec G k) (hk : k ≤ k') : Dec G k' := by
  obtain ⟨L, h1, h2⟩ := h
  exact ⟨L, h1.trans hk, h2⟩

theorem Dec.zero {G : SimpleGraph V} (h : ∀ x y, ¬ G.Adj x y) : Dec G 0 :=
  ⟨[], by simp, by simp, by simp, by simpa using h⟩

/-- Add one path. -/
theorem Dec.cons {H : SimpleGraph V} {k : ℕ} (h : Dec H k) {N : List V} (hN : N.Nodup)
    (hd : ∀ a b, s(a, b) ∈ E N → ¬ H.Adj a b) {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ s(a, b) ∈ E N ∨ H.Adj a b) : Dec G (k + 1) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  refine ⟨N :: L, by simpa using h1, ?_, ?_, ?_⟩
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact hN
    · exact h2 l hl
  · rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_E hN, h3, ?_⟩
    intro e he e' he' hee
    subst hee
    induction e using Sym2.ind with
    | _ a b => exact hd a b he ((h4 a b).mp he')
  · intro x y
    rw [List.flatMap_cons, List.mem_append, hG, h4]

/-- Add two paths whose edges are, up to order, the list `M`. -/
theorem Dec.two {H : SimpleGraph V} {k : ℕ} (h : Dec H k) {N1 N2 : List V} (h1 : N1.Nodup)
    (h2 : N2.Nodup) {M : List (Sym2 V)} (hM : M.Nodup) (hp : (E N1 ++ E N2).Perm M)
    (hd : ∀ a b, s(a, b) ∈ M → ¬ H.Adj a b) {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ s(a, b) ∈ M ∨ H.Adj a b) : Dec G (k + 2) := by
  have hn : (E N1 ++ E N2).Nodup := hp.nodup_iff.mpr hM
  have hmem : ∀ e, e ∈ M ↔ e ∈ E N1 ∨ e ∈ E N2 := fun e => by
    rw [← hp.mem_iff, List.mem_append]
  have hdis := (List.nodup_append.mp hn).2.2
  have hA : Dec (H ⊔ SimpleGraph.fromEdgeSet {e | e ∈ E N2}) (k + 1) := by
    refine h.cons h2 (fun a b hab => hd a b ((hmem _).mpr (Or.inr hab))) ?_
    intro a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl h.1
    · rintro (h | h)
      · exact Or.inr ⟨h, ne_of_mem_E h2 h⟩
      · exact Or.inl h
  refine hA.cons h1 ?_ ?_
  · intro a b hab
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    rintro (h | h)
    · exact hd a b ((hmem _).mpr (Or.inl hab)) h
    · exact hdis _ hab _ h.1 rfl
  · intro a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    rw [hG, hmem]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h, ne_of_mem_E h2 h⟩)
      · exact Or.inr (Or.inl h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h.1)

/-- Edge-disjoint union. -/
theorem Dec.union {A B : SimpleGraph V} {a b : ℕ} (hA : Dec A a) (hB : Dec B b)
    (hd : ∀ x y, A.Adj x y → ¬ B.Adj x y) {G : SimpleGraph V}
    (hG : ∀ x y, G.Adj x y ↔ A.Adj x y ∨ B.Adj x y) : Dec G (a + b) := by
  obtain ⟨L1, h1, h2, h3, h4⟩ := hA
  obtain ⟨L2, k1, k2, k3, k4⟩ := hB
  refine ⟨L1 ++ L2, by simp; omega, ?_, ?_, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with hl | hl
    · exact h2 l hl
    · exact k2 l hl
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨h3, k3, ?_⟩
    intro e he e' he' hee
    subst hee
    induction e using Sym2.ind with
    | _ x y => exact hd x y ((h4 x y).mp he) ((k4 x y).mp he')
  · intro x y
    rw [List.flatMap_append, List.mem_append, hG, h4, k4]

/-- Remove the path through a given edge. -/
theorem Dec.splitoff {G : SimpleGraph V} {k : ℕ} (h : Dec G k) {x w : V} (hxw : G.Adj x w) :
    ∃ (l : List V) (G' : SimpleGraph V), l.Nodup ∧ s(x, w) ∈ E l ∧ 1 ≤ k ∧ Dec G' (k - 1) ∧
      (∀ a b, G.Adj a b ↔ s(a, b) ∈ E l ∨ G'.Adj a b) ∧ (∀ a b, s(a, b) ∈ E l → ¬ G'.Adj a b) := by
  obtain ⟨L, h1, h2, h3, h4⟩ := h
  obtain ⟨l, hl, hxl⟩ := List.mem_flatMap.mp ((h4 x w).mpr hxw)
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem hl
  have hperm : (L1 ++ l :: L2).Perm (l :: (L1 ++ L2)) := List.perm_middle
  have hp2 := hperm.flatMap_right E
  rw [List.flatMap_cons] at hp2
  have hn := hp2.nodup_iff.mp h3
  have hn' := List.nodup_append.mp hn
  have hnd : ∀ l' ∈ L1 ++ L2, l'.Nodup := fun l' hl' => h2 l' (by
    rcases List.mem_append.mp hl' with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hne : ∀ a b, s(a, b) ∈ (L1 ++ L2).flatMap E → a ≠ b := by
    intro a b hab
    obtain ⟨l', hl', hab'⟩ := List.mem_flatMap.mp hab
    exact ne_of_mem_E (hnd l' hl') hab'
  refine ⟨l, SimpleGraph.fromEdgeSet {e | e ∈ (L1 ++ L2).flatMap E}, h2 l hl, hxl, ?_, ?_, ?_, ?_⟩
  · simp at h1; omega
  · refine ⟨L1 ++ L2, by simp at h1 ⊢; omega, hnd, hn'.2.1, ?_⟩
    intro a b
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h, hne a b h⟩, fun h => h.1⟩
  · intro a b
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    rw [← h4, hp2.mem_iff, List.mem_append]
    exact ⟨fun h => h.imp id (fun h => ⟨h, hne a b h⟩), fun h => h.imp id (fun h => h.1)⟩
  · intro a b hab
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    exact fun h => hn'.2.2 _ hab _ h.1 rfl

theorem first_sat (p : V → Prop) {W : List V} (h : ∃ u ∈ W, p u) :
    ∃ A x B, W = A ++ x :: B ∧ p x ∧ ∀ a ∈ A, ¬ p a := by
  induction W with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : p a
    · exact ⟨[], a, t, rfl, ha, by simp⟩
    · obtain ⟨u, hu, hpu⟩ := h
      rcases List.mem_cons.mp hu with rfl | hu
      · exact absurd hpu ha
      · obtain ⟨A, x, B, rfl, hx, hA⟩ := ih ⟨u, hu, hpu⟩
        exact ⟨a :: A, x, B, rfl, hx, by simpa [ha] using hA⟩

/-- A vertex with a single neighbour on a path is an end of it. -/
theorem endpoint {l : List V} (hl : l.Nodup) {w c : V} (h : s(w, c) ∈ E l)
    (huniq : ∀ c', s(w, c') ∈ E l → c' = c) :
    ∃ l1, (l1 ++ [w]).Nodup ∧ (∀ e, e ∈ E (l1 ++ [w]) ↔ e ∈ E l) ∧
      (∀ u, u ∈ l1 ++ [w] ↔ u ∈ l) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (mem_E_mem h).1
  cases l2 with
  | nil => exact ⟨l1, hl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | cons n l2 =>
    rcases List.eq_nil_or_concat l1 with rfl | ⟨l1', p, rfl⟩
    · refine ⟨(n :: l2).reverse, ?_, ?_, ?_⟩
      · have := List.nodup_reverse.mpr hl
        simpa using this
      · intro e
        have h1 : (n :: l2).reverse ++ [w] = ([] ++ w :: n :: l2).reverse := by simp
        rw [h1, mem_E_reverse]
      · intro u
        simp
        tauto
    · exfalso
      have h1 : l1'.concat p ++ w :: n :: l2 = l1' ++ p :: w :: n :: l2 := by simp
      rw [h1] at hl huniq
      have hp := huniq p ((E_mid hl p).mpr (Or.inl rfl))
      have hn := huniq n ((E_mid hl n).mpr (Or.inr rfl))
      have h2 := (List.nodup_append.mp hl).2.1
      simp only [List.nodup_cons, List.mem_cons] at h2
      exact h2.1 (Or.inr (Or.inl (hp.trans hn.symm)))

/-- Extend the path ending at a vertex of degree one by a pendant path through isolated
vertices. -/
theorem Dec.ext {H : SimpleGraph V} {k : ℕ} (h : Dec H k) {w c : V} (hwc : H.Adj w c)
    (huniq : ∀ c', H.Adj w c' → c' = c) {us : List V} (hq : (w :: us).Nodup)
    (hiso : ∀ u ∈ us, ∀ c', ¬ H.Adj u c') {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ H.Adj a b ∨ s(a, b) ∈ E (w :: us)) : Dec G k := by
  obtain ⟨l, H', hl, hwl, hk, hdec, hH, hdis⟩ := h.splitoff hwc
  obtain ⟨l1, hn, hE, hmem⟩ :=
    endpoint hl hwl (fun c' hc' => huniq c' ((hH w c').mpr (Or.inl hc')))
  have hqH : ∀ a b, s(a, b) ∈ E (w :: us) → ¬ H.Adj a b := by
    intro a b hab hadj
    have hne := ne_of_mem_E hq hab
    obtain ⟨ha, hb⟩ := mem_E_mem hab
    rcases List.mem_cons.mp ha with rfl | ha
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact hne rfl
      · exact hiso b hb _ hadj.symm
    · exact hiso a ha _ hadj
  have hnew : (l1 ++ w :: us).Nodup := by
    rw [List.nodup_append] at hn ⊢
    refine ⟨hn.1, hq, ?_⟩
    intro a ha b hb hab
    subst hab
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hn.2.2 a ha a (by simp) rfl
    · have hal : a ∈ l := (hmem a).mp (List.mem_append_left _ ha)
      obtain ⟨d, hd⟩ := exists_mem_E (List.ne_nil_of_mem hwl) hal
      exact hiso a hb d ((hH a d).mpr (Or.inl hd))
  have hfin : Dec G (k - 1 + 1) := by
    refine hdec.cons hnew ?_ ?_
    · intro a b hab
      rcases mem_E_append.mp hab with hab | hab
      · exact hdis a b ((hE _).mp hab)
      · exact fun h' => hqH a b hab ((hH a b).mpr (Or.inr h'))
    · intro a b
      rw [hG, hH, mem_E_append, hE]
      tauto
  have hk' : k - 1 + 1 = k := by omega
  rwa [hk'] at hfin

theorem rot_perm [DecidableEq V] (A B cs : List V) (x cm : V) :
    (E (A ++ x :: (cs ++ [cm])) ++ E (cm :: x :: B)).Perm
      (E (A ++ x :: B) ++ (E (x :: (cs ++ [cm])) ++ [s(cm, x)])) := by
  rw [E_append A x B, E_append A x (cs ++ [cm]), E_cons_cons]
  rw [List.perm_iff_count]
  intro e
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

/-- Rotation: a path `A ++ x :: B` and a cycle through `x` whose other vertices avoid `A`
and whose last vertex avoids `B` form two paths. -/
theorem Dec.rot {K' : SimpleGraph V} {k : ℕ} (h : Dec K' k) {A B cs : List V} {x cm : V}
    (h1 : (A ++ x :: (cs ++ [cm])).Nodup) (h2 : (cm :: x :: B).Nodup)
    {M : List (Sym2 V)} (hM : M.Nodup)
    (hMp : M.Perm (E (A ++ x :: B) ++ (E (x :: (cs ++ [cm])) ++ [s(cm, x)])))
    (hd : ∀ a b, s(a, b) ∈ M → ¬ K'.Adj a b) {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ s(a, b) ∈ M ∨ K'.Adj a b) : Dec G (k + 2) := by
  classical
  exact h.two h1 h2 hM ((rot_perm A B cs x cm).trans hMp.symm) hd hG

/-- The edges of the triangle `x y z`. -/
def TriE (x y z a b : V) : Prop :=
  a ≠ b ∧ (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z)

theorem triE_iff {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) (a b : V) :
    s(a, b) ∈ [s(x, y), s(y, z), s(z, x)] ↔ TriE x y z a b := by
  simp only [List.mem_cons, Sym2.eq_iff, List.not_mem_nil, or_false, TriE]
  constructor
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
      simp_all [eq_comm]
  · rintro ⟨hab, rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> simp_all

theorem tri_nodup {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    [s(x, y), s(y, z), s(z, x)].Nodup := by
  have h1 : s(x, y) ≠ s(y, z) := by
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hxy h1
    · exact hzx h1.symm
  have h2 : s(x, y) ≠ s(z, x) := by
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨-, h1⟩)
    · exact hzx h1.symm
    · exact hyz h1
  have h3 : s(y, z) ≠ s(z, x) := by
    rw [Ne, Sym2.eq_iff]
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact hyz h1
    · exact hxy h1.symm
  simp [h1, h2, h3]

theorem TriE.symm12 {x y z a b : V} : TriE x y z a b ↔ TriE y x z a b := by
  unfold TriE
  tauto

theorem TriE.symm23 {x y z a b : V} : TriE x y z a b ↔ TriE x z y a b := by
  unfold TriE
  tauto

theorem TriE.rot {x y z a b : V} : TriE x y z a b ↔ TriE z x y a b := by
  unfold TriE
  tauto

/-- A triangle that meets a path in at most two vertices, the first being `x`. -/
theorem abs_rot {K' : SimpleGraph V} {k : ℕ} (h : Dec K' k) {A B : List V} {x y z : V}
    (hW : (A ++ x :: B).Nodup) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hyA : y ∉ A) (hzA : z ∉ A) (hzB : z ∉ B)
    (hdW : ∀ a b, s(a, b) ∈ E (A ++ x :: B) → ¬ K'.Adj a b)
    (hT : ∀ a b, TriE x y z a b → ¬ K'.Adj a b ∧ s(a, b) ∉ E (A ++ x :: B))
    {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ (s(a, b) ∈ E (A ++ x :: B) ∨ TriE x y z a b) ∨ K'.Adj a b) :
    Dec G (k + 2) := by
  refine h.rot (A := A) (B := B) (cs := [y]) (x := x) (cm := z)
    (M := E (A ++ x :: B) ++ [s(x, y), s(y, z), s(z, x)]) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append,
      List.not_mem_nil, List.nodup_nil] at hW ⊢
    grind
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hW ⊢
    grind
  · rw [List.nodup_append]
    refine ⟨nodup_E hW, tri_nodup hxy hyz hzx, ?_⟩
    intro e he e' he' hee
    subst hee
    induction e using Sym2.ind with
    | _ a b => exact (hT a b ((triE_iff hxy hyz hzx a b).mp he')).2 he
  · simp
  · intro a b hab
    rcases List.mem_append.mp hab with h1 | h1
    · exact hdW a b h1
    · exact (hT a b ((triE_iff hxy hyz hzx a b).mp h1)).1
  · intro a b
    rw [hG, List.mem_append, triE_iff hxy hyz hzx]

theorem tri3_perm [DecidableEq V] (A B1 C D : List V) (x y z w : V) :
    (E (A ++ [x, y, z, w]) ++ E ((x :: (B1 ++ y :: (C ++ [w]))).reverse ++ z :: D)).Perm
      (E (A ++ x :: (B1 ++ y :: (C ++ w :: z :: D))) ++ [s(x, y), s(y, z), s(z, x)]) := by
  have e1 : E (A ++ [x, y, z, w]) = E (A ++ [x]) ++ [s(x, y), s(y, z), s(w, z)] := by
    have : A ++ [x, y, z, w] = A ++ x :: [y, z, w] := rfl
    rw [this, E_append]
    simp [Sym2.eq_swap]
  have e2 : E ((x :: (B1 ++ y :: (C ++ [w]))).reverse ++ z :: D) =
      (s(z, x) :: E (x :: (B1 ++ y :: (C ++ [w])))).reverse ++ E (z :: D) := by
    rw [E_append, ← List.reverse_cons, E_reverse, E_cons_cons]
  have e3 : E (A ++ x :: (B1 ++ y :: (C ++ w :: z :: D))) =
      E (A ++ [x]) ++ (E (x :: (B1 ++ y :: (C ++ [w]))) ++ s(w, z) :: E (z :: D)) := by
    rw [E_append A x (B1 ++ y :: (C ++ w :: z :: D))]
    have h1 : x :: (B1 ++ y :: (C ++ w :: z :: D)) = (x :: (B1 ++ y :: C)) ++ w :: z :: D := by
      simp
    have h2 : (x :: (B1 ++ y :: C)) ++ [w] = x :: (B1 ++ y :: (C ++ [w])) := by simp
    rw [h1, E_append (x :: (B1 ++ y :: C)) w (z :: D), E_cons_cons w z D, h2]
  rw [e1, e2, e3, List.perm_iff_count]
  intro e
  simp only [List.count_append, List.count_cons, List.count_nil, List.count_reverse]
  omega

/-- A triangle with all three vertices on a path, met in the order `x`, `y`, `z`. -/
theorem abs_tri3 {K' : SimpleGraph V} {k : ℕ} (h : Dec K' k) {A B1 C' D : List V} {x y z : V}
    (hW : (A ++ x :: (B1 ++ y :: (C' ++ z :: D))).Nodup)
    (hdW : ∀ a b, s(a, b) ∈ E (A ++ x :: (B1 ++ y :: (C' ++ z :: D))) → ¬ K'.Adj a b)
    (hT : ∀ a b, TriE x y z a b →
      ¬ K'.Adj a b ∧ s(a, b) ∉ E (A ++ x :: (B1 ++ y :: (C' ++ z :: D))))
    {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔
      (s(a, b) ∈ E (A ++ x :: (B1 ++ y :: (C' ++ z :: D))) ∨ TriE x y z a b) ∨ K'.Adj a b) :
    Dec G (k + 2) := by
  classical
  have hxy : x ≠ y := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at hW
    grind
  have hyz : y ≠ z := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at hW
    grind
  have hzx : z ≠ x := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append] at hW
    grind
  rcases List.eq_nil_or_concat C' with rfl | ⟨C, w, rfl⟩
  · exfalso
    refine (hT y z ⟨hyz, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩).2 ?_
    rw [mem_E_append]
    right
    have : x :: (B1 ++ y :: ([] ++ z :: D)) = (x :: B1) ++ y :: z :: D := by simp
    rw [this, mem_E_append]
    right
    simp
  · have hCw : C.concat w ++ z :: D = C ++ w :: z :: D := by simp
    rw [hCw] at hW hdW hT hG
    refine h.two (N1 := A ++ [x, y, z, w])
      (N2 := (x :: (B1 ++ y :: (C ++ [w]))).reverse ++ z :: D)
      (M := E (A ++ x :: (B1 ++ y :: (C ++ w :: z :: D))) ++ [s(x, y), s(y, z), s(z, x)])
      ?_ ?_ ?_ (tri3_perm A B1 C D x y z w) ?_ ?_
    · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append,
        List.not_mem_nil, List.nodup_nil] at hW ⊢
      grind
    · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append,
        List.nodup_reverse, List.mem_reverse, List.reverse_cons, List.reverse_append,
        List.not_mem_nil, List.nodup_nil] at hW ⊢
      grind
    · rw [List.nodup_append]
      refine ⟨nodup_E hW, tri_nodup hxy hyz hzx, ?_⟩
      intro e he e' he' hee
      subst hee
      induction e using Sym2.ind with
      | _ a b => exact (hT a b ((triE_iff hxy hyz hzx a b).mp he')).2 he
    · intro a b hab
      rcases List.mem_append.mp hab with h1 | h1
      · exact hdW a b h1
      · exact (hT a b ((triE_iff hxy hyz hzx a b).mp h1)).1
    · intro a b
      rw [hG, List.mem_append, triE_iff hxy hyz hzx]

/-- A triangle whose first vertex on the path `A ++ x :: B` is `x`. -/
theorem abs_core {K' : SimpleGraph V} {k : ℕ} (h : Dec K' k) {A B : List V} {x y z : V}
    (hW : (A ++ x :: B).Nodup) (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x)
    (hyA : y ∉ A) (hzA : z ∉ A)
    (hdW : ∀ a b, s(a, b) ∈ E (A ++ x :: B) → ¬ K'.Adj a b)
    (hT : ∀ a b, TriE x y z a b → ¬ K'.Adj a b ∧ s(a, b) ∉ E (A ++ x :: B))
    {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ (s(a, b) ∈ E (A ++ x :: B) ∨ TriE x y z a b) ∨ K'.Adj a b) :
    Dec G (k + 2) := by
  by_cases hz : z ∈ B
  · by_cases hy : y ∈ B
    · obtain ⟨B1, B2, rfl⟩ := List.append_of_mem hy
      rcases List.mem_append.mp hz with hz1 | hz2
      · obtain ⟨B1a, B1b, rfl⟩ := List.append_of_mem hz1
        have e : B1a ++ z :: B1b ++ y :: B2 = B1a ++ z :: (B1b ++ y :: B2) := by simp
        rw [e] at hW hdW hT hG
        exact abs_tri3 h hW hdW (fun a b hab => hT a b (TriE.symm23.mp hab))
          (fun a b => by rw [hG, TriE.symm23])
      · rcases List.mem_cons.mp hz2 with rfl | hz2
        · exact absurd rfl hyz
        · obtain ⟨C', D, rfl⟩ := List.append_of_mem hz2
          exact abs_tri3 h hW hdW hT hG
    · exact abs_rot h hW hzx.symm hyz.symm hxy.symm hzA hyA hy hdW
        (fun a b hab => hT a b (TriE.symm23.mp hab)) (fun a b => by rw [hG, TriE.symm23])
  · exact abs_rot h hW hxy hyz hzx hyA hzA hz hdW hT hG

/-- Paper, Lemma 1 (one triangle at a time): a triangle that is edge-disjoint from a
decomposed graph and has a vertex on one of its edges costs one more path. -/
theorem Dec.abs_tri {K : SimpleGraph V} {k : ℕ} (h : Dec K k) {x y z : V} (hxy : x ≠ y)
    (hyz : y ≠ z) (hzx : z ≠ x) (hK : ∀ a b, TriE x y z a b → ¬ K.Adj a b) {c : V}
    (hxc : K.Adj x c) {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ K.Adj a b ∨ TriE x y z a b) : Dec G (k + 1) := by
  obtain ⟨W, K', hW, hxW, hk, hdec, hKW, hdis⟩ := h.splitoff hxc
  have hT : ∀ a b, TriE x y z a b → ¬ K'.Adj a b ∧ s(a, b) ∉ E W := fun a b hab =>
    ⟨fun h' => hK a b hab ((hKW a b).mpr (Or.inr h')),
      fun h' => hK a b hab ((hKW a b).mpr (Or.inl h'))⟩
  have hG' : ∀ a b, G.Adj a b ↔ (s(a, b) ∈ E W ∨ TriE x y z a b) ∨ K'.Adj a b := fun a b => by
    rw [hG, hKW]
    tauto
  obtain ⟨A, x1, B, rfl, hx1, hA⟩ :=
    first_sat (fun u => u = x ∨ u = y ∨ u = z) ⟨x, (mem_E_mem hxW).1, Or.inl rfl⟩
  have hk' : k - 1 + 2 = k + 1 := by omega
  rw [← hk']
  have hxA : x ∉ A := fun hm => hA x hm (Or.inl rfl)
  have hyA : y ∉ A := fun hm => hA y hm (Or.inr (Or.inl rfl))
  have hzA : z ∉ A := fun hm => hA z hm (Or.inr (Or.inr rfl))
  rcases hx1 with rfl | rfl | rfl
  · exact abs_core hdec hW hxy hyz hzx hyA hzA hdis hT hG'
  · exact abs_core hdec hW hxy.symm hzx.symm hyz.symm hxA hzA hdis
      (fun a b hab => hT a b (TriE.symm12.mp hab)) (fun a b => by rw [hG', TriE.symm12])
  · exact abs_core hdec hW hzx hxy hyz hxA hyA hdis
      (fun a b hab => hT a b (TriE.rot.mpr hab)) (fun a b => by rw [hG', TriE.rot])

/-- Paper, Subclaim 1 for a 4-cycle `u p v c` whose vertices `u`, `v` are isolated in the
decomposed graph. -/
theorem Dec.rot4 {K : SimpleGraph V} {k : ℕ} (h : Dec K k) {u p v c : V}
    (hd : [u, p, v, c].Nodup) (hu : ∀ a, ¬ K.Adj u a) (hv : ∀ a, ¬ K.Adj v a) {d : V}
    (hpd : K.Adj p d) {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ K.Adj a b ∨ s(a, b) ∈ [s(u, p), s(p, v), s(v, c), s(c, u)]) :
    Dec G (k + 1) := by
  obtain ⟨W, K', hW, hpW, hk, hdec, hKW, hdis⟩ := h.splitoff hpd
  have hk' : k - 1 + 2 = k + 1 := by omega
  rw [← hk']
  have hne : E W ≠ [] := List.ne_nil_of_mem hpW
  have huW : u ∉ W := fun hm => by
    obtain ⟨e, he⟩ := exists_mem_E hne hm
    exact hu e ((hKW u e).mpr (Or.inl he))
  have hvW : v ∉ W := fun hm => by
    obtain ⟨e, he⟩ := exists_mem_E hne hm
    exact hv e ((hKW v e).mpr (Or.inl he))
  obtain ⟨A, x, B, rfl, hx, hA⟩ :=
    first_sat (fun a => a = p ∨ a = c) ⟨p, (mem_E_mem hpW).1, Or.inl rfl⟩
  have key : ∀ o : V, o ∉ A → [u, x, v, o].Nodup →
      (∀ a b, s(a, b) ∈ [s(u, p), s(p, v), s(v, c), s(c, u)] ↔
        s(a, b) ∈ [s(x, v), s(v, o), s(o, u), s(u, x)]) → Dec G (k - 1 + 2) := by
    intro o hoA hd' hiff
    have hc4 : ∀ a b, s(a, b) ∈ [s(x, v), s(v, o), s(o, u), s(u, x)] → ¬ K.Adj a b := by
      intro a b hab hadj
      simp only [List.mem_cons, Sym2.eq_iff, List.not_mem_nil, or_false] at hab
      rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hv _ hadj.symm
      · exact hv _ hadj
      · exact hv _ hadj
      · exact hv _ hadj.symm
      · exact hu _ hadj.symm
      · exact hu _ hadj
      · exact hu _ hadj
      · exact hu _ hadj.symm
    refine hdec.rot (A := A) (B := B) (cs := [v, o]) (x := x) (cm := u)
      (M := E (A ++ x :: B) ++ [s(x, v), s(v, o), s(o, u), s(u, x)]) ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append,
        List.not_mem_nil, List.nodup_nil] at hW hd' huW hvW ⊢
      grind
    · simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append,
        List.not_mem_nil, List.nodup_nil] at hW hd' huW hvW ⊢
      grind
    · rw [List.nodup_append]
      refine ⟨nodup_E hW, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, Sym2.eq_iff, List.not_mem_nil,
          List.nodup_nil] at hd' ⊢
        grind
      · intro e he e' he' hee
        subst hee
        induction e using Sym2.ind with
        | _ a b => exact hc4 a b he' ((hKW a b).mpr (Or.inl he))
    · simp
    · intro a b hab
      rcases List.mem_append.mp hab with h1 | h1
      · exact hdis a b h1
      · exact fun h' => hc4 a b h1 ((hKW a b).mpr (Or.inr h'))
    · intro a b
      rw [hG, hKW, List.mem_append, hiff]
      tauto
  have hd0 := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil] at hd0
  rcases hx with rfl | rfl
  · refine key c (fun hm => hA c hm (Or.inr rfl)) ?_ ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
      grind
    · intro a b
      simp only [List.mem_cons, List.not_mem_nil]
      tauto
  · refine key p (fun hm => hA p hm (Or.inl rfl)) ?_ ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
      grind
    · intro a b
      have e1 : s(x, v) = s(v, x) := Sym2.eq_swap
      have e2 : s(v, p) = s(p, v) := Sym2.eq_swap
      have e3 : s(p, u) = s(u, p) := Sym2.eq_swap
      have e4 : s(u, x) = s(x, u) := Sym2.eq_swap
      simp only [e1, e2, e3, e4, List.mem_cons, List.not_mem_nil]
      tauto

/-- The number of vertices that lie on an edge. -/
noncomputable def nz (G : SimpleGraph V) : ℕ := G.support.ncard

/-- 2-degenerate: every nonempty vertex set has a vertex with at most two neighbours in it. -/
def Deg2 (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ v ∈ S, ∀ a b c, a ∈ S → b ∈ S → c ∈ S →
    G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ a = c ∨ b = c

theorem Deg2.mono {G H : SimpleGraph V} (hG : Deg2 G) (h : ∀ a b, H.Adj a b → G.Adj a b) :
    Deg2 H := by
  intro S hS
  obtain ⟨v, hv, hv'⟩ := hG S hS
  exact ⟨v, hv, fun a b c ha hb hc h1 h2 h3 =>
    hv' a b c ha hb hc (h _ _ h1) (h _ _ h2) (h _ _ h3)⟩

/-- `x y z` span a connected component that is a triangle. -/
def TriComp (G : SimpleGraph V) (x y z : V) : Prop :=
  G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ (∀ a, G.Adj x a → a = y ∨ a = z) ∧
    (∀ a, G.Adj y a → a = x ∨ a = z) ∧ (∀ a, G.Adj z a → a = x ∨ a = y)

def NoTri (G : SimpleGraph V) : Prop := ∀ x y z, ¬ TriComp G x y z

/-- The induction hypothesis: the theorem for graphs with fewer than `n` non-isolated vertices. -/
def IH (V : Type) (n : ℕ) : Prop :=
  ∀ H : SimpleGraph V, Deg2 H → NoTri H → nz H < n → ∃ k, 2 * k ≤ nz H ∧ Dec H k

def triG (x y z : V) : SimpleGraph V where
  Adj := TriE x y z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem nz_add_two_le [Finite V] {K G : SimpleGraph V} (hKG : ∀ a b, K.Adj a b → G.Adj a b)
    {u v : V} (huv : u ≠ v) (hu : ∃ c, G.Adj u c) (hv : ∃ c, G.Adj v c)
    (huK : ∀ c, ¬ K.Adj u c) (hvK : ∀ c, ¬ K.Adj v c) : nz K + 2 ≤ nz G := by
  unfold nz
  have h1 : insert u (insert v K.support) ⊆ G.support := by
    intro a ha
    rcases ha with rfl | rfl | ha
    · exact hu
    · exact hv
    · obtain ⟨c, hc⟩ := ha
      exact ⟨c, hKG _ _ hc⟩
  have h2 : (insert u (insert v K.support)).ncard = K.support.ncard + 2 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem]
    · rintro ⟨c, hc⟩
      exact hvK c hc
    · rintro (rfl | ⟨c, hc⟩)
      · exact huv rfl
      · exact huK c hc
  have := Set.ncard_le_ncard h1 (Set.toFinite _)
  omega

theorem nz_add_le [Finite V] {A B G : SimpleGraph V} (hA : ∀ a b, A.Adj a b → G.Adj a b)
    (hB : ∀ a b, B.Adj a b → G.Adj a b) (hd : ∀ a c d, A.Adj a c → ¬ B.Adj a d) :
    nz A + nz B ≤ nz G := by
  unfold nz
  have h1 : A.support ∪ B.support ⊆ G.support := by
    rintro a (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨c, hA _ _ hc⟩
    · exact ⟨c, hB _ _ hc⟩
  have h2 : Disjoint A.support B.support := by
    rw [Set.disjoint_left]
    rintro a ⟨c, hc⟩ ⟨d, hd'⟩
    exact hd a c d hc hd'
  have := Set.ncard_le_ncard h1 (Set.toFinite _)
  rw [Set.ncard_union_eq h2] at this
  exact this

/-- Two subgraphs that share at most the vertex `x` and both miss a vertex `v` of `G`. -/
theorem nz_add_le' [Finite V] {A B G : SimpleGraph V} (hA : ∀ a b, A.Adj a b → G.Adj a b)
    (hB : ∀ a b, B.Adj a b → G.Adj a b) {x v : V}
    (hx : ∀ a c d, A.Adj a c → B.Adj a d → a = x) (hv : ∃ c, G.Adj v c)
    (hvA : ∀ c, ¬ A.Adj v c) (hvB : ∀ c, ¬ B.Adj v c) : nz A + nz B ≤ nz G := by
  unfold nz
  have h1 : insert v (A.support ∪ B.support) ⊆ G.support := by
    rintro a (rfl | ⟨c, hc⟩ | ⟨c, hc⟩)
    · exact hv
    · exact ⟨c, hA _ _ hc⟩
    · exact ⟨c, hB _ _ hc⟩
  have h2 : (insert v (A.support ∪ B.support)).ncard = (A.support ∪ B.support).ncard + 1 := by
    rw [Set.ncard_insert_of_notMem]
    rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact hvA c hc
    · exact hvB c hc
  have h3 : (A.support ∩ B.support).ncard ≤ 1 := by
    have : A.support ∩ B.support ⊆ {x} := by
      rintro a ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
      exact hx a c d hc hd
    have := Set.ncard_le_ncard this (Set.toFinite _)
    simpa using this
  have h4 := Set.ncard_union_add_ncard_inter A.support B.support
  have := Set.ncard_le_ncard h1 (Set.toFinite _)
  omega

theorem TriComp.triE {K : SimpleGraph V} {x y z : V} (hT : TriComp K x y z) {p q : V}
    (h : TriE x y z p q) : K.Adj p q := by
  obtain ⟨h1, h2, h3, -⟩ := hT
  obtain ⟨hpq, rfl | rfl | rfl, rfl | rfl | rfl⟩ := h
  · exact absurd rfl hpq
  · exact h1
  · exact h3.symm
  · exact h1.symm
  · exact absurd rfl hpq
  · exact h2
  · exact h3
  · exact h2.symm
  · exact absurd rfl hpq

/-- A vertex of a triangle component has two distinct neighbours. -/
theorem TriComp.two {K : SimpleGraph V} {x y z : V} (hT : TriComp K x y z) {a : V}
    (ha : a = x ∨ a = y ∨ a = z) : ∃ b c, b ≠ c ∧ K.Adj a b ∧ K.Adj a c ∧
      TriE x y z a b ∧ TriE x y z a c ∧ ∀ d, K.Adj a d → TriE x y z a d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT
  have hxy := h1.ne
  have hyz := h2.ne
  have hzx := h3.ne
  rcases ha with rfl | rfl | rfl
  · refine ⟨y, z, hyz, h1, h3.symm, ⟨hxy, by simp, by simp⟩, ⟨hzx.symm, by simp, by simp⟩, ?_⟩
    intro d hd
    refine ⟨hd.ne, by simp, ?_⟩
    rcases h4 d hd with rfl | rfl <;> simp
  · refine ⟨x, z, hzx.symm, h1.symm, h2, ⟨hxy.symm, by simp, by simp⟩, ⟨hyz, by simp, by simp⟩,
      ?_⟩
    intro d hd
    refine ⟨hd.ne, by simp, ?_⟩
    rcases h5 d hd with rfl | rfl <;> simp
  · refine ⟨x, y, hxy, h3, h2.symm, ⟨hzx, by simp, by simp⟩, ⟨hyz.symm, by simp, by simp⟩, ?_⟩
    intro d hd
    refine ⟨hd.ne, by simp, ?_⟩
    rcases h6 d hd with rfl | rfl <;> simp

theorem Dec.abs_tri' {K : SimpleGraph V} {k : ℕ} (h : Dec K k) {x y z : V} (hxy : x ≠ y)
    (hyz : y ≠ z) (hzx : z ≠ x) (hK : ∀ a b, TriE x y z a b → ¬ K.Adj a b) {a c : V}
    (ha : a = x ∨ a = y ∨ a = z) (hac : K.Adj a c) {G : SimpleGraph V}
    (hG : ∀ a b, G.Adj a b ↔ K.Adj a b ∨ TriE x y z a b) : Dec G (k + 1) := by
  rcases ha with rfl | rfl | rfl
  · exact Dec.abs_tri h hxy hyz hzx hK hac hG
  · exact Dec.abs_tri h hxy.symm hzx.symm hyz.symm (fun p q hpq => hK p q (TriE.symm12.mp hpq)) hac
      (fun p q => by rw [hG, TriE.symm12])
  · exact Dec.abs_tri h hzx hxy hyz (fun p q hpq => hK p q (TriE.rot.mpr hpq)) hac
      (fun p q => by rw [hG, TriE.rot])

/-- Paper, Lemma 1 and Observation 1 combined. `K` is what is left of a graph after removing
an already decomposed part `R` and a pendant path `w :: us`; the triangle components of `K`
are moved into `R` one at a time. -/
theorem absorb [Finite V] {n : ℕ} (hIH : IH V n) {G₀ : SimpleGraph V} (hdeg : Deg2 G₀) {w : V}
    {us : List V} (hq : (w :: us).Nodup) :
    ∀ m (K R : SimpleGraph V) (r : ℕ), nz K ≤ m → nz K < n → (∀ a b, K.Adj a b → G₀.Adj a b) →
      Dec R r → (∀ a b, K.Adj a b → ¬ R.Adj a b) →
      (us ≠ [] → ∃ c, K.Adj w c ∧ ∀ c', K.Adj w c' → c' = c) →
      (∀ u ∈ us, ∀ c, ¬ K.Adj u c) →
      (∀ a b, s(a, b) ∈ E (w :: us) → ¬ R.Adj a b) →
      (∀ x y z, TriComp K x y z → ∃ a c, (a = x ∨ a = y ∨ a = z) ∧ R.Adj a c) →
      ∃ k, 2 * k ≤ nz K ∧ ∀ G : SimpleGraph V,
        (∀ a b, G.Adj a b ↔ K.Adj a b ∨ R.Adj a b ∨ s(a, b) ∈ E (w :: us)) → Dec G (r + k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro K R r hm hn hKG hR hKR hpend hiso hqR htri
    by_cases hnt : NoTri K
    · obtain ⟨k, hk, hdK⟩ := hIH K (hdeg.mono hKG) hnt hn
      refine ⟨k, hk, fun G hG => ?_⟩
      by_cases hus : us = []
      · subst hus
        refine hR.union hdK (fun a b h1 h2 => hKR a b h2 h1) (fun a b => ?_)
        rw [hG]
        simp
        tauto
      · obtain ⟨c, hwc, huniq⟩ := hpend hus
        have hK2 : Dec (K ⊔ SimpleGraph.fromEdgeSet {e | e ∈ E (w :: us)}) k := by
          refine hdK.ext hwc huniq hq hiso (fun a b => ?_)
          simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
          exact ⟨fun h => h.imp id (fun h => h.1), fun h => h.imp id (fun h => ⟨h, ne_of_mem_E hq h⟩)⟩
        refine hR.union hK2 ?_ (fun a b => ?_)
        · intro a b h1 h2
          simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at h2
          rcases h2 with h2 | h2
          · exact hKR a b h2 h1
          · exact hqR a b h2.1 h1
        · rw [hG]
          simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
          constructor
          · rintro (h | h | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨h, ne_of_mem_E hq h⟩)
          · rintro (h | h | h)
            · exact Or.inr (Or.inl h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h.1)
    · unfold NoTri at hnt
      push Not at hnt
      obtain ⟨x, y, z, hT⟩ := hnt
      obtain ⟨a, c, ha, hac⟩ := htri x y z hT
      have hxy := hT.1.ne
      have hyz := hT.2.1.ne
      have hzx := hT.2.2.1.ne
      have hR' : Dec (R ⊔ triG x y z) (r + 1) :=
        hR.abs_tri' hxy hyz hzx (fun p q h1 h2 => hKR p q (hT.triE h1) h2) ha hac
          (fun p q => by simp [triG])
      have hK'K : ∀ p q, (K \ triG x y z).Adj p q → K.Adj p q := fun p q h => h.1
      have hTiso : ∀ p, (p = x ∨ p = y ∨ p = z) → ∀ d, ¬ (K \ triG x y z).Adj p d := by
        intro p hp d hd
        obtain ⟨b, c, -, -, -, -, -, hall⟩ := hT.two hp
        exact hd.2 (hall d hd.1)
      have hnz : nz (K \ triG x y z) + 2 ≤ nz K :=
        nz_add_two_le hK'K hxy ⟨y, hT.1⟩ ⟨x, hT.1.symm⟩ (hTiso x (Or.inl rfl))
          (hTiso y (Or.inr (Or.inl rfl)))
      have c1 : ∀ p q, (K \ triG x y z).Adj p q → ¬ (R ⊔ triG x y z).Adj p q := by
        intro p q h1 h2
        rcases h2 with h2 | h2
        · exact hKR p q h1.1 h2
        · exact h1.2 h2
      have c2 : us ≠ [] → ∃ c, (K \ triG x y z).Adj w c ∧
          ∀ c', (K \ triG x y z).Adj w c' → c' = c := by
        intro hus
        obtain ⟨c0, hwc, huniq⟩ := hpend hus
        refine ⟨c0, ⟨hwc, fun hTe => ?_⟩, fun c' hc' => huniq c' hc'.1⟩
        obtain ⟨b1, b2, hb, h1, h2, -⟩ := hT.two hTe.2.1
        exact hb ((huniq b1 h1).trans (huniq b2 h2).symm)
      have c3 : ∀ u ∈ us, ∀ c, ¬ (K \ triG x y z).Adj u c := fun u hu c' hc' =>
        hiso u hu c' hc'.1
      have c4 : ∀ a b, s(a, b) ∈ E (w :: us) → ¬ (R ⊔ triG x y z).Adj a b := by
        intro p q hpq hR2
        rcases hR2 with hR2 | hR2
        · exact hqR p q hpq hR2
        · have hne := ne_of_mem_E hq hpq
          obtain ⟨hp, hq'⟩ := mem_E_mem hpq
          have hKpq := hT.triE hR2
          rcases List.mem_cons.mp hp with rfl | hp
          · rcases List.mem_cons.mp hq' with rfl | hq'
            · exact hne rfl
            · exact hiso q hq' _ hKpq.symm
          · exact hiso p hp _ hKpq
      have c5 : ∀ x' y' z', TriComp (K \ triG x y z) x' y' z' →
          ∃ a c, (a = x' ∨ a = y' ∨ a = z') ∧ (R ⊔ triG x y z).Adj a c := by
        intro x' y' z' hT'
        have hout : ∀ p, (∃ d, (K \ triG x y z).Adj p d) → ∀ d, K.Adj p d →
            (K \ triG x y z).Adj p d := by
          intro p ⟨d0, hd0⟩ d hd
          refine ⟨hd, fun hTe => ?_⟩
          exact hTiso p hTe.2.1 d0 hd0
        have hT2 : TriComp K x' y' z' := by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT'
          exact ⟨h1.1, h2.1, h3.1, fun a ha => h4 a (hout x' ⟨y', h1⟩ a ha),
            fun a ha => h5 a (hout y' ⟨z', h2⟩ a ha), fun a ha => h6 a (hout z' ⟨x', h3⟩ a ha)⟩
        obtain ⟨a', c', ha', hac'⟩ := htri x' y' z' hT2
        exact ⟨a', c', ha', Or.inl hac'⟩
      obtain ⟨k', hk', hdec'⟩ := ih (nz (K \ triG x y z)) (by omega) (K \ triG x y z)
        (R ⊔ triG x y z) (r + 1) le_rfl (by omega) (fun p q h => hKG p q h.1) hR' c1 c2 c3 c4 c5
      refine ⟨k' + 1, by omega, fun G hG => ?_⟩
      have h1 : r + 1 + k' = r + (k' + 1) := by omega
      rw [← h1]
      refine hdec' G (fun p q => ?_)
      rw [hG]
      change K.Adj p q ∨ R.Adj p q ∨ s(p, q) ∈ E (w :: us) ↔
        (K.Adj p q ∧ ¬ TriE x y z p q) ∨ (R.Adj p q ∨ TriE x y z p q) ∨ s(p, q) ∈ E (w :: us)
      constructor
      · rintro (h | h | h)
        · by_cases ht : TriE x y z p q
          · exact Or.inr (Or.inl (Or.inr ht))
          · exact Or.inl ⟨h, ht⟩
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inr h)
      · rintro (h | (h | h) | h)
        · exact Or.inl h.1
        · exact Or.inr (Or.inl h)
        · exact Or.inl (hT.triE h)
        · exact Or.inr (Or.inr h)

/-- The graph `G` without the edges in the list `M`. -/
def rem (G : SimpleGraph V) (M : List (Sym2 V)) : SimpleGraph V := G.deleteEdges {e | e ∈ M}

theorem rem_adj {G : SimpleGraph V} {M : List (Sym2 V)} {a b : V} :
    (rem G M).Adj a b ↔ G.Adj a b ∧ s(a, b) ∉ M := by
  simp [rem]

/-- The reduction step used throughout: remove a path `P` and a pendant path `w :: us` so that
two vertices become isolated. -/
theorem reduce [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {P : List V} (hP : P.Nodup)
    (hPG : ∀ a b, s(a, b) ∈ E P → G.Adj a b) {w : V} {us : List V} (hq : (w :: us).Nodup)
    (hqG : ∀ a b, s(a, b) ∈ E (w :: us) → G.Adj a b)
    (hPq : ∀ e, e ∈ E P → e ∉ E (w :: us))
    (hpend : us ≠ [] → ∃ c, (rem G (E P ++ E (w :: us))).Adj w c ∧
      ∀ c', (rem G (E P ++ E (w :: us))).Adj w c' → c' = c)
    (hiso : ∀ u ∈ us, ∀ c, ¬ (rem G (E P ++ E (w :: us))).Adj u c)
    {u v : V} (huv : u ≠ v) (hu : ∃ c, G.Adj u c) (hv : ∃ c, G.Adj v c)
    (huK : ∀ c, ¬ (rem G (E P ++ E (w :: us))).Adj u c)
    (hvK : ∀ c, ¬ (rem G (E P ++ E (w :: us))).Adj v c) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hKG : ∀ a b, (rem G (E P ++ E (w :: us))).Adj a b → G.Adj a b := fun a b h =>
    (rem_adj.mp h).1
  have hnz := nz_add_two_le hKG huv hu hv huK hvK
  have hR : Dec (SimpleGraph.fromEdgeSet {e | e ∈ E P}) (0 + 1) := by
    refine (Dec.zero (G := (⊥ : SimpleGraph V)) (by simp)).cons hP (by simp) (fun a b => ?_)
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.bot_adj, or_false]
    exact ⟨fun h => h.1, fun h => ⟨h, ne_of_mem_E hP h⟩⟩
  have c1 : ∀ a b, (rem G (E P ++ E (w :: us))).Adj a b →
      ¬ (SimpleGraph.fromEdgeSet {e | e ∈ E P}).Adj a b := by
    intro a b h1 h2
    simp only [rem_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, List.mem_append] at h1 h2
    exact h1.2 (Or.inl h2.1)
  have c2 : ∀ a b, s(a, b) ∈ E (w :: us) →
      ¬ (SimpleGraph.fromEdgeSet {e | e ∈ E P}).Adj a b := by
    intro a b h1 h2
    simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at h2
    exact hPq _ h2.1 h1
  have c3 : ∀ x y z, TriComp (rem G (E P ++ E (w :: us))) x y z →
      ∃ a c, (a = x ∨ a = y ∨ a = z) ∧ (SimpleGraph.fromEdgeSet {e | e ∈ E P}).Adj a c := by
    intro x y z hT
    by_contra hcon
    push Not at hcon
    refine hnt x y z ?_
    have hnb : ∀ p, (p = x ∨ p = y ∨ p = z) → ∀ d, G.Adj p d →
        (rem G (E P ++ E (w :: us))).Adj p d := by
      intro p hp d hd
      rw [rem_adj]
      refine ⟨hd, fun hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · refine hcon p d hp ?_
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
        exact ⟨hm, hd.ne⟩
      · obtain ⟨b1, b2, hb, h1, h2, -⟩ := hT.two hp
        have hus : us ≠ [] := by
          rintro rfl
          simp at hm
        rcases List.mem_cons.mp (mem_E_mem hm).1 with rfl | hpu
        · obtain ⟨c0, -, huniq⟩ := hpend hus
          exact hb ((huniq b1 h1).trans (huniq b2 h2).symm)
        · exact hiso p hpu b1 h1
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT
    exact ⟨hKG _ _ h1, hKG _ _ h2, hKG _ _ h3,
      fun a ha => h4 a (hnb x (Or.inl rfl) a ha),
      fun a ha => h5 a (hnb y (Or.inr (Or.inl rfl)) a ha),
      fun a ha => h6 a (hnb z (Or.inr (Or.inr rfl)) a ha)⟩
  obtain ⟨k, hk, hdec⟩ := absorb hIH hdeg hq (nz (rem G (E P ++ E (w :: us))))
    (rem G (E P ++ E (w :: us))) (SimpleGraph.fromEdgeSet {e | e ∈ E P}) (0 + 1) le_rfl
    (by omega) hKG hR c1 hpend hiso c2 c3
  refine ⟨0 + 1 + k, by omega, hdec G (fun a b => ?_)⟩
  simp only [rem_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · intro h
    by_cases h1 : s(a, b) ∈ E P
    · exact Or.inr (Or.inl ⟨h1, h.ne⟩)
    · by_cases h2 : s(a, b) ∈ E (w :: us)
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨h, fun h3 => h3.elim h1 h2⟩
  · rintro (h | h | h)
    · exact h.1
    · exact hPG a b h.1
    · exact hqG a b h

/-- `G` with the vertex `x` made isolated. -/
def del (G : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ≠ x ∧ b ≠ x
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The edges of `G` with an end in `J`. -/
def touch (G : SimpleGraph V) (J : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ J ∨ b ∈ J)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The edges of `G` with no end in `J`. -/
def avoid (G : SimpleGraph V) (J : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∉ J ∧ b ∉ J
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- `l` is the vertex list of a path from `a` to `b` in `H`. -/
inductive Pth (H : SimpleGraph V) : V → V → List V → Prop
  | single (a : V) : Pth H a a [a]
  | cons {a b c : V} {l : List V} : H.Adj a b → Pth H b c l → a ∉ l → Pth H a c (a :: l)

section
variable {H G : SimpleGraph V} {a b c : V} {l : List V}

theorem Pth.nodup (h : Pth H a b l) : l.Nodup := by
  induction h with
  | single a => simp
  | cons _ _ hn ih => exact List.nodup_cons.mpr ⟨hn, ih⟩

theorem Pth.head_eq (h : Pth H a b l) : ∃ t, l = a :: t := by
  cases h with
  | single => exact ⟨[], rfl⟩
  | cons _ _ _ => exact ⟨_, rfl⟩

theorem Pth.mem_left (h : Pth H a b l) : a ∈ l := by
  obtain ⟨t, rfl⟩ := h.head_eq
  simp

theorem Pth.mem_right (h : Pth H a b l) : b ∈ l := by
  induction h with
  | single a => simp
  | cons _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Pth.eq_single (h : Pth H a a l) : l = [a] := by
  cases h with
  | single => rfl
  | cons _ hp hn => exact absurd hp.mem_right hn

theorem Pth.adj (h : Pth H a b l) : ∀ p q, s(p, q) ∈ E l → H.Adj p q := by
  induction h with
  | single a => simp
  | cons hadj hp _ ih =>
    intro p q hpq
    obtain ⟨t, rfl⟩ := hp.head_eq
    simp only [E_cons_cons, List.mem_cons] at hpq
    rcases hpq with hpq | hpq
    · rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · exact ih p q hpq

theorem Pth.mono (h : Pth H a b l) (hHG : ∀ p q, H.Adj p q → G.Adj p q) : Pth G a b l := by
  induction h with
  | single a => exact Pth.single a
  | cons hadj _ hn ih => exact Pth.cons (hHG _ _ hadj) ih hn

theorem Pth.shape_head (h : Pth H a b l) (hab : a ≠ b) : ∃ s r, l = a :: s :: r ∧ H.Adj a s := by
  cases h with
  | single => exact absurd rfl hab
  | cons hadj hp _ =>
    obtain ⟨t, rfl⟩ := hp.head_eq
    exact ⟨_, t, rfl, hadj⟩

theorem Pth.shape_last (h : Pth H a b l) (hab : a ≠ b) :
    ∃ m p, l = m ++ [p, b] ∧ H.Adj p b := by
  induction h with
  | single a => exact absurd rfl hab
  | @cons a b' c l' hadj hp _ ih =>
    by_cases hbc : b' = c
    · subst hbc
      have := hp.eq_single
      subst this
      exact ⟨[], a, rfl, hadj⟩
    · obtain ⟨m, p, rfl, hpc⟩ := ih hbc
      exact ⟨a :: m, p, rfl, hpc⟩

theorem Pth.suffix_aux (h : Pth H a c l) :
    ∀ l1 t l2, l = l1 ++ t :: l2 → Pth H t c (t :: l2) := by
  induction h with
  | single a =>
    intro l1 t l2 heq
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact Pth.single _
    | cons d l1 => simp at heq
  | @cons a b' c l' hadj hp hn ih =>
    intro l1 t l2 heq
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact Pth.cons hadj hp hn
    | cons d l1 =>
      simp only [List.cons_append, List.cons.injEq] at heq
      exact ih l1 t l2 heq.2

theorem Pth.suffix {l1 l2 : List V} {t : V} (h : Pth H a c (l1 ++ t :: l2)) :
    Pth H t c (t :: l2) :=
  h.suffix_aux l1 t l2 rfl

theorem Pth.snoc_aux (h : Pth H a b l) : ∀ c, H.Adj b c → c ∉ l → Pth H a c (l ++ [c]) := by
  induction h with
  | single a =>
    intro c hbc hc
    have hc' : a ≠ c := fun h => hc (by simp [h])
    exact Pth.cons hbc (Pth.single c) (by simpa using hc')
  | @cons a b' c' l' hadj hp hn ih =>
    intro c hbc hc
    have h1 : c ≠ a := fun h => hc (by simp [h])
    have h2 : c ∉ l' := fun h => hc (List.mem_cons_of_mem _ h)
    refine Pth.cons hadj (ih c hbc h2) (fun hm => ?_)
    rcases List.mem_append.mp hm with h | h
    · exact hn h
    · exact h1 (List.mem_singleton.mp h).symm

theorem Pth.snoc (h : Pth H a b l) (hbc : H.Adj b c) (hc : c ∉ l) : Pth H a c (l ++ [c]) :=
  h.snoc_aux c hbc hc

theorem Pth.reverse (h : Pth H a b l) : Pth H b a l.reverse := by
  induction h with
  | single a => exact Pth.single a
  | cons hadj hp hn ih =>
    rw [List.reverse_cons]
    exact ih.snoc hadj.symm (by simpa using hn)

theorem exists_pth (h : H.Reachable a b) : ∃ l, Pth H a b l := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨_, Pth.single _⟩
  | cons hadj p ih =>
    obtain ⟨l, hl⟩ := ih
    rename_i u v w
    by_cases hu : u ∈ l
    · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hu
      exact ⟨_, hl.suffix⟩
    · exact ⟨_, Pth.cons hadj hl hu⟩

theorem exists_min_pth (h : ∃ l, Pth H a b l) :
    ∃ l, Pth H a b l ∧ ∀ l', Pth H a b l' → l.length ≤ l'.length := by
  classical
  have hex : ∃ n, ∃ l, Pth H a b l ∧ l.length = n := by
    obtain ⟨l, hl⟩ := h
    exact ⟨_, l, hl, rfl⟩
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex
  refine ⟨l, hl, fun l' hl' => ?_⟩
  rw [hlen]
  exact Nat.find_min' hex ⟨l', hl', rfl⟩

/-- A shortest path has no chord at its first vertex. -/
theorem Pth.no_chord {s : V} {r : List V} (h : Pth H a b (a :: s :: r))
    (hmin : ∀ l', Pth H a b l' → (a :: s :: r).length ≤ l'.length) : ∀ t ∈ r, ¬ H.Adj a t := by
  intro t ht hadj
  obtain ⟨r1, r2, rfl⟩ := List.append_of_mem ht
  have hs : Pth H t b (t :: r2) := Pth.suffix (l1 := a :: s :: r1) h
  have hnd := h.nodup
  have hnew : Pth H a b (a :: t :: r2) := by
    refine Pth.cons hadj hs ?_
    simp only [List.nodup_cons, List.mem_cons, List.mem_append] at hnd ⊢
    grind
  have := hmin _ hnew
  simp at this
  omega

theorem pth_del_not_mem {x : V} (h : Pth (del G x) a b l) (hb : b ≠ x) : x ∉ l := by
  induction h with
  | single a => simpa using hb.symm
  | cons hadj _ _ ih =>
    simp only [List.mem_cons, not_or]
    exact ⟨hadj.2.1.symm, ih hb⟩

theorem E_snoc_pth (h : Pth H a b l) (c : V) : E (l ++ [c]) = E l ++ [s(b, c)] := by
  obtain ⟨t, rfl⟩ : ∃ t, l = t ++ [b] := by
    induction h with
    | single a => exact ⟨[], rfl⟩
    | cons _ _ _ ih =>
      obtain ⟨t, rfl⟩ := ih
      exact ⟨_ :: t, rfl⟩
  rw [List.append_assoc]
  exact E_append t b [c]

end

/-- A vertex with at most two neighbours. -/
def Low (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b c, G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ a = c ∨ b = c

theorem not_low {G : SimpleGraph V} {u : V} (h : ¬ Low G u) :
    ∃ a b c, G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  unfold Low at h
  push Not at h
  obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨a, b, c, h1, h2, h3, h4, h5, h6⟩

theorem TriComp.transfer {G H : SimpleGraph V} {x y z : V} (hT : TriComp H x y z)
    (hHG : ∀ a b, H.Adj a b → G.Adj a b)
    (hfull : ∀ p, (p = x ∨ p = y ∨ p = z) → ∀ d, G.Adj p d → H.Adj p d) : TriComp G x y z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT
  exact ⟨hHG _ _ h1, hHG _ _ h2, hHG _ _ h3,
    fun a ha => h4 a (hfull x (Or.inl rfl) a ha),
    fun a ha => h5 a (hfull y (Or.inr (Or.inl rfl)) a ha),
    fun a ha => h6 a (hfull z (Or.inr (Or.inr rfl)) a ha)⟩

/-- No triangle components in a subgraph `H` of a graph `G` whose only low vertex is `v`:
apart from two exceptional vertices and `v`, the vertices of `H` keep all their edges. -/
theorem notri_sub {G H : SimpleGraph V} (hHG : ∀ a b, H.Adj a b → G.Adj a b) {v : V}
    (huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v)
    (hv1 : ∀ c c', H.Adj v c → H.Adj v c' → c = c') (b1 b2 : V)
    (hfull : ∀ p, (∃ c, H.Adj p c) → p ≠ b1 → p ≠ b2 → p ≠ v → ∀ d, G.Adj p d → H.Adj p d) :
    NoTri H := by
  intro x y z hT
  have hxy := hT.1.ne
  have hyz := hT.2.1.ne
  have hzx := hT.2.2.1.ne
  have hvT : ∀ p, (p = x ∨ p = y ∨ p = z) → p ≠ v := by
    rintro p hp rfl
    obtain ⟨c1, c2, hc, h1, h2, -⟩ := hT.two hp
    exact hc (hv1 c1 c2 h1 h2)
  have hex : ∃ p, (p = x ∨ p = y ∨ p = z) ∧ p ≠ b1 ∧ p ≠ b2 := by
    by_contra h
    push Not at h
    have hx := h x (Or.inl rfl)
    have hy := h y (Or.inr (Or.inl rfl))
    have hz := h z (Or.inr (Or.inr rfl))
    by_cases h1 : x = b1
    · have hy2 := hy (fun h => hxy (h1.trans h.symm))
      have hz2 := hz (fun h => hzx (h.trans h1.symm))
      exact hyz (hy2.trans hz2.symm)
    · have hx2 := hx h1
      by_cases h2 : y = b1
      · have hz2 := hz (fun h => hyz (h2.trans h.symm))
        exact hzx (hz2.trans hx2.symm)
      · exact hxy (hx2.trans (hy h2).symm)
  obtain ⟨p, hp, hp1, hp2⟩ := hex
  obtain ⟨c1, c2, hc, h1, h2, -, -, hall⟩ := hT.two hp
  have hlow : Low G p := by
    intro a1 a2 a3 g1 g2 g3
    have t1 := hall a1 (hfull p ⟨c1, h1⟩ hp1 hp2 (hvT p hp) a1 g1)
    have t2 := hall a2 (hfull p ⟨c1, h1⟩ hp1 hp2 (hvT p hp) a2 g2)
    have t3 := hall a3 (hfull p ⟨c1, h1⟩ hp1 hp2 (hvT p hp) a3 g3)
    unfold TriE at t1 t2 t3
    grind
  exact hvT p hp (huniq p ⟨c1, hHG _ _ h1⟩ hlow)

/-- 2-degeneracy applied to the non-isolated vertices outside a set. -/
theorem deg2_pick {G : SimpleGraph V} (hdeg : Deg2 G) (rm : V → Prop)
    (hne : ∃ p, (∃ c, G.Adj p c) ∧ ¬ rm p) :
    ∃ p, (∃ c, G.Adj p c) ∧ ¬ rm p ∧ ∀ a b c, ¬ rm a → ¬ rm b → ¬ rm c →
      G.Adj p a → G.Adj p b → G.Adj p c → a = b ∨ a = c ∨ b = c := by
  obtain ⟨p, hp, hp'⟩ := hdeg {p | (∃ c, G.Adj p c) ∧ ¬ rm p} hne
  refine ⟨p, hp.1, hp.2, fun a b c ha hb hc h1 h2 h3 => ?_⟩
  exact hp' a b c ⟨⟨p, h1.symm⟩, ha⟩ ⟨⟨p, h2.symm⟩, hb⟩ ⟨⟨p, h3.symm⟩, hc⟩ h1 h2 h3

theorem nz_pos [Finite V] {G : SimpleGraph V} {a c : V} (h : G.Adj a c) : 0 < nz G := by
  unfold nz
  rw [Set.ncard_pos]
  exact ⟨a, c, h⟩

/-- Step 1: a graph with two non-isolated vertices in different components. -/
theorem case_split [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {a b a' b' : V} (ha : G.Adj a a') (hb : G.Adj b b')
    (hab : ¬ G.Reachable a b) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hJ : ∀ p q, G.Reachable a p → G.Adj p q → G.Reachable a q := fun p q hp hpq =>
    hp.trans hpq.reachable
  have hJ' : ∀ p q, G.Reachable a q → G.Adj p q → G.Reachable a p := fun p q hq hpq =>
    hq.trans hpq.symm.reachable
  have hA : ∀ p q, (touch G {p | G.Reachable a p}).Adj p q → G.Adj p q := fun p q h => h.1
  have hB : ∀ p q, (avoid G {p | G.Reachable a p}).Adj p q → G.Adj p q := fun p q h => h.1
  have hAin : ∀ p q, (touch G {p | G.Reachable a p}).Adj p q → G.Reachable a p := by
    rintro p q ⟨h1, h2 | h2⟩
    · exact h2
    · exact hJ' p q h2 h1
  have hntA : NoTri (touch G {p | G.Reachable a p}) := by
    intro x y z hT
    refine hnt x y z (hT.transfer hA (fun p hp d hd => ?_))
    obtain ⟨c1, c2, -, h1, -⟩ := hT.two hp
    exact ⟨hd, Or.inl (hAin p c1 h1)⟩
  have hntB : NoTri (avoid G {p | G.Reachable a p}) := by
    intro x y z hT
    refine hnt x y z (hT.transfer hB (fun p hp d hd => ?_))
    obtain ⟨c1, c2, -, h1, -⟩ := hT.two hp
    exact ⟨hd, h1.2.1, fun hd' => h1.2.1 (hJ' p d hd' hd)⟩
  have hnz : nz (touch G {p | G.Reachable a p}) + nz (avoid G {p | G.Reachable a p}) ≤ nz G :=
    nz_add_le hA hB (fun p c d h1 h2 => h2.2.1 (hAin p c h1))
  have hposA : 0 < nz (touch G {p | G.Reachable a p}) :=
    nz_pos (a := a) (c := a') ⟨ha, Or.inl SimpleGraph.Reachable.rfl⟩
  have hposB : 0 < nz (avoid G {p | G.Reachable a p}) :=
    nz_pos (a := b) (c := b') ⟨hb, hab, fun h => hab (hJ' b b' h hb)⟩
  obtain ⟨k1, hk1, hd1⟩ := hIH _ (hdeg.mono hA) hntA (by omega)
  obtain ⟨k2, hk2, hd2⟩ := hIH _ (hdeg.mono hB) hntB (by omega)
  refine ⟨k1 + k2, by omega, hd1.union hd2 (fun p q h1 h2 => ?_) (fun p q => ?_)⟩
  · rcases h1.2 with h | h
    · exact h2.2.1 h
    · exact h2.2.2 h
  · constructor
    · intro h
      by_cases hp : G.Reachable a p
      · exact Or.inl ⟨h, Or.inl hp⟩
      · exact Or.inr ⟨h, hp, fun hq => hp (hJ' p q hq h)⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1

theorem tri_adj {G : SimpleGraph V} {x y z : V} (h1 : G.Adj x y) (h2 : G.Adj y z)
    (h3 : G.Adj z x) {p q : V} (h : TriE x y z p q) : G.Adj p q := by
  obtain ⟨hpq, rfl | rfl | rfl, rfl | rfl | rfl⟩ := h
  · exact absurd rfl hpq
  · exact h1
  · exact h3.symm
  · exact h1.symm
  · exact absurd rfl hpq
  · exact h2
  · exact h3
  · exact h2.symm
  · exact absurd rfl hpq

theorem TriComp.rotate {K : SimpleGraph V} {x y z : V} (h : TriComp K x y z) :
    TriComp K y z x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h2, h3, h1, fun a ha => (h5 a ha).symm, fun a ha => (h6 a ha).symm, h4⟩

theorem TriComp.swap {K : SimpleGraph V} {x y z : V} (h : TriComp K x y z) :
    TriComp K x z y := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h3.symm, h2.symm, h1.symm, fun a ha => (h4 a ha).symm, h6, h5⟩

theorem TriComp.first {K : SimpleGraph V} {x y z a : V} (h : TriComp K x y z)
    (ha : a = x ∨ a = y ∨ a = z) : ∃ b c, TriComp K a b c := by
  rcases ha with rfl | rfl | rfl
  · exact ⟨_, _, h⟩
  · exact ⟨_, _, h.rotate⟩
  · exact ⟨_, _, h.rotate.rotate⟩

theorem adj_nil {G : SimpleGraph V} : ∀ a b, s(a, b) ∈ ([] : List (Sym2 V)) → G.Adj a b := by
  simp

theorem adj_cons {G : SimpleGraph V} {x y : V} {M : List (Sym2 V)} (h : G.Adj x y)
    (hM : ∀ a b, s(a, b) ∈ M → G.Adj a b) : ∀ a b, s(a, b) ∈ s(x, y) :: M → G.Adj a b := by
  intro a b hab
  rcases List.mem_cons.mp hab with hab | hab
  · rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.symm
  · exact hM a b hab

theorem adj_append {G : SimpleGraph V} {M1 M2 : List (Sym2 V)}
    (h1 : ∀ a b, s(a, b) ∈ M1 → G.Adj a b) (h2 : ∀ a b, s(a, b) ∈ M2 → G.Adj a b) :
    ∀ a b, s(a, b) ∈ M1 ++ M2 → G.Adj a b := by
  intro a b hab
  rcases List.mem_append.mp hab with hab | hab
  · exact h1 a b hab
  · exact h2 a b hab

/-- `reduce` without a pendant path. -/
theorem reduce_path [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {P : List V} (hP : P.Nodup)
    (hPG : ∀ a b, s(a, b) ∈ E P → G.Adj a b) {u v : V} (huv : u ≠ v) (hu : ∃ c, G.Adj u c)
    (hv : ∃ c, G.Adj v c) (hfu : ∀ c, G.Adj u c → s(u, c) ∈ E P)
    (hfv : ∀ c, G.Adj v c → s(v, c) ∈ E P) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  refine reduce hIH hdeg hnt hn hP hPG (w := u) (us := []) (by simp) (by simp) (by simp)
    (fun h => absurd rfl h) (by simp) huv hu hv ?_ ?_
  · intro c hc
    rw [rem_adj] at hc
    exact hc.2 (List.mem_append_left _ (hfu c hc.1))
  · intro c hc
    rw [rem_adj] at hc
    exact hc.2 (List.mem_append_left _ (hfv c hc.1))

theorem low_cases {G : SimpleGraph V} {a s : V} (hlow : Low G a) (has : G.Adj a s) :
    (∀ c, G.Adj a c → c = s) ∨ ∃ a', G.Adj a a' ∧ a' ≠ s ∧ ∀ c, G.Adj a c → c = s ∨ c = a' := by
  by_cases h : ∃ a', G.Adj a a' ∧ a' ≠ s
  · obtain ⟨a', h1, h2⟩ := h
    refine Or.inr ⟨a', h1, h2, fun c hc => ?_⟩
    rcases hlow s a' c has h1 hc with h | h | h
    · exact absurd h.symm h2
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · push Not at h
    exact Or.inl h

/-- Paper, Claim 1, when the extended shortest path is a path. Here `l = u :: s :: r` is a
shortest path between the low vertices `u` and `v`, and `p` is the vertex before `v`. -/
theorem claim1_path [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {u v s p : V} {r m : List V} (huv : u ≠ v)
    (hl : Pth G u v (u :: s :: r)) (hm : u :: s :: r = m ++ [p, v])
    (hU : (∀ c, G.Adj u c → c = s) ∨
      ∃ u', G.Adj u u' ∧ u' ∉ u :: s :: r ∧ ∀ c, G.Adj u c → c = s ∨ c = u')
    (hV : (∀ c, G.Adj v c → c = p) ∨
      ∃ v', G.Adj v v' ∧ v' ∉ u :: s :: r ∧ ∀ c, G.Adj v c → c = p ∨ c = v')
    (hne : ∀ u' v', G.Adj u u' → u' ∉ u :: s :: r → G.Adj v v' → v' ∉ u :: s :: r →
      (∀ c, G.Adj u c → c = s ∨ c = u') → (∀ c, G.Adj v c → c = p ∨ c = v') → u' ≠ v') :
    ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hnd := hl.nodup
  have hus : G.Adj u s := hl.adj u s (by simp)
  have hEs : s(u, s) ∈ E (u :: s :: r) := by simp
  have hEp : s(v, p) ∈ E (u :: s :: r) := by
    rw [hm]
    exact (E_last (hm ▸ hnd) p).mpr rfl
  have hpv : G.Adj v p := hl.adj v p hEp
  have hu : ∃ c, G.Adj u c := ⟨s, hus⟩
  have hv : ∃ c, G.Adj v c := ⟨p, hpv⟩
  rcases hU with hU | ⟨u', hu1, hu2, hu3⟩ <;> rcases hV with hV | ⟨v', hv1, hv2, hv3⟩
  · refine reduce_path hIH hdeg hnt hn hnd hl.adj huv hu hv ?_ ?_
    · intro c hc
      rw [hU c hc]
      exact hEs
    · intro c hc
      rw [hV c hc]
      exact hEp
  · have hE := E_snoc_pth hl v'
    refine reduce_path hIH hdeg hnt hn (P := (u :: s :: r) ++ [v']) ?_ ?_ huv hu hv ?_ ?_
    · rw [List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb
      subst hab
      exact hv2 ha
    · rw [hE]
      exact adj_append hl.adj (adj_cons hv1 adj_nil)
    · intro c hc
      rw [hE, hU c hc]
      exact List.mem_append_left _ hEs
    · intro c hc
      rw [hE]
      rcases hv3 c hc with rfl | rfl
      · exact List.mem_append_left _ hEp
      · exact List.mem_append_right _ (by simp)
  · refine reduce_path hIH hdeg hnt hn (P := u' :: u :: s :: r) ?_ ?_ huv hu hv ?_ ?_
    · exact List.nodup_cons.mpr ⟨hu2, hnd⟩
    · rw [E_cons_cons]
      exact adj_cons hu1.symm hl.adj
    · intro c hc
      rw [E_cons_cons]
      rcases hu3 c hc with rfl | rfl
      · exact List.mem_cons_of_mem _ hEs
      · exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
    · intro c hc
      rw [E_cons_cons, hV c hc]
      exact List.mem_cons_of_mem _ hEp
  · have hE := E_snoc_pth hl v'
    have hne' := hne u' v' hu1 hu2 hv1 hv2 hu3 hv3
    have hE2 : E (u' :: ((u :: s :: r) ++ [v'])) =
        s(u', u) :: (E (u :: s :: r) ++ [s(v, v')]) := by
      rw [← hE]
      rfl
    refine reduce_path hIH hdeg hnt hn (P := u' :: ((u :: s :: r) ++ [v'])) ?_ ?_ huv hu hv ?_ ?_
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, hnd, by simp, ?_⟩
      · intro hmem
        rcases List.mem_append.mp hmem with h | h
        · exact hu2 h
        · exact hne' (List.mem_singleton.mp h)
      · intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb
        subst hab
        exact hv2 ha
    · rw [hE2]
      exact adj_cons hu1.symm (adj_append hl.adj (adj_cons hv1 adj_nil))
    · intro c hc
      rw [hE2]
      rcases hu3 c hc with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hEs)
      · exact List.mem_cons.mpr (Or.inl Sym2.eq_swap)
    · intro c hc
      rw [hE2]
      rcases hv3 c hc with rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hEp)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (by simp))

/-- Paper, Claim 1, the cycle of length 3: `u`, `v` are adjacent, have degree 2 and a common
neighbour `c`. -/
theorem claim1_tri [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {u v c : V} (huv : G.Adj u v) (hvc : G.Adj v c)
    (hcu : G.Adj c u) (hNu : ∀ d, G.Adj u d → d = v ∨ d = c)
    (hNv : ∀ d, G.Adj v d → d = u ∨ d = c) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have huv' := huv.ne
  have hvc' := hvc.ne
  have hcu' := hcu.ne
  have hKiff : ∀ a b, (rem G [s(u, v), s(v, c), s(c, u)]).Adj a b ↔
      G.Adj a b ∧ ¬ TriE u v c a b := by
    intro a b
    rw [rem_adj, triE_iff huv' hvc' hcu']
  have hKG : ∀ a b, (rem G [s(u, v), s(v, c), s(c, u)]).Adj a b → G.Adj a b := fun a b h =>
    (rem_adj.mp h).1
  have huK : ∀ d, ¬ (rem G [s(u, v), s(v, c), s(c, u)]).Adj u d := by
    intro d hd
    rw [hKiff] at hd
    exact hd.2 ⟨hd.1.ne, Or.inl rfl, (hNu d hd.1).elim (fun h => Or.inr (Or.inl h))
      (fun h => Or.inr (Or.inr h))⟩
  have hvK : ∀ d, ¬ (rem G [s(u, v), s(v, c), s(c, u)]).Adj v d := by
    intro d hd
    rw [hKiff] at hd
    exact hd.2 ⟨hd.1.ne, Or.inr (Or.inl rfl), (hNv d hd.1).elim (fun h => Or.inl h)
      (fun h => Or.inr (Or.inr h))⟩
  have hnz := nz_add_two_le hKG huv' ⟨v, huv⟩ ⟨u, huv.symm⟩ huK hvK
  by_cases hK : NoTri (rem G [s(u, v), s(v, c), s(c, u)])
  · obtain ⟨k, hk, hdK⟩ := hIH _ (hdeg.mono hKG) hK (by omega)
    by_cases hc : ∃ d, (rem G [s(u, v), s(v, c), s(c, u)]).Adj c d
    · obtain ⟨d, hd⟩ := hc
      refine ⟨k + 1, by omega, hdK.abs_tri' huv' hvc' hcu'
        (fun a b h1 h2 => ((hKiff a b).mp h2).2 h1) (Or.inr (Or.inr rfl)) hd (fun a b => ?_)⟩
      rw [hKiff]
      constructor
      · intro h
        by_cases ht : TriE u v c a b
        · exact Or.inr ht
        · exact Or.inl ⟨h, ht⟩
      · rintro (h | h)
        · exact h.1
        · exact tri_adj huv hvc hcu h
    · exfalso
      push Not at hc
      refine hnt u v c ⟨huv, hvc, hcu, hNu, hNv, fun d hd => ?_⟩
      by_contra hne
      push Not at hne
      refine hc d ((hKiff c d).mpr ⟨hd, fun ht => ?_⟩)
      rcases ht.2.2 with h | h | h
      · exact hne.1 h
      · exact hne.2 h
      · exact ht.1 h.symm
  · unfold NoTri at hK
    push Not at hK
    obtain ⟨x', y', z', hT⟩ := hK
    have hcT : c = x' ∨ c = y' ∨ c = z' := by
      by_contra hcn
      refine hnt x' y' z' (hT.transfer hKG (fun q hq d hd => ?_))
      rw [hKiff]
      refine ⟨hd, fun ht => ?_⟩
      obtain ⟨c1, c2, -, h1, -⟩ := hT.two hq
      rcases ht.2.1 with rfl | rfl | rfl
      · exact huK c1 h1
      · exact hvK c1 h1
      · exact hcn hq
    obtain ⟨a, b, hT2⟩ := hT.first hcT
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hT2
    have hau : a ≠ u := by
      rintro rfl
      exact huK c t1.symm
    have hav : a ≠ v := by
      rintro rfl
      exact hvK c t1.symm
    have hbu : b ≠ u := by
      rintro rfl
      exact huK c t3
    have hbv : b ≠ v := by
      rintro rfl
      exact hvK c t3
    have hac : a ≠ c := t1.ne.symm
    have hbc : b ≠ c := t3.ne
    have hab : a ≠ b := t2.ne
    have hGa : ∀ d, G.Adj a d → d = c ∨ d = b := fun d hd =>
      t5 d ((hKiff a d).mpr ⟨hd, fun ht => by
        rcases ht.2.1 with h | h | h
        · exact hau h
        · exact hav h
        · exact hac h⟩)
    refine reduce_path hIH hdeg hnt hn (P := [u, v, c, a, b]) ?_ ?_ (u := v) (v := a) hav.symm
      ⟨u, huv.symm⟩ ⟨c, (hKG _ _ t1).symm⟩ ?_ ?_
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
      grind
    · exact adj_cons huv (adj_cons hvc (adj_cons (hKG _ _ t1) (adj_cons (hKG _ _ t2) adj_nil)))
    · intro d hd
      rcases hNv d hd with rfl | rfl <;> simp
    · intro d hd
      rcases hGa d hd with rfl | rfl <;> simp

/-- Paper, Claim 1, the cycle of length 4: `u`, `v` have degree 2 and the same two
neighbours `p`, `c`, and no two low vertices are adjacent. -/
theorem claim1_c4 [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {u p v c : V} (hup : G.Adj u p) (hpv : G.Adj p v)
    (hvc : G.Adj v c) (hcu : G.Adj c u) (huv : u ≠ v) (hpc : p ≠ c)
    (hNu : ∀ d, G.Adj u d → d = p ∨ d = c) (hNv : ∀ d, G.Adj v d → d = p ∨ d = c)
    (hlu : Low G u) (hnoadj : ∀ a b, G.Adj a b → Low G a → ¬ Low G b) :
    ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hup' := hup.ne
  have hpv' := hpv.ne
  have hvc' := hvc.ne
  have hcu' := hcu.ne
  have hMG : ∀ a b, s(a, b) ∈ [s(u, p), s(p, v), s(v, c), s(c, u)] → G.Adj a b :=
    adj_cons hup (adj_cons hpv (adj_cons hvc (adj_cons hcu adj_nil)))
  have hMv : ∀ a b, s(a, b) ∈ [s(u, p), s(p, v), s(v, c), s(c, u)] →
      a = u ∨ a = p ∨ a = v ∨ a = c := by
    intro a b hab
    simp only [List.mem_cons, Sym2.eq_iff, List.not_mem_nil, or_false] at hab
    tauto
  have hKG : ∀ a b, (rem G [s(u, p), s(p, v), s(v, c), s(c, u)]).Adj a b → G.Adj a b :=
    fun a b h => (rem_adj.mp h).1
  have huK : ∀ d, ¬ (rem G [s(u, p), s(p, v), s(v, c), s(c, u)]).Adj u d := by
    intro d hd
    rw [rem_adj] at hd
    rcases hNu d hd.1 with rfl | rfl
    · exact hd.2 (by simp)
    · exact hd.2 (by simp)
  have hvK : ∀ d, ¬ (rem G [s(u, p), s(p, v), s(v, c), s(c, u)]).Adj v d := by
    intro d hd
    rw [rem_adj] at hd
    rcases hNv d hd.1 with rfl | rfl
    · exact hd.2 (by simp)
    · exact hd.2 (by simp)
  have hnz := nz_add_two_le hKG huv ⟨p, hup⟩ ⟨c, hvc⟩ huK hvK
  have hpK : ∃ d, (rem G [s(u, p), s(p, v), s(v, c), s(c, u)]).Adj p d := by
    by_contra hcon
    push Not at hcon
    have hNp : ∀ d, G.Adj p d → d = u ∨ d = v := by
      intro d hd
      by_contra hne
      push Not at hne
      refine hcon d (rem_adj.mpr ⟨hd, fun hm => ?_⟩)
      simp only [List.mem_cons, Sym2.eq_iff, List.not_mem_nil, or_false] at hm
      grind
    refine hnoadj u p hup hlu ?_
    intro a1 a2 a3 g1 g2 g3
    have := hNp a1 g1
    have := hNp a2 g2
    have := hNp a3 g3
    grind
  obtain ⟨d0, hd0⟩ := hpK
  by_cases hK : NoTri (rem G [s(u, p), s(p, v), s(v, c), s(c, u)])
  · obtain ⟨k, hk, hdK⟩ := hIH _ (hdeg.mono hKG) hK (by omega)
    refine ⟨k + 1, by omega, hdK.rot4 (u := u) (p := p) (v := v) (c := c) ?_ huK hvK hd0
      (fun a b => ?_)⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
      grind
    · rw [rem_adj]
      constructor
      · intro h
        by_cases hm : s(a, b) ∈ [s(u, p), s(p, v), s(v, c), s(c, u)]
        · exact Or.inr hm
        · exact Or.inl ⟨h, hm⟩
      · rintro (h | h)
        · exact h.1
        · exact hMG a b h
  · unfold NoTri at hK
    push Not at hK
    obtain ⟨x', y', z', hT⟩ := hK
    have hpcT : (p = x' ∨ p = y' ∨ p = z') ∨ (c = x' ∨ c = y' ∨ c = z') := by
      by_contra hcon
      rw [not_or] at hcon
      refine hnt x' y' z' (hT.transfer hKG (fun q hq d hd => ?_))
      rw [rem_adj]
      refine ⟨hd, fun hm => ?_⟩
      obtain ⟨c1, c2, -, h1, -⟩ := hT.two hq
      rcases hMv q d hm with rfl | rfl | rfl | rfl
      · exact huK c1 h1
      · exact hcon.1 hq
      · exact hvK c1 h1
      · exact hcon.2 hq
    have bad : ∀ x0 a b, TriComp (rem G [s(u, p), s(p, v), s(v, c), s(c, u)]) x0 a b →
        a ≠ p → a ≠ c → b ≠ p → b ≠ c → False := by
      intro x0 a b hT2 hap hac hbp hbc
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hT2
      have hau : a ≠ u := by
        rintro rfl
        exact huK _ t2
      have hav : a ≠ v := by
        rintro rfl
        exact hvK _ t2
      have hbu : b ≠ u := by
        rintro rfl
        exact huK _ t3
      have hbv : b ≠ v := by
        rintro rfl
        exact hvK _ t3
      have hGa : ∀ d, G.Adj a d → d = x0 ∨ d = b := fun d hd =>
        t5 d (rem_adj.mpr ⟨hd, fun hm => by
          rcases hMv a d hm with h | h | h | h
          · exact hau h
          · exact hap h
          · exact hav h
          · exact hac h⟩)
      have hGb : ∀ d, G.Adj b d → d = x0 ∨ d = a := fun d hd =>
        t6 d (rem_adj.mpr ⟨hd, fun hm => by
          rcases hMv b d hm with h | h | h | h
          · exact hbu h
          · exact hbp h
          · exact hbv h
          · exact hbc h⟩)
      refine hnoadj a b (hKG _ _ t2) ?_ ?_
      · intro a1 a2 a3 g1 g2 g3
        have := hGa a1 g1
        have := hGa a2 g2
        have := hGa a3 g3
        grind
      · intro a1 a2 a3 g1 g2 g3
        have := hGb a1 g1
        have := hGb a2 g2
        have := hGb a3 g3
        grind
    have main : ∀ a, TriComp (rem G [s(u, p), s(p, v), s(v, c), s(c, u)]) p c a →
        ∃ k, 2 * k ≤ n ∧ Dec G k := by
      intro a hT2
      obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hT2
      have hau : a ≠ u := by
        rintro rfl
        exact huK _ t3
      have hav : a ≠ v := by
        rintro rfl
        exact hvK _ t3
      have hap : a ≠ p := t3.ne
      have hac : a ≠ c := t2.ne.symm
      have hGp : ∀ d, G.Adj p d → d = u ∨ d = v ∨ d = c ∨ d = a := by
        intro d hd
        by_cases hm : s(p, d) ∈ [s(u, p), s(p, v), s(v, c), s(c, u)]
        · simp only [List.mem_cons, Sym2.eq_iff, List.not_mem_nil, or_false] at hm
          grind
        · have := t4 d (rem_adj.mpr ⟨hd, hm⟩)
          tauto
      have hGc : ∀ d, G.Adj c d → d = u ∨ d = v ∨ d = p ∨ d = a := by
        intro d hd
        by_cases hm : s(c, d) ∈ [s(u, p), s(p, v), s(v, c), s(c, u)]
        · simp only [List.mem_cons, Sym2.eq_iff, List.not_mem_nil, or_false] at hm
          grind
        · have := t5 d (rem_adj.mpr ⟨hd, hm⟩)
          tauto
      have hEP : E [u, c, v, p, a] = [s(u, c), s(c, v), s(v, p), s(p, a)] := by simp
      have hEq : E [c, p, u] = [s(c, p), s(p, u)] := by simp
      refine reduce hIH hdeg hnt hn (P := [u, c, v, p, a]) ?_ ?_ (w := c) (us := [p, u]) ?_ ?_ ?_
        ?_ ?_ huv ⟨p, hup⟩ ⟨c, hvc⟩ ?_ ?_
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
        grind
      · rw [hEP]
        exact adj_cons hcu.symm (adj_cons hvc.symm (adj_cons hpv.symm
          (adj_cons (hKG _ _ t3).symm adj_nil)))
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
        grind
      · rw [hEq]
        exact adj_cons (hKG _ _ t1).symm (adj_cons hup.symm adj_nil)
      · rw [hEP, hEq]
        intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
        rcases he with rfl | rfl | rfl | rfl <;>
          simp only [Sym2.eq_iff] <;> grind
      · intro _
        rw [hEP, hEq]
        refine ⟨a, rem_adj.mpr ⟨hKG _ _ t2, ?_⟩, fun c' hc' => ?_⟩
        · simp only [List.mem_append, List.mem_cons, Sym2.eq_iff, List.not_mem_nil, or_false]
          grind
        · rw [rem_adj] at hc'
          obtain ⟨h1, h2⟩ := hc'
          rcases hGc c' h1 with rfl | rfl | rfl | rfl
          · exact absurd (by simp) h2
          · exact absurd (by simp) h2
          · exact absurd (by simp) h2
          · rfl
      · rw [hEP, hEq]
        intro x hx d hd
        rw [rem_adj] at hd
        obtain ⟨h1, h2⟩ := hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rcases hGp d h1 with rfl | rfl | rfl | rfl <;> exact absurd (by simp) h2
        · rcases hNu d h1 with rfl | rfl <;> exact absurd (by simp) h2
      · rw [hEP, hEq]
        intro d hd
        rw [rem_adj] at hd
        obtain ⟨h1, h2⟩ := hd
        rcases hNu d h1 with rfl | rfl <;> exact absurd (by simp) h2
      · rw [hEP, hEq]
        intro d hd
        rw [rem_adj] at hd
        obtain ⟨h1, h2⟩ := hd
        rcases hNv d h1 with rfl | rfl <;> exact absurd (by simp) h2
    rcases hpcT with hpT | hcT
    · obtain ⟨a, b, hT2⟩ := hT.first hpT
      by_cases hac : a = c
      · subst hac
        exact main b hT2
      · by_cases hbc : b = c
        · subst hbc
          exact main a hT2.swap
        · exact (bad p a b hT2 hT2.1.ne.symm hac hT2.2.2.1.ne hbc).elim
    · obtain ⟨a, b, hT2⟩ := hT.first hcT
      by_cases hap : a = p
      · subst hap
        exact main b hT2.rotate.swap
      · by_cases hbp : b = p
        · subst hbp
          exact main a hT2.rotate.rotate
        · exact (bad c a b hT2 hap hT2.1.ne.symm hbp hT2.2.2.1.ne).elim

/-- Paper, Claim 1: two distinct low vertices in the same component. The pair is adjacent,
or no two low vertices are adjacent. -/
theorem claim1 [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {u v : V} (huv : u ≠ v) (hlu : Low G u) (hlv : Low G v)
    (hreach : G.Reachable u v)
    (hadj : G.Adj u v ∨ ∀ a b, G.Adj a b → Low G a → ¬ Low G b) :
    ∃ k, 2 * k ≤ n ∧ Dec G k := by
  obtain ⟨l, hl, hmin⟩ := exists_min_pth (exists_pth hreach)
  obtain ⟨s, r, rfl, hus⟩ := hl.shape_head huv
  obtain ⟨m, p, hm, hpv⟩ := hl.shape_last huv
  have hnd := hl.nodup
  have hlen : (u :: s :: r).length = (m ++ [p, v]).length := congrArg List.length hm
  have hrev : Pth G v u (v :: p :: m.reverse) := by
    have := hl.reverse
    rw [hm] at this
    simpa using this
  have hmin' : ∀ l', Pth G v u l' → (v :: p :: m.reverse).length ≤ l'.length := by
    intro l' hl'
    have h1 := hmin _ hl'.reverse
    simp only [List.length_cons, List.length_append, List.length_reverse, List.length_nil]
      at h1 hlen ⊢
    omega
  have hu'l : ∀ u', G.Adj u u' → u' ≠ s → u' ∉ u :: s :: r := by
    intro u' h1 h2 hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · exact h1.ne rfl
    · exact h2 rfl
    · exact hl.no_chord hmin u' hmem h1
  have hv'l : ∀ v', G.Adj v v' → v' ≠ p → v' ∉ u :: s :: r := by
    intro v' h1 h2 hmem
    rw [hm] at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hmem | rfl | rfl
    · exact hrev.no_chord hmin' v' (by simpa using hmem) h1
    · exact h2 rfl
    · exact h1.ne rfl
  have hsl : s ∈ u :: s :: r := by simp
  have hpl : p ∈ u :: s :: r := by
    rw [hm]
    simp
  by_cases hcyc : ∃ c, G.Adj u c ∧ c ≠ s ∧ G.Adj v c ∧ c ≠ p
  · obtain ⟨c, hc1, hc2, hc3, hc4⟩ := hcyc
    have hNu : ∀ d, G.Adj u d → d = s ∨ d = c := by
      intro d hd
      rcases hlu s c d hus hc1 hd with h | h | h
      · exact absurd h.symm hc2
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hNv : ∀ d, G.Adj v d → d = p ∨ d = c := by
      intro d hd
      rcases hlv p c d hpv.symm hc3 hd with h | h | h
      · exact absurd h.symm hc4
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have h3 : Pth G u v [u, c, v] :=
      Pth.cons hc1 (Pth.cons hc3.symm (Pth.single v) (by simpa using hc3.ne.symm))
        (by simp [hc1.ne, huv])
    have hlen3 := hmin _ h3
    cases r with
    | nil =>
      have h4 : p = u ∧ s = v := by
        have hml : m.length = 0 := by
          simp only [List.length_cons, List.length_append, List.length_nil] at hlen
          omega
        rw [List.length_eq_zero_iff] at hml
        subst hml
        simp only [List.nil_append, List.cons.injEq, and_true] at hm
        exact ⟨hm.1.symm, hm.2⟩
      obtain ⟨rfl, rfl⟩ := h4
      exact claim1_tri hIH hdeg hnt hn hus hc3 hc1.symm hNu hNv
    | cons t r =>
      cases r with
      | nil =>
        have h4 : p = s ∧ t = v := by
          have hml : m.length = 1 := by
            simp only [List.length_cons, List.length_append, List.length_nil] at hlen
            omega
          obtain ⟨m0, rfl⟩ := List.length_eq_one_iff.mp hml
          simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hm
          exact ⟨hm.2.1.symm, hm.2.2⟩
        obtain ⟨rfl, rfl⟩ := h4
        have hnuv : ¬ G.Adj u t := by
          intro h
          have := hmin _ (Pth.cons h (Pth.single t) (by simpa using huv))
          simp at this
        have hnoadj := hadj.resolve_left hnuv
        exact claim1_c4 hIH hdeg hnt hn hus hpv hc3 hc1.symm huv hc4.symm hNu hNv hlu hnoadj
      | cons t' r =>
        simp only [List.length_cons, List.length_nil] at hlen3
        omega
  · push Not at hcyc
    refine claim1_path hIH hdeg hnt hn huv hl hm ?_ ?_ ?_
    · rcases low_cases hlu hus with h | ⟨u', h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨u', h1, hu'l u' h1 h2, h3⟩
    · rcases low_cases hlv hpv.symm with h | ⟨v', h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨v', h1, hv'l v' h1 h2, h3⟩
    · rintro u' v' h1 h2 h3 h4 - - rfl
      have h5 : u' ≠ s := fun h => h2 (h ▸ hsl)
      exact h4 (hcyc u' h1 h5 h3 ▸ hpl)

/-- A set closed under adjacency contains everything reachable from it. -/
theorem reach_closed {H : SimpleGraph V} {S : Set V} (hS : ∀ p q, p ∈ S → H.Adj p q → q ∈ S)
    {u a : V} (h : H.Reachable u a) (hu : u ∈ S) : a ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hu
  | cons h p ih => exact ih (hS _ _ hu h)

theorem del_reach_ne {G : SimpleGraph V} {x a q : V} (h : (del G x).Reachable a q)
    (ha : a ≠ x) : q ≠ x :=
  reach_closed (H := del G x) (S := {q | q ≠ x}) (fun _ _ _ hpq => hpq.2.2) h ha

theorem avoid_adj {G : SimpleGraph V} {J : Set V} {p q : V} :
    (avoid G J).Adj p q ↔ G.Adj p q ∧ p ∉ J ∧ q ∉ J := Iff.rfl

/-- Union of two decomposed graphs after extending a path of the first by a pendant path. -/
theorem Dec.union_ext {A B G : SimpleGraph V} {a b : ℕ} (hA : Dec A a) (hB : Dec B b)
    {w c : V} (hwc : A.Adj w c) (huniq : ∀ c', A.Adj w c' → c' = c) {us : List V}
    (hq : (w :: us).Nodup) (hiso : ∀ u ∈ us, ∀ c', ¬ A.Adj u c')
    (hd : ∀ x y, A.Adj x y → ¬ B.Adj x y)
    (hqB : ∀ x y, s(x, y) ∈ E (w :: us) → ¬ B.Adj x y)
    (hG : ∀ x y, G.Adj x y ↔ A.Adj x y ∨ s(x, y) ∈ E (w :: us) ∨ B.Adj x y) :
    Dec G (a + b) := by
  have hA2 : Dec (A ⊔ SimpleGraph.fromEdgeSet {e | e ∈ E (w :: us)}) a := by
    refine hA.ext hwc huniq hq hiso (fun x y => ?_)
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    exact ⟨fun h => h.imp id (fun h => h.1), fun h => h.imp id (fun h => ⟨h, ne_of_mem_E hq h⟩)⟩
  refine hA2.union hB ?_ ?_
  · intro x y h1 h2
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at h1
    rcases h1 with h1 | h1
    · exact hd x y h1 h2
    · exact hqB x y h1.1 h2
  · intro x y
    rw [hG]
    simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨h, ne_of_mem_E hq h⟩)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.1)
      · exact Or.inr (Or.inr h)

/-- Paper, Claim 2, Case 2 (restructured): the low vertex `v` is pendant at `x`, and the other
two neighbours `w`, `z` of `x` are separated by `x`. -/
theorem pend_cut [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hn : nz G ≤ n) {v x w z : V}
    (huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v)
    (hvx : G.Adj v x) (hNv : ∀ d, G.Adj v d → d = x)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hwv : w ≠ v) (hzv : z ≠ v) (hr : ¬ (del G x).Reachable w z) :
    ∃ k, 2 * k ≤ n ∧ Dec G k := by
  obtain ⟨J, hJ⟩ : ∃ J : Set V, ∀ q, q ∈ J ↔ (del G x).Reachable w q := ⟨_, fun _ => Iff.rfl⟩
  have hwx : w ≠ x := hxw.ne.symm
  have hwJ : w ∈ J := (hJ w).mpr SimpleGraph.Reachable.rfl
  have hJcl : ∀ p q, p ∈ J → (del G x).Adj p q → q ∈ J := fun p q hp hpq =>
    (hJ q).mpr (((hJ p).mp hp).trans hpq.reachable)
  have hxJ : x ∉ J := fun h => del_reach_ne ((hJ x).mp h) hwx rfl
  have hzJ : z ∉ J := fun h => hr ((hJ z).mp h)
  have hvJ : v ∉ J := by
    intro h
    refine reach_closed (H := del G x) (S := {q | q ≠ v}) ?_ ((hJ v).mp h) hwv rfl
    rintro p q - hpq rfl
    exact hpq.2.1 (hNv p hpq.1.symm)
  have hedge : ∀ a b, G.Adj a b → b ∈ J → a ∈ J ∨ a = x := by
    intro a b hab hb
    by_cases hax : a = x
    · exact Or.inr hax
    · exact Or.inl (hJcl b a hb ⟨hab.symm, fun h => hxJ (h ▸ hb), hax⟩)
  have hA : ∀ p q, (touch G J).Adj p q → G.Adj p q := fun _ _ h => h.1
  have hAin : ∀ p q, (touch G J).Adj p q → p ∈ J ∨ p = x := by
    rintro p q ⟨h1, h2 | h2⟩
    · exact Or.inl h2
    · exact hedge p q h1 h2
  have hBadj : ∀ p q, (rem (avoid G J) [s(x, v)]).Adj p q ↔
      G.Adj p q ∧ p ∉ J ∧ q ∉ J ∧ s(p, q) ≠ s(x, v) := by
    intro p q
    rw [rem_adj, avoid_adj]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hB : ∀ p q, (rem (avoid G J) [s(x, v)]).Adj p q → G.Adj p q := fun p q h =>
    ((hBadj p q).mp h).1
  have hxA : ∀ d, (touch G J).Adj x d → d = w := by
    rintro d ⟨h1, h2 | h2⟩
    · exact absurd h2 hxJ
    · rcases hNx d h1 with rfl | rfl | rfl
      · exact absurd h2 hvJ
      · rfl
      · exact absurd h2 hzJ
  have hvA : ∀ d, ¬ (touch G J).Adj v d := by
    intro d h
    rcases hAin v d h with h | h
    · exact hvJ h
    · exact hvx.ne h
  have hvB : ∀ d, ¬ (rem (avoid G J) [s(x, v)]).Adj v d := by
    intro d h
    rw [hBadj] at h
    have := hNv d h.1
    subst this
    exact h.2.2.2 Sym2.eq_swap
  have hntA : NoTri (touch G J) := by
    refine notri_sub hA huniq (fun c c' h _ => (hvA c h).elim) x x (fun p hp h1 _ _ d hd => ?_)
    obtain ⟨c, hc⟩ := hp
    exact ⟨hd, Or.inl ((hAin p c hc).resolve_right h1)⟩
  have hntB : NoTri (rem (avoid G J) [s(x, v)]) := by
    refine notri_sub hB huniq (fun c c' h _ => (hvB c h).elim) x x (fun p hp h1 _ h3 d hd => ?_)
    obtain ⟨c, hc⟩ := hp
    rw [hBadj] at hc ⊢
    refine ⟨hd, hc.2.1, fun hdJ => ?_, fun he => ?_⟩
    · rcases hedge p d hd hdJ with h | h
      · exact hc.2.1 h
      · exact h1 h
    · rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      · exact h1 h
      · exact h3 h
  have hnz : nz (touch G J) + nz (rem (avoid G J) [s(x, v)]) ≤ nz G :=
    nz_add_le' hA hB (x := x) (v := v)
      (fun a c d h1 h2 => (hAin a c h1).resolve_left ((hBadj a d).mp h2).2.1) ⟨x, hvx⟩ hvA hvB
  have hxzB : (rem (avoid G J) [s(x, v)]).Adj x z := by
    rw [hBadj]
    refine ⟨hxz, hxJ, hzJ, fun he => ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hzv h
    · exact hvx.ne h.symm
  have hposA : 0 < nz (touch G J) := nz_pos (a := x) (c := w) ⟨hxw, Or.inr hwJ⟩
  have hposB : 0 < nz (rem (avoid G J) [s(x, v)]) := nz_pos hxzB
  obtain ⟨k1, hk1, hd1⟩ := hIH _ (hdeg.mono hA) hntA (by omega)
  obtain ⟨k2, hk2, hd2⟩ := hIH _ (hdeg.mono hB) hntB (by omega)
  refine ⟨k2 + k1, by omega, hd2.union_ext hd1 (w := x) (c := z) (us := [v]) hxzB ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro c' hc'
    rw [hBadj] at hc'
    rcases hNx c' hc'.1 with rfl | rfl | rfl
    · exact absurd rfl hc'.2.2.2
    · exact absurd hwJ hc'.2.2.1
    · rfl
  · simpa using hvx.ne.symm
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    exact hvB
  · intro p q h1 h2
    rw [hBadj] at h1
    rcases h2.2 with h | h
    · exact h1.2.1 h
    · exact h1.2.2.1 h
  · intro p q h1 h2
    simp only [E_cons_cons, E_single, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwv (hxA _ h2).symm
    · exact hvA _ h2
  · intro p q
    simp only [E_cons_cons, E_single, List.mem_cons, List.not_mem_nil, or_false]
    rw [hBadj]
    constructor
    · intro h
      by_cases hpJ : p ∈ J ∨ q ∈ J
      · exact Or.inr (Or.inr ⟨h, hpJ⟩)
      · by_cases he : s(p, q) = s(x, v)
        · exact Or.inr (Or.inl he)
        · rw [not_or] at hpJ
          exact Or.inl ⟨h, hpJ.1, hpJ.2, he⟩
    · rintro (h | h | h)
      · exact h.1
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvx.symm
        · exact hvx
      · exact h.1

/-- Paper, Claim 3: the low vertex `v` has two neighbours `x`, `y` that it separates. -/
theorem deg2_cut [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hn : nz G ≤ n) {v x y : V}
    (huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y)
    (hr : ¬ (del G v).Reachable x y) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  obtain ⟨J, hJ⟩ : ∃ J : Set V, ∀ q, q ∈ J ↔ (del G v).Reachable x q := ⟨_, fun _ => Iff.rfl⟩
  have hxv : x ≠ v := hvx.ne.symm
  have hyv : y ≠ v := hvy.ne.symm
  have hxJ : x ∈ J := (hJ x).mpr SimpleGraph.Reachable.rfl
  have hJcl : ∀ p q, p ∈ J → (del G v).Adj p q → q ∈ J := fun p q hp hpq =>
    (hJ q).mpr (((hJ p).mp hp).trans hpq.reachable)
  have hvJ : v ∉ J := fun h => del_reach_ne ((hJ v).mp h) hxv rfl
  have hyJ : y ∉ J := fun h => hr ((hJ y).mp h)
  have hedge : ∀ a b, G.Adj a b → b ∈ J → a ∈ J ∨ a = v := by
    intro a b hab hb
    by_cases hax : a = v
    · exact Or.inr hax
    · exact Or.inl (hJcl b a hb ⟨hab.symm, fun h => hvJ (h ▸ hb), hax⟩)
  have hA : ∀ p q, (touch G J).Adj p q → G.Adj p q := fun _ _ h => h.1
  have hAin : ∀ p q, (touch G J).Adj p q → p ∈ J ∨ p = v := by
    rintro p q ⟨h1, h2 | h2⟩
    · exact Or.inl h2
    · exact hedge p q h1 h2
  have hBadj : ∀ p q, (rem (avoid G J) [s(v, y)]).Adj p q ↔
      G.Adj p q ∧ p ∉ J ∧ q ∉ J ∧ s(p, q) ≠ s(v, y) := by
    intro p q
    rw [rem_adj, avoid_adj]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hB : ∀ p q, (rem (avoid G J) [s(v, y)]).Adj p q → G.Adj p q := fun p q h =>
    ((hBadj p q).mp h).1
  have hvA : ∀ d, (touch G J).Adj v d → d = x := by
    rintro d ⟨h1, h2 | h2⟩
    · exact absurd h2 hvJ
    · rcases hNv d h1 with rfl | rfl
      · rfl
      · exact absurd h2 hyJ
  have hvxA : (touch G J).Adj v x := ⟨hvx, Or.inr hxJ⟩
  have hvB : ∀ d, ¬ (rem (avoid G J) [s(v, y)]).Adj v d := by
    intro d h
    rw [hBadj] at h
    rcases hNv d h.1 with rfl | rfl
    · exact h.2.2.1 hxJ
    · exact h.2.2.2 rfl
  have hyA : ∀ d, ¬ (touch G J).Adj y d := by
    intro d h
    rcases hAin y d h with h | h
    · exact hyJ h
    · exact hyv h
  have hntA : NoTri (touch G J) := by
    refine notri_sub hA huniq (fun c c' h h' => (hvA c h).trans (hvA c' h').symm) v v
      (fun p hp h1 _ _ d hd => ?_)
    obtain ⟨c, hc⟩ := hp
    exact ⟨hd, Or.inl ((hAin p c hc).resolve_right h1)⟩
  have hntB : NoTri (rem (avoid G J) [s(v, y)]) := by
    refine notri_sub hB huniq (fun c c' h _ => (hvB c h).elim) y y (fun p hp h1 _ h3 d hd => ?_)
    obtain ⟨c, hc⟩ := hp
    rw [hBadj] at hc ⊢
    refine ⟨hd, hc.2.1, fun hdJ => ?_, fun he => ?_⟩
    · rcases hedge p d hd hdJ with h | h
      · exact hc.2.1 h
      · exact h3 h
    · rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      · exact h3 h
      · exact h1 h
  have hnz : nz (touch G J) + nz (rem (avoid G J) [s(v, y)]) ≤ nz G := by
    refine nz_add_le hA hB (fun a c d h1 h2 => ?_)
    rcases hAin a c h1 with h | h
    · exact ((hBadj a d).mp h2).2.1 h
    · exact hvB d (h ▸ h2)
  have hposA : 0 < nz (touch G J) := nz_pos hvxA
  have hposB : 0 < nz (rem (avoid G J) [s(v, y)]) := by
    have hnl : ¬ Low G y := fun h => hyv (huniq y ⟨v, hvy.symm⟩ h)
    obtain ⟨a1, a2, a3, g1, g2, g3, n1, n2, n3⟩ := not_low hnl
    have key : ∀ d, G.Adj y d → d ≠ v → 0 < nz (rem (avoid G J) [s(v, y)]) := by
      intro d hd hdv
      refine nz_pos (a := y) (c := d) ((hBadj y d).mpr ⟨hd, hyJ, fun hdJ => ?_, fun he => ?_⟩)
      · rcases hedge y d hd hdJ with h | h
        · exact hyJ h
        · exact hyv h
      · rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨-, h⟩
        · exact hyv h
        · exact hdv h
    by_cases h1 : a1 = v
    · exact key a2 g2 (fun h => n1 (h1.trans h.symm))
    · exact key a1 g1 h1
  obtain ⟨k1, hk1, hd1⟩ := hIH _ (hdeg.mono hA) hntA (by omega)
  obtain ⟨k2, hk2, hd2⟩ := hIH _ (hdeg.mono hB) hntB (by omega)
  refine ⟨k1 + k2, by omega, hd1.union_ext hd2 (w := v) (c := x) (us := [y]) hvxA hvA ?_ ?_ ?_ ?_ ?_⟩
  · simpa using hyv.symm
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    exact hyA
  · intro p q h1 h2
    rw [hBadj] at h2
    rcases h1.2 with h | h
    · exact h2.2.1 h
    · exact h2.2.2.1 h
  · intro p q h1 h2
    simp only [E_cons_cons, E_single, List.mem_cons, List.not_mem_nil, or_false] at h1
    exact ((hBadj p q).mp h2).2.2.2 h1
  · intro p q
    simp only [E_cons_cons, E_single, List.mem_cons, List.not_mem_nil, or_false]
    rw [hBadj]
    constructor
    · intro h
      by_cases hpJ : p ∈ J ∨ q ∈ J
      · exact Or.inl ⟨h, hpJ⟩
      · by_cases he : s(p, q) = s(v, y)
        · exact Or.inr (Or.inl he)
        · rw [not_or] at hpJ
          exact Or.inr (Or.inr ⟨h, hpJ.1, hpJ.2, he⟩)
    · rintro (h | h | h)
      · exact h.1
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvy
        · exact hvy.symm
      · exact h.1

/-- Paper, Claim 4: a neighbour `x` of `v` with neighbours `v`, `w`, `z` separates `w` from
`v`, while `z` stays joined to `v`. -/
theorem nbr_cut [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hn : nz G ≤ n) {v x y w z : V}
    (huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y) (hxy : x ≠ y)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hzv : z ≠ v) (hrz : (del G x).Reachable v z) (hrw : ¬ (del G x).Reachable v w) :
    ∃ k, 2 * k ≤ n ∧ Dec G k := by
  obtain ⟨J, hJ⟩ : ∃ J : Set V, ∀ q, q ∈ J ↔ (del G x).Reachable w q := ⟨_, fun _ => Iff.rfl⟩
  have hwx : w ≠ x := hxw.ne.symm
  have hvx' : v ≠ x := hvx.ne
  have hwJ : w ∈ J := (hJ w).mpr SimpleGraph.Reachable.rfl
  have hJcl : ∀ p q, p ∈ J → (del G x).Adj p q → q ∈ J := fun p q hp hpq =>
    (hJ q).mpr (((hJ p).mp hp).trans hpq.reachable)
  have hxJ : x ∉ J := fun h => del_reach_ne ((hJ x).mp h) hwx rfl
  have hvJ : v ∉ J := fun h => hrw ((hJ v).mp h).symm
  have hzJ : z ∉ J := fun h => hrw (hrz.trans ((hJ z).mp h).symm)
  have hyJ : y ∉ J := fun h => hvJ (hJcl y v h ⟨hvy.symm, hxy.symm, hvx'⟩)
  have hedge : ∀ a b, G.Adj a b → b ∈ J → a ∈ J ∨ a = x := by
    intro a b hab hb
    by_cases hax : a = x
    · exact Or.inr hax
    · exact Or.inl (hJcl b a hb ⟨hab.symm, fun h => hxJ (h ▸ hb), hax⟩)
  have hA : ∀ p q, (touch G J).Adj p q → G.Adj p q := fun _ _ h => h.1
  have hAin : ∀ p q, (touch G J).Adj p q → p ∈ J ∨ p = x := by
    rintro p q ⟨h1, h2 | h2⟩
    · exact Or.inl h2
    · exact hedge p q h1 h2
  have hBadj : ∀ p q, (rem (avoid G J) [s(x, z), s(x, v)]).Adj p q ↔
      G.Adj p q ∧ p ∉ J ∧ q ∉ J ∧ s(p, q) ≠ s(x, z) ∧ s(p, q) ≠ s(x, v) := by
    intro p q
    rw [rem_adj, avoid_adj]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hCadj : ∀ p q, (rem (avoid G J) [s(x, z)]).Adj p q ↔
      G.Adj p q ∧ p ∉ J ∧ q ∉ J ∧ s(p, q) ≠ s(x, z) := by
    intro p q
    rw [rem_adj, avoid_adj]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  have hB : ∀ p q, (rem (avoid G J) [s(x, z), s(x, v)]).Adj p q → G.Adj p q := fun p q h =>
    ((hBadj p q).mp h).1
  have hxA : ∀ d, (touch G J).Adj x d → d = w := by
    rintro d ⟨h1, h2 | h2⟩
    · exact absurd h2 hxJ
    · rcases hNx d h1 with rfl | rfl | rfl
      · exact absurd h2 hvJ
      · rfl
      · exact absurd h2 hzJ
  have hxwA : (touch G J).Adj x w := ⟨hxw, Or.inr hwJ⟩
  have hxB : ∀ d, ¬ (rem (avoid G J) [s(x, z), s(x, v)]).Adj x d := by
    intro d h
    rw [hBadj] at h
    rcases hNx d h.1 with rfl | rfl | rfl
    · exact h.2.2.2.2 rfl
    · exact h.2.2.1 hwJ
    · exact h.2.2.2.1 rfl
  have hvA : ∀ d, ¬ (touch G J).Adj v d := by
    intro d h
    rcases hAin v d h with h | h
    · exact hvJ h
    · exact hvx' h
  have hzA : ∀ d, ¬ (touch G J).Adj z d := by
    intro d h
    rcases hAin z d h with h | h
    · exact hzJ h
    · exact hxz.ne h.symm
  have hvyB : (rem (avoid G J) [s(x, z), s(x, v)]).Adj v y := by
    rw [hBadj]
    refine ⟨hvy, hvJ, hyJ, fun he => ?_, fun he => ?_⟩
    · rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨-, h⟩
      · exact hvx' h
      · exact hxy h.symm
    · rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨-, h⟩
      · exact hvx' h
      · exact hxy h.symm
  have hvB : ∀ d, (rem (avoid G J) [s(x, z), s(x, v)]).Adj v d → d = y := by
    intro d h
    rw [hBadj] at h
    rcases hNv d h.1 with rfl | rfl
    · exact absurd Sym2.eq_swap h.2.2.2.2
    · rfl
  have hntA : NoTri (touch G J) := by
    refine notri_sub hA huniq (fun c c' h _ => (hvA c h).elim) x x (fun p hp h1 _ _ d hd => ?_)
    obtain ⟨c, hc⟩ := hp
    exact ⟨hd, Or.inl ((hAin p c hc).resolve_right h1)⟩
  have hntB : NoTri (rem (avoid G J) [s(x, z), s(x, v)]) := by
    refine notri_sub hB huniq (fun c c' h h' => (hvB c h).trans (hvB c' h').symm) z y
      (fun p hp h1 _ h3 d hd => ?_)
    obtain ⟨c, hc⟩ := hp
    have hpx : p ≠ x := by
      rintro rfl
      exact hxB c hc
    rw [hBadj] at hc ⊢
    refine ⟨hd, hc.2.1, fun hdJ => ?_, fun he => ?_, fun he => ?_⟩
    · rcases hedge p d hd hdJ with h | h
      · exact hc.2.1 h
      · exact hpx h
    · rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      · exact hpx h
      · exact h1 h
    · rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
      · exact hpx h
      · exact h3 h
  have hnz : nz (touch G J) + nz (rem (avoid G J) [s(x, z), s(x, v)]) ≤ nz G := by
    refine nz_add_le hA hB (fun a c d h1 h2 => ?_)
    rcases hAin a c h1 with h | h
    · exact ((hBadj a d).mp h2).2.1 h
    · exact hxB d (h ▸ h2)
  have hposA : 0 < nz (touch G J) := nz_pos hxwA
  have hposB : 0 < nz (rem (avoid G J) [s(x, z), s(x, v)]) := nz_pos hvyB
  obtain ⟨k1, hk1, hd1⟩ := hIH _ (hdeg.mono hA) hntA (by omega)
  obtain ⟨k2, hk2, hd2⟩ := hIH _ (hdeg.mono hB) hntB (by omega)
  have hdC : Dec (rem (avoid G J) [s(x, z)]) k2 := by
    refine hd2.ext hvyB hvB (us := [x]) (by simpa using hvx') ?_ (fun p q => ?_)
    · intro u hu
      rw [List.mem_singleton] at hu
      subst hu
      exact hxB
    · simp only [E_cons_cons, E_single, List.mem_cons, List.not_mem_nil, or_false]
      rw [hBadj, hCadj]
      constructor
      · intro h
        by_cases he : s(p, q) = s(x, v)
        · exact Or.inr (he.trans Sym2.eq_swap)
        · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, he⟩
      · rintro (h | h)
        · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
        · have hne : s(p, q) ≠ s(x, z) := by
            rw [h]
            intro he
            rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | ⟨h, -⟩
            · exact hvx' h
            · exact hzv h.symm
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hvx, hvJ, hxJ, hne⟩
          · exact ⟨hvx.symm, hxJ, hvJ, hne⟩
  refine ⟨k1 + k2, by omega, hd1.union_ext hdC (w := x) (c := w) (us := [z]) hxwA hxA ?_ ?_ ?_ ?_ ?_⟩
  · simpa using hxz.ne
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    exact hzA
  · intro p q h1 h2
    rw [hCadj] at h2
    rcases h1.2 with h | h
    · exact h2.2.1 h
    · exact h2.2.2.1 h
  · intro p q h1 h2
    simp only [E_cons_cons, E_single, List.mem_cons, List.not_mem_nil, or_false] at h1
    exact ((hCadj p q).mp h2).2.2.2 h1
  · intro p q
    simp only [E_cons_cons, E_single, List.mem_cons, List.not_mem_nil, or_false]
    rw [hCadj]
    constructor
    · intro h
      by_cases hpJ : p ∈ J ∨ q ∈ J
      · exact Or.inl ⟨h, hpJ⟩
      · by_cases he : s(p, q) = s(x, z)
        · exact Or.inr (Or.inl he)
        · rw [not_or] at hpJ
          exact Or.inr (Or.inr ⟨h, hpJ.1, hpJ.2, he⟩)
    · rintro (h | h | h)
      · exact h.1
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxz
        · exact hxz.symm
      · exact h.1

/-- Paper, Claim 2, Case 1: `v` is pendant at `x`, the other neighbours `w`, `z` of `x` are
joined by a path avoiding `x`, and `w` has exactly the neighbours `x`, `s`, `o`, where `s` is
the second vertex of the path. -/
theorem pend_path [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x w z s o : V} {r : List V}
    (hvx : G.Adj v x) (hNv : ∀ d, G.Adj v d → d = x)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hwv : w ≠ v) (hzv : z ≠ v) (hwz : w ≠ z)
    (hl : Pth (del G x) w z (w :: s :: r))
    (hwo : G.Adj w o) (hos : o ≠ s) (hox : o ≠ x)
    (hNw : ∀ d, G.Adj w d → d = x ∨ d = s ∨ d = o) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hnd := hl.nodup
  have hzx : z ≠ x := hxz.ne.symm
  have hwx : w ≠ x := hxw.ne.symm
  have hvx' : v ≠ x := hvx.ne
  have hxl : x ∉ w :: s :: r := pth_del_not_mem hl hzx
  have hlG : Pth G w z (w :: s :: r) := hl.mono (fun _ _ h => h.1)
  have hE : E ((w :: s :: r) ++ [x]) = E (w :: s :: r) ++ [s(z, x)] := E_snoc_pth hl x
  have hEq : E (w :: [x, v]) = [s(w, x), s(x, v)] := by simp
  have hiso : ∀ u ∈ [x, v], ∀ d,
      ¬ (rem G (E ((w :: s :: r) ++ [x]) ++ E (w :: [x, v]))).Adj u d := by
    rw [hE, hEq]
    intro u hu d hd
    rw [rem_adj] at hd
    obtain ⟨h1, h2⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rcases hNx d h1 with rfl | rfl | rfl <;> exact absurd (by simp) h2
    · have := hNv d h1
      subst this
      exact absurd (by simp) h2
  refine reduce hIH hdeg hnt hn (P := (w :: s :: r) ++ [x]) ?_ ?_ (w := w) (us := [x, v]) ?_ ?_
    ?_ ?_ hiso (u := x) (v := v) hvx'.symm ⟨v, hvx.symm⟩ ⟨x, hvx⟩ (hiso x (by simp))
    (hiso v (by simp))
  · rw [List.nodup_append]
    refine ⟨hnd, by simp, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb
    subst hab
    exact hxl ha
  · rw [hE]
    exact adj_append hlG.adj (adj_cons hxz.symm adj_nil)
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  · rw [hEq]
    exact adj_cons hxw.symm (adj_cons hvx.symm adj_nil)
  · rw [hE, hEq]
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · rcases List.mem_append.mp he with h | h
      · exact hxl (mem_E_mem h).2
      · rw [List.mem_singleton] at h
        rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
        · exact hwz h
        · exact hwx h
    · rcases List.mem_append.mp he with h | h
      · exact hxl (mem_E_mem h).1
      · rw [List.mem_singleton] at h
        rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨-, h⟩
        · exact hzx h.symm
        · exact hzv h.symm
  · intro _
    rw [hE, hEq]
    refine ⟨o, rem_adj.mpr ⟨hwo, ?_⟩, fun c' hc' => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h | h) | h | h)
      · exact hos ((E_head hnd o).mp h)
      · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
        · exact hwz h
        · exact hwx h
      · rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
        · exact hox h
        · exact hwx h
      · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
        · exact hwx h
        · exact hwv h
    · rw [rem_adj] at hc'
      obtain ⟨h1, h2⟩ := hc'
      rcases hNw c' h1 with rfl | rfl | rfl
      · exact absurd (by simp) h2
      · exact absurd (by simp) h2
      · rfl

/-- Paper, Case 1: a neighbour `x` of `v` with neighbours `v`, `w`, `z`, where `z` has exactly
the neighbours `x`, `s`, `t` and `z :: s :: r` is a shortest path from `z` to `v` avoiding
`x`. -/
theorem case1 [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x y w z s t : V} {r : List V}
    (hvx : G.Adj v x) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hwv : w ≠ v) (hzv : z ≠ v) (hwz : w ≠ z)
    (hl : Pth (del G x) z v (z :: s :: r))
    (hmin : ∀ l', Pth (del G x) z v l' → (z :: s :: r).length ≤ l'.length)
    (hzt : G.Adj z t) (hts : t ≠ s) (htx : t ≠ x)
    (hNz : ∀ d, G.Adj z d → d = x ∨ d = s ∨ d = t) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hnd := hl.nodup
  have hzx : z ≠ x := hxz.ne.symm
  have hvx' : v ≠ x := hvx.ne
  obtain ⟨m, p0, hm, hp0⟩ := hl.shape_last hzv
  have hNv' : ∀ c, G.Adj v c → c = x ∨ c = p0 := by
    intro c hc
    rcases hNv c hc with h | h
    · exact Or.inl h
    · rcases hNv p0 hp0.1.symm with h' | h'
      · exact absurd h' hp0.2.1
      · exact Or.inr (h.trans h'.symm)
  have hxl : x ∉ z :: s :: r := pth_del_not_mem hl hvx'
  have htl : t ∉ z :: s :: r := by
    simp only [List.mem_cons]
    rintro (rfl | rfl | h)
    · exact hzt.ne rfl
    · exact hts rfl
    · exact hl.no_chord hmin t h ⟨hzt, hzx, htx⟩
  have hlG : Pth G z v (z :: s :: r) := hl.mono (fun _ _ h => h.1)
  have hE : E ((z :: s :: r) ++ [x]) = E (z :: s :: r) ++ [s(v, x)] := E_snoc_pth hl x
  have hEP : E (t :: ((z :: s :: r) ++ [x])) = s(t, z) :: (E (z :: s :: r) ++ [s(v, x)]) := by
    rw [← hE]
    rfl
  have hEq : E (x :: [z]) = [s(x, z)] := by simp
  have hEvp : s(v, p0) ∈ E (z :: s :: r) := by
    rw [hm]
    exact (E_last (hm ▸ hnd) p0).mpr rfl
  have hzK : ∀ d, ¬ (rem G (E (t :: ((z :: s :: r) ++ [x])) ++ E (x :: [z]))).Adj z d := by
    rw [hEP, hEq]
    intro d hd
    rw [rem_adj] at hd
    obtain ⟨h1, h2⟩ := hd
    rcases hNz d h1 with rfl | rfl | rfl <;> exact absurd (by simp) h2
  have hvK : ∀ d, ¬ (rem G (E (t :: ((z :: s :: r) ++ [x])) ++ E (x :: [z]))).Adj v d := by
    rw [hEP, hEq]
    intro d hd
    rw [rem_adj] at hd
    obtain ⟨h1, h2⟩ := hd
    rcases hNv' d h1 with rfl | rfl
    · exact absurd (by simp) h2
    · exact h2 (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hEvp)))
  refine reduce hIH hdeg hnt hn (P := t :: ((z :: s :: r) ++ [x])) ?_ ?_ (w := x) (us := [z])
    ?_ ?_ ?_ ?_ ?_ (u := z) (v := v) hzv ⟨x, hxz.symm⟩ ⟨x, hvx⟩ hzK hvK
  · rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun h => ?_, hnd, by simp, ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact htl h
      · exact htx (List.mem_singleton.mp h)
    · intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb
      subst hab
      exact hxl ha
  · rw [hEP]
    exact adj_cons hzt.symm (adj_append hlG.adj (adj_cons hvx adj_nil))
  · simpa using hxz.ne
  · rw [hEq]
    exact adj_cons hxz adj_nil
  · rw [hEP, hEq]
    intro e he
    rw [List.mem_singleton]
    rintro rfl
    rcases List.mem_cons.mp he with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
      · exact htx h.symm
      · exact hzx h.symm
    · rcases List.mem_append.mp h with h | h
      · exact hxl (mem_E_mem h).1
      · rw [List.mem_singleton] at h
        rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨-, h⟩
        · exact hvx' h.symm
        · exact hzv h
  · intro _
    rw [hEP, hEq]
    refine ⟨w, rem_adj.mpr ⟨hxw, ?_⟩, fun c' hc' => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ((h | h | h) | h)
      · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
        · exact htx h.symm
        · exact hzx h.symm
      · exact hxl (mem_E_mem h).1
      · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨-, h⟩
        · exact hvx' h.symm
        · exact hwv h
      · rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
        · exact hwz h
        · exact hzx h.symm
    · rw [rem_adj] at hc'
      obtain ⟨h1, h2⟩ := hc'
      rcases hNx c' h1 with rfl | rfl | rfl
      · exact absurd (by simp) h2
      · rfl
      · exact absurd (by simp) h2
  · intro u hu
    rw [List.mem_singleton] at hu
    subst hu
    exact hzK

/-- Paper, Case 2.1: both neighbours `x`, `y` of `v` have three neighbours, they are not
adjacent and have a common neighbour `z` other than `v`. -/
theorem case21 [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x y z w k : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y)
    (hxz : G.Adj x z) (hxw : G.Adj x w) (hNx : ∀ d, G.Adj x d → d = v ∨ d = z ∨ d = w)
    (hyz : G.Adj y z) (hyk : G.Adj y k) (hNy : ∀ d, G.Adj y d → d = v ∨ d = z ∨ d = k)
    (hxy : x ≠ y) (hzv : z ≠ v) (hwv : w ≠ v) (hwz : w ≠ z) (hwy : w ≠ y) (hkv : k ≠ v)
    (hkz : k ≠ z) (hkx : k ≠ x) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have h1 := hvx.ne
  have h2 := hvy.ne
  have h3 := hxz.ne
  have h4 := hxw.ne
  have h5 := hyz.ne
  have h6 := hyk.ne
  have hEP : E [y, z, x, w] = [s(y, z), s(z, x), s(x, w)] := by simp
  have hEq : E (y :: [v, x]) = [s(y, v), s(v, x)] := by simp
  have hiso : ∀ u ∈ [v, x], ∀ d, ¬ (rem G (E [y, z, x, w] ++ E (y :: [v, x]))).Adj u d := by
    rw [hEP, hEq]
    intro u hu d hd
    rw [rem_adj] at hd
    obtain ⟨g1, g2⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rcases hNv d g1 with rfl | rfl <;> exact absurd (by simp) g2
    · rcases hNx d g1 with rfl | rfl | rfl <;> exact absurd (by simp) g2
  refine reduce hIH hdeg hnt hn (P := [y, z, x, w]) ?_ ?_ (w := y) (us := [v, x]) ?_ ?_ ?_ ?_
    hiso (u := x) (v := v) h1.symm ⟨v, hvx.symm⟩ ⟨x, hvx⟩ (hiso x (by simp)) (hiso v (by simp))
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  · rw [hEP]
    exact adj_cons hyz (adj_cons hxz.symm (adj_cons hxw adj_nil))
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  · rw [hEq]
    exact adj_cons hvy.symm (adj_cons hvx adj_nil)
  · rw [hEP, hEq]
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl <;> simp only [Sym2.eq_iff] <;> grind
  · intro _
    rw [hEP, hEq]
    refine ⟨k, rem_adj.mpr ⟨hyk, ?_⟩, fun c' hc' => ?_⟩
    · simp only [List.mem_append, List.mem_cons, Sym2.eq_iff, List.not_mem_nil, or_false]
      grind
    · rw [rem_adj] at hc'
      obtain ⟨g1, g2⟩ := hc'
      rcases hNy c' g1 with rfl | rfl | rfl
      · exact absurd (by simp) g2
      · exact absurd (by simp) g2
      · rfl

/-- Paper, Case 2.2: the neighbours `x`, `y` of `v` are adjacent, `x` has the neighbours `v`,
`y`, `z`, and `y` has the neighbours `x`, `v`, `p0`, `o`, where `p0` precedes `y` on a path
from `z` to `v` that avoids `x`. -/
theorem case22 [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x y z p0 o : V} {m : List V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = y ∨ d = z)
    (hzv : z ≠ v) (hl : Pth (del G x) z v (m ++ [p0, y, v]))
    (hyo : G.Adj y o) (hop : o ≠ p0) (hox : o ≠ x) (hov : o ≠ v)
    (hNy : ∀ d, G.Adj y d → d = x ∨ d = v ∨ d = p0 ∨ d = o) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hnd := hl.nodup
  have hvx' : v ≠ x := hvx.ne
  have hxl : x ∉ m ++ [p0, y, v] := pth_del_not_mem hl hvx'
  obtain ⟨t, ht⟩ := hl.head_eq
  have hPn : (x :: (m ++ [p0, y, v])).Nodup := List.nodup_cons.mpr ⟨hxl, hnd⟩
  have hEP : E (x :: (m ++ [p0, y, v])) = s(x, z) :: E (m ++ [p0, y, v]) := by
    rw [ht]
    rfl
  have hEy : ∀ c, s(y, c) ∈ E (x :: (m ++ [p0, y, v])) ↔ c = p0 ∨ c = v := by
    have e1 : x :: (m ++ [p0, y, v]) = (x :: m) ++ p0 :: y :: v :: [] := by simp
    intro c
    rw [e1]
    exact E_mid (e1 ▸ hPn) c
  have hEv : ∀ c, s(v, c) ∈ E (x :: (m ++ [p0, y, v])) ↔ c = y := by
    have e1 : x :: (m ++ [p0, y, v]) = (x :: (m ++ [p0])) ++ [y, v] := by simp
    intro c
    rw [e1]
    exact E_last (e1 ▸ hPn) c
  have hEx : ∀ c, s(x, c) ∈ E (x :: (m ++ [p0, y, v])) ↔ c = z := by
    intro c
    rw [ht]
    exact E_head (ht ▸ hPn) c
  have hlG : Pth G z v (m ++ [p0, y, v]) := hl.mono (fun _ _ h => h.1)
  have hEq : E (y :: [x, v]) = [s(y, x), s(x, v)] := by simp
  have hp0l : p0 ∈ m ++ [p0, y, v] := by simp
  have hiso : ∀ u ∈ [x, v], ∀ d,
      ¬ (rem G (E (x :: (m ++ [p0, y, v])) ++ E (y :: [x, v]))).Adj u d := by
    rw [hEq]
    intro u hu d hd
    rw [rem_adj] at hd
    obtain ⟨g1, g2⟩ := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · rcases hNx d g1 with rfl | rfl | rfl
      · exact g2 (List.mem_append_right _ (by simp))
      · exact g2 (List.mem_append_right _ (by simp))
      · exact g2 (List.mem_append_left _ ((hEx _).mpr rfl))
    · rcases hNv d g1 with rfl | rfl
      · exact g2 (List.mem_append_right _ (by simp))
      · exact g2 (List.mem_append_left _ ((hEv _).mpr rfl))
  refine reduce hIH hdeg hnt hn (P := x :: (m ++ [p0, y, v])) hPn ?_ (w := y) (us := [x, v]) ?_
    ?_ ?_ ?_ hiso (u := x) (v := v) hvx'.symm ⟨v, hvx.symm⟩ ⟨x, hvx⟩ (hiso x (by simp))
    (hiso v (by simp))
  · rw [hEP]
    exact adj_cons hxz hlG.adj
  · have := hxy.ne
    have := hvy.ne
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  · rw [hEq]
    exact adj_cons hxy.symm (adj_cons hvx.symm adj_nil)
  · rw [hEq]
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl)
    · rcases (hEy x).mp he with h | h
      · exact hxl (h ▸ hp0l)
      · exact hvx' h.symm
    · exact hzv ((hEx v).mp he).symm
  · intro _
    rw [hEq]
    refine ⟨o, rem_adj.mpr ⟨hyo, fun hm => ?_⟩, fun c' hc' => ?_⟩
    · rcases List.mem_append.mp hm with h | h
      · rcases (hEy o).mp h with h | h
        · exact hop h
        · exact hov h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h, -⟩
          · exact hox h
          · exact hxy.ne h.symm
        · rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
          · exact hxy.ne h.symm
          · exact hvy.ne h.symm
    · rw [rem_adj] at hc'
      obtain ⟨g1, g2⟩ := hc'
      rcases hNy c' g1 with rfl | rfl | rfl | rfl
      · exact absurd (List.mem_append_right _ (by simp)) g2
      · exact absurd (List.mem_append_left _ ((hEy _).mpr (Or.inr rfl))) g2
      · exact absurd (List.mem_append_left _ ((hEy _).mpr (Or.inl rfl))) g2
      · rfl

/-- A vertex that is not low, has at most two neighbours outside a set `rm` and at most the
neighbour `e` inside it has exactly three neighbours. -/
theorem deg3_of {G : SimpleGraph V} {p e : V} (rm : V → Prop) (hnl : ¬ Low G p)
    (h2 : ∀ a b c, ¬ rm a → ¬ rm b → ¬ rm c → G.Adj p a → G.Adj p b → G.Adj p c →
      a = b ∨ a = c ∨ b = c)
    (he : ∀ d, G.Adj p d → rm d → d = e) :
    ∃ w z, rm e ∧ G.Adj p e ∧ G.Adj p w ∧ G.Adj p z ∧ w ≠ z ∧ ¬ rm w ∧ ¬ rm z ∧
      ∀ d, G.Adj p d → d = e ∨ d = w ∨ d = z := by
  obtain ⟨a, b, c, ga, gb, gc, n1, n2, n3⟩ := not_low hnl
  have key : ∀ e' w z, G.Adj p e' → rm e' → G.Adj p w → G.Adj p z → w ≠ z → ¬ rm w → ¬ rm z →
      ∃ w z, rm e ∧ G.Adj p e ∧ G.Adj p w ∧ G.Adj p z ∧ w ≠ z ∧ ¬ rm w ∧ ¬ rm z ∧
        ∀ d, G.Adj p d → d = e ∨ d = w ∨ d = z := by
    intro e' w z g1 r1 g2 g3 hwz r2 r3
    have := he e' g1 r1
    subst this
    refine ⟨w, z, r1, g1, g2, g3, hwz, r2, r3, fun d hd => ?_⟩
    by_cases hd' : rm d
    · exact Or.inl (he d hd hd')
    · rcases h2 w z d r2 r3 hd' g2 g3 hd with h | h | h
      · exact absurd h hwz
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h.symm)
  by_cases ha : rm a
  · have hb : ¬ rm b := fun hb => n1 ((he a ga ha).trans (he b gb hb).symm)
    have hc : ¬ rm c := fun hc => n2 ((he a ga ha).trans (he c gc hc).symm)
    exact key a b c ga ha gb gc n3 hb hc
  · by_cases hb : rm b
    · have hc : ¬ rm c := fun hc => n3 ((he b gb hb).trans (he c gc hc).symm)
      exact key b a c gb hb ga gc n2 ha hc
    · by_cases hc : rm c
      · exact key c a b gc hc ga gb n1 ha hb
      · rcases h2 a b c ha hb hc ga gb gc with h | h | h
        · exact absurd h n1
        · exact absurd h n2
        · exact absurd h n3

/-- `pend_path` with the two further neighbours of `w` in any order. -/
theorem pend_path' [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x w z a b : V}
    (hvx : G.Adj v x) (hNv : ∀ d, G.Adj v d → d = x)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hwv : w ≠ v) (hzv : z ≠ v) (hwz : w ≠ z) (hr : (del G x).Reachable w z)
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hNw : ∀ d, G.Adj w d → d = x ∨ d = a ∨ d = b) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  obtain ⟨l, hl⟩ := exists_pth hr
  obtain ⟨s, r, rfl, hws⟩ := hl.shape_head hwz
  rcases hNw s hws.1 with h | h | h
  · exact absurd h hws.2.2
  · subst h
    exact pend_path hIH hdeg hnt hn hvx hNv hxw hxz hNx hwv hzv hwz hl hwb hab.symm hbx hNw
  · subst h
    exact pend_path hIH hdeg hnt hn hvx hNv hxw hxz hNx hwv hzv hwz hl hwa hab hax
      (fun d hd => by rcases hNw d hd with h | h | h <;> tauto)

/-- `case1` with a shortest path chosen and the two further neighbours of `z` in any order. -/
theorem case1' [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x y w z a b : V}
    (hvx : G.Adj v x) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hwv : w ≠ v) (hzv : z ≠ v) (hwz : w ≠ z) (hrz : (del G x).Reachable v z)
    (hza : G.Adj z a) (hzb : G.Adj z b) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hNz : ∀ d, G.Adj z d → d = x ∨ d = a ∨ d = b) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  obtain ⟨l, hl, hmin⟩ := exists_min_pth (exists_pth hrz.symm)
  obtain ⟨s, r, rfl, hzs⟩ := hl.shape_head hzv
  rcases hNz s hzs.1 with h | h | h
  · exact absurd h hzs.2.2
  · subst h
    exact case1 hIH hdeg hnt hn hvx hNv hxw hxz hNx hwv hzv hwz hl hmin hzb hab.symm hbx hNz
  · subst h
    exact case1 hIH hdeg hnt hn hvx hNv hxw hxz hNx hwv hzv hwz hl hmin hza hab hax
      (fun d hd => by rcases hNz d hd with h | h | h <;> tauto)

/-- `case22` with a path chosen and the two further neighbours of `y` in any order. -/
theorem case22' [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x y z a b : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = y ∨ d = z)
    (hzv : z ≠ v) (hzy : z ≠ y) (hrz : (del G x).Reachable v z)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hab : a ≠ b) (hav : a ≠ v) (hax : a ≠ x)
    (hbv : b ≠ v) (hbx : b ≠ x) (hNy : ∀ d, G.Adj y d → d = x ∨ d = v ∨ d = a ∨ d = b) :
    ∃ k, 2 * k ≤ n ∧ Dec G k := by
  obtain ⟨l, hl⟩ := exists_pth hrz.symm
  obtain ⟨m1, p1, hm1, hp1⟩ := hl.shape_last hzv
  have hp1y : p1 = y := by
    rcases hNv p1 hp1.1.symm with h | h
    · exact absurd h hp1.2.1
    · exact h
  subst hp1y
  subst hm1
  have hrev : Pth (del G x) v z (v :: p1 :: m1.reverse) := by
    have := hl.reverse
    simpa using this
  have hsuf : Pth (del G x) p1 z (p1 :: m1.reverse) := Pth.suffix (l1 := [v]) hrev
  obtain ⟨p0, r', hr', hyp0⟩ := hsuf.shape_head hzy.symm
  have hm : m1 = r'.reverse ++ [p0] := by
    have h := congrArg List.reverse (List.cons.inj hr').2
    simpa using h
  subst hm
  have hl' : Pth (del G x) z v (r'.reverse ++ [p0, p1, v]) := by
    have e : r'.reverse ++ [p0] ++ [p1, v] = r'.reverse ++ [p0, p1, v] := by simp
    rw [← e]
    exact hl
  have hp0v : p0 ≠ v := by
    have := hl'.nodup
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at this
    grind
  rcases hNy p0 hyp0.1 with h | h | h | h
  · exact absurd h hyp0.2.2
  · exact absurd h hp0v
  · subst h
    exact case22 hIH hdeg hnt hn hvx hvy hNv hxy hxz hNx hzv hl' hyb hab.symm hbx hbv hNy
  · subst h
    exact case22 hIH hdeg hnt hn hvx hvy hNv hxy hxz hNx hzv hl' hya hab hax hav
      (fun d hd => by rcases hNy d hd with h | h | h | h <;> tauto)

/-- `case21` with the common neighbour `p` at any position in the neighbour lists. -/
theorem case21' [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x y p w z a b : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hya : G.Adj y a) (hyb : G.Adj y b) (hNy : ∀ d, G.Adj y d → d = v ∨ d = a ∨ d = b)
    (hxy : x ≠ y) (hwv : w ≠ v) (hzv : z ≠ v) (hwz : w ≠ z) (hwy : w ≠ y) (hzy : z ≠ y)
    (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hpx : p = w ∨ p = z) (hpy : p = a ∨ p = b) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hNx' : ∀ d, G.Adj x d → d = v ∨ d = z ∨ d = w := fun d hd => by
    rcases hNx d hd with h | h | h <;> tauto
  have hNy' : ∀ d, G.Adj y d → d = v ∨ d = b ∨ d = a := fun d hd => by
    rcases hNy d hd with h | h | h <;> tauto
  rcases hpx with h1 | h1 <;> rcases hpy with h2 | h2
  · have e : w = a := h1.symm.trans h2
    subst e
    exact case21 hIH hdeg hnt hn hvx hvy hNv hxw hxz hNx hya hyb hNy hxy hwv hzv hwz.symm hzy
      hbv hab.symm hbx
  · have e : w = b := h1.symm.trans h2
    subst e
    exact case21 hIH hdeg hnt hn hvx hvy hNv hxw hxz hNx hyb hya hNy' hxy hwv hzv hwz.symm hzy
      hav hab hax
  · have e : z = a := h1.symm.trans h2
    subst e
    exact case21 hIH hdeg hnt hn hvx hvy hNv hxz hxw hNx' hya hyb hNy hxy hzv hwv hwz hwy
      hbv hab.symm hbx
  · have e : z = b := h1.symm.trans h2
    subst e
    exact case21 hIH hdeg hnt hn hvx hvy hNv hxz hxw hNx' hyb hya hNy' hxy hzv hwv hwz hwy
      hav hab hax

/-- Paper, Claims 3 and 4 for a neighbour `x` of `v` with neighbours `v`, `w`, `z`: either the
graph is decomposed, or both `w` and `z` are joined to `v` by paths avoiding `x`. -/
theorem reach_nbrs [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hn : nz G ≤ n) {v x y w z : V}
    (huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y) (hxy : x ≠ y)
    (hr : (del G v).Reachable x y)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hwv : w ≠ v) (hzv : z ≠ v) :
    (∃ k, 2 * k ≤ n ∧ Dec G k) ∨ ((del G x).Reachable v w ∧ (del G x).Reachable v z) := by
  have hq : ∃ q, G.Adj x q ∧ q ≠ v ∧ (del G x).Reachable v q := by
    by_contra hcon
    push Not at hcon
    have hvy' : (del G x).Adj v y := ⟨hvy, hvx.ne, hxy.symm⟩
    have hxS := reach_closed (H := del G v) (S := {q | q ≠ v ∧ (del G x).Reachable v q}) ?_
      hr.symm ⟨hvy.ne.symm, hvy'.reachable⟩
    · exact del_reach_ne hxS.2 hvx.ne rfl
    · rintro p q ⟨hpv, hpr⟩ hpq
      refine ⟨hpq.2.2, ?_⟩
      have hpx : p ≠ x := del_reach_ne hpr hvx.ne
      by_cases hqx : q = x
      · subst hqx
        exact absurd hpr (hcon p hpq.1.symm hpv)
      · have hpq' : (del G x).Adj p q := ⟨hpq.1, hpx, hqx⟩
        exact hpr.trans hpq'.reachable
  obtain ⟨q, hq1, hq2, hq3⟩ := hq
  have hNx' : ∀ d, G.Adj x d → d = v ∨ d = z ∨ d = w := fun d hd => by
    rcases hNx d hd with h | h | h <;> tauto
  rcases hNx q hq1 with h | h | h
  · exact absurd h hq2
  · subst h
    by_cases hz : (del G x).Reachable v z
    · exact Or.inr ⟨hq3, hz⟩
    · exact Or.inl (nbr_cut hIH hdeg hn huniq hvx hvy hNv hxy hxz hxw hNx' hwv hq3 hz)
  · subst h
    by_cases hw : (del G x).Reachable v w
    · exact Or.inr ⟨hw, hq3⟩
    · exact Or.inl (nbr_cut hIH hdeg hn huniq hvx hvy hNv hxy hxw hxz hNx hzv hq3 hw)

/-- The unique low vertex `v` is pendant (paper, Claim 2). -/
theorem pend [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x : V}
    (huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v)
    (hvx : G.Adj v x) (hNv : ∀ d, G.Adj v d → d = x) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  have hxv : x ≠ v := hvx.ne.symm
  obtain ⟨p, hp, hpv, h2⟩ := deg2_pick hdeg (fun q => q = v) ⟨x, ⟨v, hvx.symm⟩, hxv⟩
  have hnl : ¬ Low G p := fun h => hpv (huniq p hp h)
  obtain ⟨w, z, -, hpv', hpw, hpz, hwz, hwv, hzv, hNp⟩ :=
    deg3_of (e := v) (fun q => q = v) hnl h2 (fun d _ h => h)
  have hpx : x = p := (hNv p hpv'.symm).symm
  subst hpx
  have hwx : w ≠ x := hpw.ne.symm
  have hNp' : ∀ d, G.Adj x d → d = v ∨ d = z ∨ d = w := fun d hd => by
    rcases hNp d hd with h | h | h <;> tauto
  by_cases hr : (del G x).Reachable w z
  · obtain ⟨p1, hp1, hp1rm, h2'⟩ := deg2_pick hdeg (fun q => q = v ∨ q = x)
      ⟨w, ⟨x, hpw.symm⟩, fun h => h.elim hwv hwx⟩
    have hp1v : p1 ≠ v := fun h => hp1rm (Or.inl h)
    have hp1x : p1 ≠ x := fun h => hp1rm (Or.inr h)
    have hnl1 : ¬ Low G p1 := fun h => hp1v (huniq p1 hp1 h)
    have h1v : ¬ G.Adj p1 v := fun h => hp1x (hNv p1 h.symm)
    obtain ⟨a, b, -, h1x, hpa, hpb, hab, hra, hrb, hN1⟩ :=
      deg3_of (e := x) (fun q => q = v ∨ q = x) hnl1 h2' (fun d hd hrm => by
        rcases hrm with h | h
        · exact absurd (h ▸ hd) h1v
        · exact h)
    have hax : a ≠ x := fun h => hra (Or.inr h)
    have hbx : b ≠ x := fun h => hrb (Or.inr h)
    rcases hNp p1 h1x.symm with h | h | h
    · exact absurd h hp1v
    · subst h
      exact pend_path' hIH hdeg hnt hn hvx hNv hpw hpz hNp hwv hzv hwz hr hpa hpb hab hax hbx hN1
    · subst h
      exact pend_path' hIH hdeg hnt hn hvx hNv hpz hpw hNp' hzv hwv hwz.symm hr.symm hpa hpb
        hab hax hbx hN1
  · exact pend_cut hIH hdeg hn huniq hvx hNv hpw hpz hNp hwv hzv hr

/-- The unique low vertex `v` has two neighbours `x`, `y`, and `x` has the neighbours `v`,
`w`, `z` (paper, Claims 3 and 4 and Cases 1, 2.1, 2.2). -/
theorem deg2_core [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x y w z : V}
    (huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hNv : ∀ d, G.Adj v d → d = x ∨ d = y) (hxy : x ≠ y)
    (hr : (del G v).Reachable x y)
    (hxw : G.Adj x w) (hxz : G.Adj x z) (hNx : ∀ d, G.Adj x d → d = v ∨ d = w ∨ d = z)
    (hwv : w ≠ v) (hzv : z ≠ v) (hwz : w ≠ z) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  rcases reach_nbrs hIH hdeg hn huniq hvx hvy hNv hxy hr hxw hxz hNx hwv hzv with h | ⟨hrw, hrz⟩
  · exact h
  have hxv : x ≠ v := hvx.ne.symm
  have hyv : y ≠ v := hvy.ne.symm
  have hwx : w ≠ x := hxw.ne.symm
  have hNx' : ∀ d, G.Adj x d → d = v ∨ d = z ∨ d = w := fun d hd => by
    rcases hNx d hd with h | h | h <;> tauto
  obtain ⟨p1, hp1, hp1rm, h2⟩ := deg2_pick hdeg (fun q => q = v ∨ q = x)
    ⟨w, ⟨x, hxw.symm⟩, fun h => h.elim hwv hwx⟩
  have hp1v : p1 ≠ v := fun h => hp1rm (Or.inl h)
  have hp1x : p1 ≠ x := fun h => hp1rm (Or.inr h)
  have hnl1 : ¬ Low G p1 := fun h => hp1v (huniq p1 hp1 h)
  by_cases h1x : G.Adj p1 x
  · by_cases h1v : G.Adj p1 v
    · have hp1y : y = p1 := by
        rcases hNv p1 h1v.symm with h | h
        · exact absurd h hp1x
        · exact h.symm
      subst hp1y
      have hex : ∃ a, G.Adj y a ∧ a ≠ v ∧ a ≠ x := by
        obtain ⟨c1, c2, c3, g1, g2, g3, m1, m2, m3⟩ := not_low hnl1
        by_contra hcon
        push Not at hcon
        have e1 := hcon c1 g1
        have e2 := hcon c2 g2
        have e3 := hcon c3 g3
        by_cases k1 : c1 = v
        · have k2 : c2 = x := e2 (fun h => m1 (k1.trans h.symm))
          have k3 : c3 = x := e3 (fun h => m2 (k1.trans h.symm))
          exact m3 (k2.trans k3.symm)
        · by_cases k2 : c2 = v
          · exact m2 ((e1 k1).trans (e3 (fun h => m3 (k2.trans h.symm))).symm)
          · exact m1 ((e1 k1).trans (e2 k2).symm)
      obtain ⟨a, hya, hav, hax⟩ := hex
      have hcases : ∃ z', G.Adj x z' ∧ z' ≠ v ∧ z' ≠ y ∧
          (∀ d, G.Adj x d → d = v ∨ d = y ∨ d = z') ∧ (del G x).Reachable v z' := by
        rcases hNx y h1x.symm with h | h | h
        · exact absurd h hyv
        · subst h
          exact ⟨z, hxz, hzv, hwz.symm, hNx, hrz⟩
        · subst h
          exact ⟨w, hxw, hwv, hwz, hNx', hrw⟩
      obtain ⟨z', hxz', hz'v, hz'y, hNx2, hrz'⟩ := hcases
      by_cases h4 : ∃ b, G.Adj y b ∧ b ≠ v ∧ b ≠ x ∧ b ≠ a
      · obtain ⟨b, hyb, hbv, hbx, hba⟩ := h4
        have hNy : ∀ d, G.Adj y d → d = x ∨ d = v ∨ d = a ∨ d = b := by
          intro d hd
          by_cases hdv : d = v
          · exact Or.inr (Or.inl hdv)
          · by_cases hdx : d = x
            · exact Or.inl hdx
            · rcases h2 a b d (fun h => h.elim hav hax) (fun h => h.elim hbv hbx)
                (fun h => h.elim hdv hdx) hya hyb hd with h | h | h
              · exact absurd h hba.symm
              · exact Or.inr (Or.inr (Or.inl h.symm))
              · exact Or.inr (Or.inr (Or.inr h.symm))
        exact case22' hIH hdeg hnt hn hvx hvy hNv h1x.symm hxz' hNx2 hz'v hz'y hrz' hya hyb
          hba.symm hav hax hbv hbx hNy
      · push Not at h4
        have hNy : ∀ d, G.Adj y d → d = x ∨ d = v ∨ d = a := by
          intro d hd
          by_cases hdv : d = v
          · exact Or.inr (Or.inl hdv)
          · by_cases hdx : d = x
            · exact Or.inl hdx
            · exact Or.inr (Or.inr (h4 d hd hdv hdx))
        have hvy' : (del G x).Adj v y := ⟨hvy, hvx.ne, hxy.symm⟩
        exact case1' hIH hdeg hnt hn hvx hNv hxz' h1x.symm
          (fun d hd => by rcases hNx2 d hd with h | h | h <;> tauto) hz'v hyv hz'y
          hvy'.reachable hvy.symm hya hav.symm hvx.ne hax hNy
    · obtain ⟨a, b, -, -, hpa, hpb, hab, hra, hrb, hNp⟩ :=
        deg3_of (e := x) (fun q => q = v ∨ q = x) hnl1 h2 (fun d hd hrm => by
          rcases hrm with h | h
          · exact absurd (h ▸ hd) h1v
          · exact h)
      have hax : a ≠ x := fun h => hra (Or.inr h)
      have hbx : b ≠ x := fun h => hrb (Or.inr h)
      rcases hNx p1 h1x.symm with h | h | h
      · exact absurd h hp1v
      · subst h
        exact case1' hIH hdeg hnt hn hvx hNv hxz hxw hNx' hzv hwv hwz.symm hrw hpa hpb hab hax
          hbx hNp
      · subst h
        exact case1' hIH hdeg hnt hn hvx hNv hxw hxz hNx hwv hzv hwz hrz hpa hpb hab hax hbx hNp
  · obtain ⟨a, b, -, h1v, hya, hyb, hab, hra, hrb, hNy⟩ :=
      deg3_of (e := v) (fun q => q = v ∨ q = x) hnl1 h2 (fun d hd hrm => by
        rcases hrm with h | h
        · exact h
        · exact absurd (h ▸ hd) h1x)
    have hp1y : y = p1 := by
      rcases hNv p1 h1v.symm with h | h
      · exact absurd h hp1x
      · exact h.symm
    subst hp1y
    have hav : a ≠ v := fun h => hra (Or.inl h)
    have hax : a ≠ x := fun h => hra (Or.inr h)
    have hbv : b ≠ v := fun h => hrb (Or.inl h)
    have hbx : b ≠ x := fun h => hrb (Or.inr h)
    have hwy : w ≠ y := fun h => h1x (h ▸ hxw.symm)
    have hzy : z ≠ y := fun h => h1x (h ▸ hxz.symm)
    have hNy' : ∀ d, G.Adj y d → d = v ∨ d = b ∨ d = a := fun d hd => by
      rcases hNy d hd with h | h | h <;> tauto
    rcases reach_nbrs hIH hdeg hn huniq hvy hvx (fun d hd => (hNv d hd).symm) hxy.symm hr.symm
      hya hyb hNy hav hbv with h | ⟨hra', hrb'⟩
    · exact h
    obtain ⟨p2, hp2, hp2rm, h3⟩ := deg2_pick hdeg (fun q => q = v ∨ q = x ∨ q = y)
      ⟨w, ⟨x, hxw.symm⟩, fun h => h.elim hwv (fun h => h.elim hwx hwy)⟩
    have hp2v : p2 ≠ v := fun h => hp2rm (Or.inl h)
    have hp2x : p2 ≠ x := fun h => hp2rm (Or.inr (Or.inl h))
    have hp2y : p2 ≠ y := fun h => hp2rm (Or.inr (Or.inr h))
    have hnl2 : ¬ Low G p2 := fun h => hp2v (huniq p2 hp2 h)
    have h2v : ¬ G.Adj p2 v := fun h => (hNv p2 h.symm).elim hp2x hp2y
    by_cases g2x : G.Adj p2 x
    · have hp2wz : p2 = w ∨ p2 = z := by
        rcases hNx p2 g2x.symm with h | h | h
        · exact absurd h hp2v
        · exact Or.inl h
        · exact Or.inr h
      by_cases g2y : G.Adj p2 y
      · have hp2ab : p2 = a ∨ p2 = b := by
          rcases hNy p2 g2y.symm with h | h | h
          · exact absurd h hp2v
          · exact Or.inl h
          · exact Or.inr h
        exact case21' hIH hdeg hnt hn hvx hvy hNv hxw hxz hNx hya hyb hNy hxy hwv hzv hwz hwy
          hzy hav hbv hab hax hbx hp2wz hp2ab
      · obtain ⟨a', b', -, -, hpa, hpb, hab', hra2, hrb2, hNp⟩ :=
          deg3_of (e := x) (fun q => q = v ∨ q = x ∨ q = y) hnl2 h3 (fun d hd hrm => by
            rcases hrm with h | h | h
            · exact absurd (h ▸ hd) h2v
            · exact h
            · exact absurd (h ▸ hd) g2y)
        have hax' : a' ≠ x := fun h => hra2 (Or.inr (Or.inl h))
        have hbx' : b' ≠ x := fun h => hrb2 (Or.inr (Or.inl h))
        rcases hp2wz with h | h
        · subst h
          exact case1' hIH hdeg hnt hn hvx hNv hxz hxw hNx' hzv hwv hwz.symm hrw hpa hpb hab'
            hax' hbx' hNp
        · subst h
          exact case1' hIH hdeg hnt hn hvx hNv hxw hxz hNx hwv hzv hwz hrz hpa hpb hab' hax'
            hbx' hNp
    · by_cases g2y : G.Adj p2 y
      · have hp2ab : p2 = a ∨ p2 = b := by
          rcases hNy p2 g2y.symm with h | h | h
          · exact absurd h hp2v
          · exact Or.inl h
          · exact Or.inr h
        obtain ⟨a', b', -, -, hpa, hpb, hab', hra2, hrb2, hNp⟩ :=
          deg3_of (e := y) (fun q => q = v ∨ q = x ∨ q = y) hnl2 h3 (fun d hd hrm => by
            rcases hrm with h | h | h
            · exact absurd (h ▸ hd) h2v
            · exact absurd (h ▸ hd) g2x
            · exact h)
        have hay' : a' ≠ y := fun h => hra2 (Or.inr (Or.inr h))
        have hby' : b' ≠ y := fun h => hrb2 (Or.inr (Or.inr h))
        rcases hp2ab with h | h
        · subst h
          exact case1' hIH hdeg hnt hn hvy (fun d hd => (hNv d hd).symm) hyb hya hNy' hbv hav
            hab.symm hra' hpa hpb hab' hay' hby' hNp
        · subst h
          exact case1' hIH hdeg hnt hn hvy (fun d hd => (hNv d hd).symm) hya hyb hNy hav hbv
            hab hrb' hpa hpb hab' hay' hby' hNp
      · exfalso
        obtain ⟨c1, c2, c3, g1, g2, g3, m1, m2, m3⟩ := not_low hnl2
        have hnr : ∀ c, G.Adj p2 c → ¬ (c = v ∨ c = x ∨ c = y) := by
          rintro c hc (h | h | h)
          · exact h2v (h ▸ hc)
          · exact g2x (h ▸ hc)
          · exact g2y (h ▸ hc)
        rcases h3 c1 c2 c3 (hnr c1 g1) (hnr c2 g2) (hnr c3 g3) g1 g2 g3 with h | h | h
        · exact m1 h
        · exact m2 h
        · exact m3 h

/-- A connected graph with exactly one low vertex. -/
theorem unique_low [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) {v x : V}
    (huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v) (hlv : Low G v) (hvx : G.Adj v x) :
    ∃ k, 2 * k ≤ n ∧ Dec G k := by
  rcases low_cases hlv hvx with hNv | ⟨y, hvy, hyx, hNv⟩
  · exact pend hIH hdeg hnt hn huniq hvx hNv
  · by_cases hr : (del G v).Reachable x y
    · have hxv : x ≠ v := hvx.ne.symm
      obtain ⟨p, hp, hpv, h2⟩ := deg2_pick hdeg (fun q => q = v) ⟨x, ⟨v, hvx.symm⟩, hxv⟩
      have hnl : ¬ Low G p := fun h => hpv (huniq p hp h)
      obtain ⟨w, z, -, hpv', hpw, hpz, hwz, hwv, hzv, hNp⟩ :=
        deg3_of (e := v) (fun q => q = v) hnl h2 (fun d _ h => h)
      rcases hNv p hpv'.symm with h | h
      · subst h
        exact deg2_core hIH hdeg hnt hn huniq hvx hvy hNv hyx.symm hr hpw hpz hNp hwv hzv hwz
      · subst h
        exact deg2_core hIH hdeg hnt hn huniq hvy hvx (fun d hd => (hNv d hd).symm) hyx hr.symm
          hpw hpz hNp hwv hzv hwz
    · exact deg2_cut hIH hdeg hn huniq hvx hvy hNv hr

/-- The induction step. -/
theorem step [Finite V] {n : ℕ} (hIH : IH V n) {G : SimpleGraph V} (hdeg : Deg2 G)
    (hnt : NoTri G) (hn : nz G ≤ n) : ∃ k, 2 * k ≤ n ∧ Dec G k := by
  by_cases h0 : ∀ a b, ¬ G.Adj a b
  · exact ⟨0, by omega, Dec.zero h0⟩
  push Not at h0
  obtain ⟨a0, b0, hab0⟩ := h0
  by_cases hconn : ∀ a b, (∃ c, G.Adj a c) → (∃ c, G.Adj b c) → G.Reachable a b
  · obtain ⟨v, hvS, hv3⟩ := hdeg {p | ∃ c, G.Adj p c} ⟨a0, b0, hab0⟩
    have hlv : Low G v := fun a b c h1 h2 h3 =>
      hv3 a b c ⟨v, h1.symm⟩ ⟨v, h2.symm⟩ ⟨v, h3.symm⟩ h1 h2 h3
    by_cases hadj : ∃ a b, G.Adj a b ∧ Low G a ∧ Low G b
    · obtain ⟨a, b, hab, hla, hlb⟩ := hadj
      exact claim1 hIH hdeg hnt hn hab.ne hla hlb hab.reachable (Or.inl hab)
    · have hadj' : ∀ a b, G.Adj a b → Low G a → ¬ Low G b := fun a b h1 h2 h3 =>
        hadj ⟨a, b, h1, h2, h3⟩
      by_cases h2 : ∃ u, (∃ c, G.Adj u c) ∧ Low G u ∧ u ≠ v
      · obtain ⟨u, hu, hlu, huv⟩ := h2
        exact claim1 hIH hdeg hnt hn huv hlu hlv (hconn u v hu hvS) (Or.inr hadj')
      · have huniq : ∀ u, (∃ c, G.Adj u c) → Low G u → u = v := fun u h1 h3 => by
          by_contra hne
          exact h2 ⟨u, h1, h3, hne⟩
        obtain ⟨x, hvx⟩ := hvS
        exact unique_low hIH hdeg hnt hn huniq hlv hvx
  · push Not at hconn
    obtain ⟨a, b, ⟨a', ha⟩, ⟨b', hb⟩, hab⟩ := hconn
    exact case_split hIH hdeg hnt hn ha hb hab

/-- Every 2-degenerate graph without triangle components decomposes into at most half as
many paths as it has non-isolated vertices. -/
theorem main_thm [Finite V] {G : SimpleGraph V} (hd : Deg2 G) (hnt : NoTri G) :
    ∃ k, 2 * k ≤ nz G ∧ Dec G k := by
  have key : ∀ n, IH V n := by
    intro n
    induction n with
    | zero =>
      intro H _ _ h
      omega
    | succ n ih =>
      intro H hdH hntH hlt
      exact step (n := nz H) (fun H' h1 h2 h3 => ih H' h1 h2 (by omega)) hdH hntH le_rfl
  exact key (nz G + 1) G hd hnt (by omega)

theorem walk_of_chain {G : SimpleGraph V} : ∀ (l : List V) (a : V), List.IsChain G.Adj (a :: l) →
    ∃ (b : V) (p : G.Walk a b), p.support = a :: l
  | [], a, _ => ⟨a, .nil, rfl⟩
  | b :: l, a, h => by
    have h' := List.isChain_cons_cons.mp h
    obtain ⟨c, p, hp⟩ := walk_of_chain l b h'.2
    exact ⟨c, .cons h'.1 p, by simp [hp]⟩

theorem edges_eq_E {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : p.edges = E p.support := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.support_cons, ih,
      ← SimpleGraph.Walk.cons_tail_support p, E_cons_cons]

theorem chain_of_E {G : SimpleGraph V} : ∀ (l : List V), (∀ x y, s(x, y) ∈ E l → G.Adj x y) →
    List.IsChain G.Adj l
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: l, h => List.isChain_cons_cons.mpr ⟨h a b (by simp),
      chain_of_E (b :: l) (fun x y hxy => h x y (by simp [hxy]))⟩

theorem flatMap_idx {α β : Type} (f : α → List β) : ∀ (L : List α), (L.flatMap f).Nodup →
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length) (e : β), e ∈ f L[i] → e ∈ f L[j] → i = j
  | [], _, i, _, hi, _, _, _, _ => by simp at hi
  | l :: L, h, i, j, hi, hj, e, h1, h2 => by
    rw [List.flatMap_cons, List.nodup_append] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        exact h.2.2 e h1 e (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, h2⟩) rfl
    | succ i =>
      cases j with
      | zero =>
        exfalso
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        exact h.2.2 e h2 e (List.mem_flatMap.mpr ⟨_, List.getElem_mem _, h1⟩) rfl
      | succ j =>
        simp only [List.getElem_cons_succ] at h1 h2
        have := flatMap_idx f L h.2.1 i j (by simpa using hi) (by simpa using hj) e h1 h2
        omega

open OMA.S_opg_decomposing_a_connected_graph_into_paths in
theorem Dec.toHPD {G : SimpleGraph V} {k : ℕ} (h : Dec G k) :
    ∃ m, m ≤ k ∧ HasPathDecomposition G m := by
  obtain ⟨L, hL, hnd, hno, hiff⟩ := h
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v0⟩⟩
  · exact ⟨0, Nat.zero_le _, fun i => i.elim0, fun i => i.elim0,
      fun e _ => e.ind (fun a _ => isEmptyElim a)⟩
  · have key : ∀ i : Fin L.length, ∃ w : Σ u v : V, G.Walk u v,
        w.2.2.IsPath ∧ w.2.2.edges = E L[i] := by
      intro i
      have hmem : L[i] ∈ L := List.getElem_mem _
      have hadj : ∀ x y, s(x, y) ∈ E L[i] → G.Adj x y := fun x y hxy =>
        (hiff x y).mp (List.mem_flatMap.mpr ⟨_, hmem, hxy⟩)
      have hch := chain_of_E L[i] hadj
      have hn := hnd _ hmem
      cases hl : L[i] with
      | nil => exact ⟨⟨v0, v0, .nil⟩, SimpleGraph.Walk.IsPath.nil, by simp⟩
      | cons a t =>
        rw [hl] at hch hn
        obtain ⟨b, p, hp⟩ := walk_of_chain t a hch
        refine ⟨⟨a, b, p⟩, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isPath_def, hp]
          exact hn
        · rw [edges_eq_E, hp]
    choose P hP using key
    refine ⟨L.length, hL, P, fun i => (hP i).1, ?_⟩
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨l, hl, hxy⟩ := List.mem_flatMap.mp ((hiff x y).mpr he)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      refine ⟨⟨i, hi⟩, ?_, ?_⟩
      · show s(x, y) ∈ (P ⟨i, hi⟩).2.2.edges
        rw [(hP ⟨i, hi⟩).2]
        exact hxy
      · intro j hj
        have hj' : s(x, y) ∈ E L[j] := by
          rw [← (hP j).2]
          exact hj
        exact Fin.ext (flatMap_idx E L hno j i j.2 hi _ hj' hxy)

end OMA.Gallai

open OMA.Gallai in
theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R1.H1 := by
  intro V _ G hc hdeg
  have hd : Deg2 G := fun S hS => by
    obtain ⟨v, hv, hcard⟩ := hdeg S hS
    refine ⟨v, hv, fun a b c ha hb hc h1 h2 h3 => ?_⟩
    by_contra hne
    push Not at hne
    have : 2 < (S ∩ G.neighborSet v).ncard :=
      (Set.two_lt_ncard_iff (Set.toFinite _)).mpr
        ⟨a, b, c, ⟨ha, h1⟩, ⟨hb, h2⟩, ⟨hc, h3⟩, hne.1, hne.2.1, hne.2.2⟩
    omega
  by_cases hnt : NoTri G
  · obtain ⟨k, hk, hdec⟩ := main_thm hd hnt
    obtain ⟨m, hm, hP⟩ := hdec.toHPD
    refine ⟨m, ?_, hP⟩
    have h1 : nz G ≤ Fintype.card V := by
      unfold nz
      have := Set.ncard_le_ncard (Set.subset_univ G.support) (Set.toFinite _)
      rwa [Set.ncard_univ, Nat.card_eq_fintype_card] at this
    omega
  · unfold NoTri at hnt
    push Not at hnt
    obtain ⟨x, y, z, hT⟩ := hnt
    have hxy := hT.1.ne
    have hyz := hT.2.1.ne
    have hzx := hT.2.2.1.ne
    have hall : ∀ a b, G.Adj a b → TriE x y z a b := by
      intro a b hab
      have ha : a ∈ ({p | p = x ∨ p = y ∨ p = z} : Set V) := by
        refine reach_closed (S := {p | p = x ∨ p = y ∨ p = z}) ?_ (hc.preconnected x a)
          (Or.inl rfl)
        intro p q hp hpq
        obtain ⟨-, -, -, -, -, -, -, hq⟩ := hT.two hp
        exact (hq q hpq).2.2
      obtain ⟨-, -, -, -, -, -, -, hq⟩ := hT.two ha
      exact hq b hab
    have hdec : Dec G 2 := by
      refine ⟨[[x, y, z], [z, x]], by simp, ?_, ?_, ?_⟩
      · intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · simp [hxy, hyz, hzx.symm]
        · simp [hzx]
      · have := tri_nodup hxy hyz hzx
        simpa using this
      · intro a b
        have := triE_iff hxy hyz hzx a b
        constructor
        · intro h
          exact hT.triE (this.mp (by simpa using h))
        · intro h
          have := this.mpr (hall a b h)
          simpa using this
    obtain ⟨m, hm, hP⟩ := hdec.toHPD
    refine ⟨m, ?_, hP⟩
    have : 2 < Fintype.card V := Fintype.two_lt_card_iff.mpr ⟨x, y, z, hxy, hzx.symm, hyz⟩
    omega
