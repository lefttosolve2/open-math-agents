import OMAStatements.S_mo_415193
import Mathlib

/-!
# mo-415193: complements of trees

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/415193
Cross-post: https://math.stackexchange.com/questions/4370420

Credits. The maximality characterization (complements of trees are exactly the maximal
graphs with no spanning biclique) is due to Dániel Garamvölgyi, in his answer to the
Math.StackExchange cross-post 4370420. The chordality criterion is recorded in
F. Bonomo, G. Durán, L. N. Grippo and M. D. Safe, "Partial characterizations of
coordinated graphs: line graphs and complements of forests". The statement was
formalized by @romechenko.

Proof sketch. Write `T = Gᶜ`.
* `G` has no spanning biclique iff `T` is preconnected (a cut with all cross pairs adjacent
  in `G` is a cut with no `T`-edge across it). In a forest every edge is a bridge, so a
  forest is minimal among the graphs connecting its vertices; conversely a minimal
  connected graph has only bridges. This is the first part.
* In a tree, a walk between adjacent vertices uses the edge joining them. Hence, for a root
  `r`, adjacent vertices have levels `dist r ·` differing by exactly one, and a vertex has
  at most one neighbour on the level below. The parity of the level is the two-colouring
  whose classes are cliques of `G`.
* Chordality: an induced `C₄` of `G` is an induced `2K₂` of `T`, and for the pair of its
  vertices at greatest distance the level facts give distance at least four; an induced
  longer cycle of `G` yields a five-cycle in `T`. Conversely two vertices at distance at
  least four, with their neighbours towards each other, span an induced `C₄` of `G`.
* `G` is disconnected iff `T` contains a spanning complete bipartite graph, which in a tree
  forces a star.
* A tree with no vertex of degree three is a path: a longest path covers all vertices, and
  the image of the path graph is a connected subgraph of `T`, hence all of `T`.
* Deleting the leaves of a tree leaves a forest that is still preconnected, so it is a path
  iff no vertex keeps three neighbours, and such a vertex is the centre of a spider; the
  level function shows that the legs are disjoint, and an injective homomorphism from a
  connected graph into a forest is an induced embedding.
-/

open OMA.S_mo_415193 SimpleGraph

namespace OMA.P415193

variable {V : Type*}

/-- In an acyclic graph every walk between adjacent vertices uses the edge joining them. -/
theorem mem_edges_of_adj {T : SimpleGraph V} (hT : T.IsAcyclic) {u w : V} (h : T.Adj u w)
    (p : T.Walk u w) : s(u, w) ∈ p.edges :=
  isBridge_iff_forall_walk_mem_edges.mp (isAcyclic_iff_forall_adj_isBridge.mp hT h) p

/-- A forest is minimal among the graphs connecting its vertex set. -/
theorem eq_of_le_preconnected {T H : SimpleGraph V} (hT : T.IsAcyclic) (hle : H ≤ T)
    (hH : H.Preconnected) : H = T := by
  refine le_antisymm hle fun u w h => ?_
  obtain ⟨q⟩ := hH u w
  have := mem_edges_of_adj hT h (q.mapLe hle)
  rw [Walk.edges_mapLe_eq_edges] at this
  exact q.adj_of_mem_edges this

theorem nsb_iff {G : SimpleGraph V} : NoSpanningBiclique G ↔ Gᶜ.Preconnected := by
  constructor
  · intro h u v
    by_contra huv
    obtain ⟨a, ha, b, hb, hab⟩ := h {x | Gᶜ.Reachable u x} ⟨u, Reachable.refl u⟩ ⟨v, huv⟩
    apply hb
    have hne : a ≠ b := by rintro rfl; exact hb ha
    exact (ha : Gᶜ.Reachable u a).trans (Adj.reachable ((compl_adj _ _ _).mpr ⟨hne, hab⟩))
  · rintro h S ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p⟩ := h u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart S hu hv
    exact ⟨d.fst, hd1, d.snd, hd2, ((compl_adj _ _ _).mp d.adj).2⟩

theorem reach_del {T : SimpleGraph V} {u w : V}
    (hr : (T.deleteEdges {s(u, w)}).Reachable u w) :
    ∀ {x y : V}, T.Walk x y → (T.deleteEdges {s(u, w)}).Reachable x y := by
  intro x y p
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab p ih =>
    refine Reachable.trans ?_ ih
    by_cases he : s(a, b) = s(u, w)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr
      · exact hr.symm
    · exact Adj.reachable (by rw [deleteEdges_adj]; exact ⟨hab, he⟩)

theorem part1 (G : SimpleGraph V) [Nonempty V] :
    Gᶜ.IsTree ↔ NoSpanningBiclique G ∧
      ∀ H : SimpleGraph V, G ≤ H → NoSpanningBiclique H → G = H := by
  constructor
  · intro hT
    refine ⟨nsb_iff.mpr hT.connected.preconnected, fun H hle hH => ?_⟩
    have := eq_of_le_preconnected hT.isAcyclic (compl_le_compl hle) (nsb_iff.mp hH)
    exact (compl_injective this).symm
  · rintro ⟨h1, h2⟩
    have hc : Gᶜ.Preconnected := nsb_iff.mp h1
    refine ⟨(connected_iff _).mpr ⟨hc, inferInstance⟩, ?_⟩
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro u w huw
    rw [isBridge_iff]
    intro hr
    have hle : Gᶜ.deleteEdges {s(u, w)} ≤ Gᶜ := deleteEdges_le _
    have hpre : (Gᶜ.deleteEdges {s(u, w)}).Preconnected := fun x y => by
      obtain ⟨p⟩ := hc x y
      exact reach_del hr p
    have h3 : G = (Gᶜ.deleteEdges {s(u, w)})ᶜ :=
      h2 _ (by simpa using compl_le_compl hle) (nsb_iff.mpr (by rwa [compl_compl]))
    have h4 : Gᶜ = Gᶜ.deleteEdges {s(u, w)} := by
      conv_lhs => rw [h3, compl_compl]
    have h5 : (Gᶜ.deleteEdges {s(u, w)}).Adj u w := h4 ▸ huw
    rw [deleteEdges_adj] at h5
    exact h5.2 rfl

/-! ### Levels in a tree -/

theorem dist_lt_of_mem_support {T : SimpleGraph V} {r x z : V} (p : T.Walk r x)
    (hp : p.length = T.dist r x) (hz : z ∈ p.support) (hzx : z ≠ x) :
    T.dist r z < T.dist r x := by
  classical
  calc T.dist r z ≤ (p.takeUntil z hz).length := dist_le _
    _ < p.length := Walk.length_takeUntil_lt_length hz hzx
    _ = _ := hp

theorem key {T : SimpleGraph V} (ha : T.IsAcyclic) {r x y : V} (h : T.Adj x y)
    (p : T.Walk r x) (q : T.Walk r y) : y ∈ p.support ∨ x ∈ q.support := by
  have := mem_edges_of_adj ha h (p.reverse.append q)
  rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at this
  rcases this with h1 | h1
  · exact Or.inl (p.snd_mem_support_of_mem_edges h1)
  · exact Or.inr (q.fst_mem_support_of_mem_edges h1)

theorem lv_ne {T : SimpleGraph V} (hT : T.IsTree) (r : V) {x y : V} (h : T.Adj x y) :
    T.dist r x ≠ T.dist r y := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r x
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r y
  intro e
  rcases key hT.isAcyclic h p q with h1 | h1
  · have := dist_lt_of_mem_support p hp h1 h.ne'
    omega
  · have := dist_lt_of_mem_support q hq h1 h.ne
    omega

theorem lv_adj {T : SimpleGraph V} (hT : T.IsTree) (r : V) {x y : V} (h : T.Adj x y) :
    T.dist r x = T.dist r y + 1 ∨ T.dist r y = T.dist r x + 1 := by
  have h1 := hT.connected.dist_triangle (u := r) (v := x) (w := y)
  have h2 := hT.connected.dist_triangle (u := r) (v := y) (w := x)
  rw [dist_eq_one_iff_adj.mpr h] at h1
  rw [dist_eq_one_iff_adj.mpr h.symm] at h2
  have := lv_ne hT r h
  omega

theorem parent_unique {T : SimpleGraph V} (hT : T.IsTree) (r : V) {x y z : V}
    (hy : T.Adj x y) (hz : T.Adj x z) (ly : T.dist r y + 1 = T.dist r x)
    (lz : T.dist r z + 1 = T.dist r x) : y = z := by
  by_contra hne
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r y
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r z
  rcases key hT.isAcyclic hz (p.concat hy.symm) q with h1 | h1
  · simp only [Walk.support_concat, List.mem_append,
      List.mem_singleton] at h1
    rcases h1 with h1 | h1
    · have := dist_lt_of_mem_support p hp h1 (Ne.symm hne)
      omega
    · exact hz.ne' h1
  · have := dist_lt_of_mem_support q hq h1 hz.ne
    omega

theorem exists_parent {T : SimpleGraph V} (hc : T.Connected) (r : V) {x : V} (hx : x ≠ r) :
    ∃ y, T.Adj x y ∧ T.dist r y + 1 = T.dist r x := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x r
  cases p with
  | nil => exact absurd rfl hx
  | @cons _ y _ h q =>
    refine ⟨y, h, ?_⟩
    have h1 : T.dist y r ≤ q.length := dist_le q
    have h2 : T.dist x r ≤ T.dist x y + T.dist y r := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr h] at h2
    rw [Walk.length_cons] at hp
    rw [T.dist_comm (u := r) (v := y), T.dist_comm (u := r) (v := x)]
    omega


/-! ### Short cycles -/

theorem noC3 {T : SimpleGraph V} (ha : T.IsAcyclic) {a b c : V} (h1 : T.Adj a b)
    (h2 : T.Adj b c) (h3 : T.Adj a c) : False := by
  have := mem_edges_of_adj ha h3 (Walk.cons h1 (Walk.cons h2 Walk.nil))
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.mem_nil_iff, or_false,
    Sym2.eq_iff] at this
  have := h1.ne; have := h2.ne; have := h3.ne
  grind

theorem noC4 {T : SimpleGraph V} (ha : T.IsAcyclic) {a b c d : V} (h1 : T.Adj a b)
    (h2 : T.Adj b c) (h3 : T.Adj c d) (h4 : T.Adj a d) (ac : a ≠ c) (_bd : b ≠ d) : False := by
  have := mem_edges_of_adj ha h4 (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.mem_nil_iff, or_false,
    Sym2.eq_iff] at this
  have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne
  grind

theorem noC5 {T : SimpleGraph V} (ha : T.IsAcyclic) {a b c d e : V} (h1 : T.Adj a b)
    (h2 : T.Adj b c) (h3 : T.Adj c d) (h4 : T.Adj d e) (h5 : T.Adj a e) (ac : a ≠ c)
    (ad : a ≠ d) (_bd : b ≠ d) (be : b ≠ e) (ce : c ≠ e) : False := by
  have := mem_edges_of_adj ha h5
    (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 Walk.nil))))
  simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.mem_nil_iff, or_false,
    Sym2.eq_iff] at this
  have := h1.ne; have := h2.ne; have := h3.ne; have := h4.ne; have := h5.ne
  grind

/-! ### Cliques, connectivity, chordality -/

theorem partA {G : SimpleGraph V} (hT : Gᶜ.IsTree) :
    ∃ c : V → Bool, ∀ u v, u ≠ v → c u = c v → G.Adj u v := by
  obtain ⟨r⟩ := hT.connected.nonempty
  refine ⟨fun x => decide (Even (Gᶜ.dist r x)), fun u v huv hc => ?_⟩
  by_contra hG
  have hadj : Gᶜ.Adj u v := (compl_adj _ _ _).mpr ⟨huv, hG⟩
  have := lv_adj hT r hadj
  simp only [decide_eq_decide] at hc
  rcases this with h | h <;> rw [h] at hc <;> simp only [Nat.even_add_one] at hc <;> tauto

theorem partC {G : SimpleGraph V} [Nontrivial V] (hT : Gᶜ.IsTree) :
    ¬ G.Connected ↔
      ∃ v, (∀ w, ¬ G.Adj v w) ∧ ∀ u w, u ≠ v → w ≠ v → u ≠ w → G.Adj u w := by
  have ha := hT.isAcyclic
  constructor
  · intro hG
    have hpre : ¬ G.Preconnected := fun h =>
      hG ((connected_iff _).mpr ⟨h, hT.connected.nonempty⟩)
    simp only [Preconnected, not_forall] at hpre
    obtain ⟨u, w, huw⟩ := hpre
    have cross : ∀ x y, G.Reachable u x → ¬ G.Reachable u y → Gᶜ.Adj x y := fun x y hx hy =>
      (compl_adj _ _ _).mpr ⟨by rintro rfl; exact hy hx, fun h => hy (hx.trans h.reachable)⟩
    by_cases h1 : ∃ x, G.Reachable u x ∧ x ≠ u
    · by_cases h2 : ∃ y, ¬ G.Reachable u y ∧ y ≠ w
      · obtain ⟨x, hx, hxu⟩ := h1
        obtain ⟨y, hy, hyw⟩ := h2
        exact (noC4 ha (cross u w (Reachable.refl u) huw) (cross x w hx huw).symm
          (cross x y hx hy) (cross u y (Reachable.refl u) hy) (Ne.symm hxu) (Ne.symm hyw)).elim
      · push Not at h2
        refine ⟨w, fun z hz => ?_, fun a b haw hbw hab => ?_⟩
        · by_cases hzr : G.Reachable u z
          · exact huw (hzr.trans hz.symm.reachable)
          · exact hz.ne (h2 z hzr).symm
        · have hra : G.Reachable u a := by
            by_contra h
            exact haw (h2 a h)
          have hrb : G.Reachable u b := by
            by_contra h
            exact hbw (h2 b h)
          by_contra hG'
          exact noC3 ha (cross a w hra huw) (cross b w hrb huw).symm
            ((compl_adj _ _ _).mpr ⟨hab, hG'⟩)
    · push Not at h1
      refine ⟨u, fun z hz => hz.ne (h1 z hz.reachable).symm, fun a b hau hbu hab => ?_⟩
      have hra : ¬ G.Reachable u a := fun h => hau (h1 a h)
      have hrb : ¬ G.Reachable u b := fun h => hbu (h1 b h)
      by_contra hG'
      exact noC3 ha (cross u a (Reachable.refl u) hra).symm (cross u b (Reachable.refl u) hrb)
        ((compl_adj _ _ _).mpr ⟨hab, hG'⟩)
  · rintro ⟨v, hv, -⟩ hG
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hG.preconnected v w
    cases p with
    | nil => exact hw rfl
    | cons h _ => exact hv _ h

theorem far_pair {T : SimpleGraph V} (hT : T.IsTree) {a b c d : V} (hac : T.Adj a c)
    (hbd : T.Adj b d) (nab : ¬ T.Adj a b) (nad : ¬ T.Adj a d) (ncd : ¬ T.Adj c d)
    (ead : a ≠ d) (m1 : T.dist a d ≤ T.dist c d) (m2 : T.dist c b ≤ T.dist c d) :
    4 ≤ T.dist c d := by
  have hc := hT.connected
  have r1 := lv_adj hT d hac
  have r2 := lv_adj hT c hbd
  have c1 : T.dist d a = T.dist a d := dist_comm
  have c2 : T.dist d c = T.dist c d := dist_comm
  have p1 : T.dist a d ≠ 0 := fun h => ead (hc.dist_eq_zero_iff.mp h)
  have p2 : T.dist a d ≠ 1 := fun h => nad (dist_eq_one_iff_adj.mp h)
  by_contra hlt
  obtain ⟨p, hap, hp⟩ := exists_parent hc d ead
  have hpd : T.Adj p d := by
    have : T.dist d p = 1 := by omega
    exact (dist_eq_one_iff_adj.mp this).symm
  have hpc : p ≠ c := by
    rintro rfl
    exact ncd hpd
  have la : T.dist c a = 1 := dist_eq_one_iff_adj.mpr hac.symm
  have lp := lv_adj hT c hap
  have lp0 : T.dist c p ≠ 0 := fun h => hpc (hc.dist_eq_zero_iff.mp h).symm
  have := parent_unique hT c hbd.symm hpd.symm (by omega) (by omega)
  subst this
  exact nab hap

theorem partB {G : SimpleGraph V} [Finite V] (hT : Gᶜ.IsTree) : Chordal G ↔ Gᶜ.diam ≤ 3 := by
  have hc := hT.connected
  have := hc.nonempty
  have htop : Gᶜ.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hc
  have gadj : ∀ {x y}, x ≠ y → ¬ Gᶜ.Adj x y → G.Adj x y := fun hxy h => by
    by_contra hG
    exact h ((compl_adj _ _ _).mpr ⟨hxy, hG⟩)
  have tadj : ∀ {x y}, x ≠ y → ¬ G.Adj x y → Gᶜ.Adj x y := fun hxy h =>
    (compl_adj _ _ _).mpr ⟨hxy, h⟩
  have ngadj : ∀ {x y}, Gᶜ.Adj x y → ¬ G.Adj x y := fun h => ((compl_adj _ _ _).mp h).2
  constructor
  · intro hch
    by_contra hd
    obtain ⟨u, w, huw⟩ := exists_dist_eq_diam (G := Gᶜ)
    have hD : 4 ≤ Gᶜ.dist u w := by omega
    have huw' : u ≠ w := by
      rintro rfl
      simp at hD
    obtain ⟨p3, h3w, h3⟩ := exists_parent hc u (Ne.symm huw')
    obtain ⟨p1, h1u, h1⟩ := exists_parent hc w huw'
    have cm : Gᶜ.dist w u = Gᶜ.dist u w := dist_comm
    have cm1 : Gᶜ.dist w p1 = Gᶜ.dist p1 w := dist_comm
    have n_uw : ¬ Gᶜ.Adj u w := fun h => by
      rw [dist_eq_one_iff_adj.mpr h] at hD
      omega
    have n_up3 : ¬ Gᶜ.Adj u p3 := fun h => by
      rw [dist_eq_one_iff_adj.mpr h] at h3
      omega
    have n_p1w : ¬ Gᶜ.Adj p1 w := fun h => by
      rw [dist_eq_one_iff_adj.mpr h] at cm1
      omega
    have n_p1p3 : ¬ Gᶜ.Adj p1 p3 := fun h => by
      have t1 := hc.dist_triangle (u := u) (v := p1) (w := p3)
      rw [dist_eq_one_iff_adj.mpr h, dist_eq_one_iff_adj.mpr h1u] at t1
      omega
    have e_up3 : u ≠ p3 := by
      rintro rfl
      simp at h3
      omega
    have e_p1w : p1 ≠ w := by
      rintro rfl
      simp at h1
      omega
    have e_p1p3 : p1 ≠ p3 := by
      rintro rfl
      rw [dist_eq_one_iff_adj.mpr h1u] at h3
      omega
    have g01 : G.Adj u p3 := gadj e_up3 n_up3
    have g12 : G.Adj p3 p1 := gadj (Ne.symm e_p1p3) (fun h => n_p1p3 h.symm)
    have g23 : G.Adj p1 w := gadj e_p1w n_p1w
    have g30 : G.Adj w u := gadj (Ne.symm huw') (fun h => n_uw h.symm)
    have n02 : ¬ G.Adj u p1 := ngadj h1u
    have n13 : ¬ G.Adj p3 w := ngadj h3w.symm
    have n20 : ¬ G.Adj p1 u := fun h => n02 h.symm
    have n31 : ¬ G.Adj w p3 := fun h => n13 h.symm
    have cyc : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔ (i - j = 1 ∨ j - i = 1) :=
      fun _ _ => Iff.rfl
    have tab : ∀ i j : Fin 4,
        G.Adj (![u, p3, p1, w] i) (![u, p3, p1, w] j) ↔ (cycleGraph 4).Adj i j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [cyc, g01, g01.symm, g12, g12.symm, g23, g23.symm, g30, g30.symm, n02, n13,
          n20, n31] <;> decide
    have inj : Function.Injective ![u, p3, p1, w] := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso; revert h
           simp [e_up3, e_up3.symm, h1u.ne, h1u.ne', huw', huw'.symm, e_p1p3, e_p1p3.symm,
             h3w.ne, h3w.ne', e_p1w, e_p1w.symm])
    exact hch 0 ⟨⟨⟨![u, p3, p1, w], inj⟩, fun {i j} => tab i j⟩⟩
  · rintro hd k ⟨f⟩
    have hf : ∀ i j, G.Adj (f i) (f j) ↔ (cycleGraph (k + 4)).Adj i j :=
      fun i j => f.map_rel_iff
    have dle : ∀ x y, Gᶜ.dist x y ≤ 3 := fun x y => (dist_le_diam htop).trans hd
    have tf : ∀ (m n : ℕ) (hm : m < k + 4) (hn : n < k + 4), m + 2 ≤ n → n + 2 ≤ m + (k + 4) →
        Gᶜ.Adj (f ⟨m, hm⟩) (f ⟨n, hn⟩) := by
      intro m n hm hn h1 h2
      refine tadj (fun h => ?_) (fun h => ?_)
      · have := congrArg Fin.val (f.injective h)
        simp at this
        omega
      · rw [hf, cycleGraph_adj'] at h
        have hij : (⟨m, hm⟩ : Fin (k + 4)) ≤ ⟨n, hn⟩ := by
          rw [Fin.le_def]
          simp only
          omega
        have hlt : (⟨m, hm⟩ : Fin (k + 4)) < ⟨n, hn⟩ := by
          rw [Fin.lt_def]
          simp only
          omega
        rw [Fin.coe_sub_iff_le.mpr hij, Fin.coe_sub_iff_lt.mpr hlt] at h
        simp only at h
        omega
    have gf : ∀ (m : ℕ) (hm : m < k + 4) (hn : m + 1 < k + 4),
        ¬ Gᶜ.Adj (f ⟨m, hm⟩) (f ⟨m + 1, hn⟩) := by
      intro m hm hn h
      refine ngadj h ?_
      rw [hf, cycleGraph_adj']
      right
      rw [Fin.coe_sub_iff_le.mpr (by rw [Fin.le_def]; simp)]
      simp
    have gw : ¬ Gᶜ.Adj (f ⟨0, by omega⟩) (f ⟨k + 3, by omega⟩) := by
      intro h
      refine ngadj h ?_
      rw [hf, cycleGraph_adj']
      left
      rw [Fin.coe_sub_iff_lt.mpr (by rw [Fin.lt_def]; simp)]
      simp
    have fne : ∀ (m n : ℕ) (hm : m < k + 4) (hn : n < k + 4), m ≠ n →
        f ⟨m, hm⟩ ≠ f ⟨n, hn⟩ := by
      intro m n hm hn hmn h
      have := congrArg Fin.val (f.injective h)
      exact hmn this
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hac := tf 0 2 (by omega) (by omega) (by omega) (by omega)
      have hbd := tf 1 3 (by omega) (by omega) (by omega) (by omega)
      have nab := gf 0 (by omega) (by omega)
      have nbc := gf 1 (by omega) (by omega)
      have ncd := gf 2 (by omega) (by omega)
      have nad := gw
      have eab := fne 0 1 (by omega) (by omega) (by omega)
      have ebc := fne 1 2 (by omega) (by omega) (by omega)
      have ecd := fne 2 3 (by omega) (by omega) (by omega)
      have ead := fne 0 3 (by omega) (by omega) (by omega)
      have F1 := far_pair hT hac hbd nab nad ncd ead
      have F2 := far_pair hT hac.symm hbd (fun h => nbc h.symm) ncd nad ecd
      have F3 := far_pair hT hac hbd.symm nad nab (fun h => nbc h.symm) eab
      have F4 := far_pair hT hac.symm hbd.symm ncd (fun h => nbc h.symm) nab (Ne.symm ebc)
      have := dle (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)
      have := dle (f ⟨0, by omega⟩) (f ⟨3, by omega⟩)
      have := dle (f ⟨2, by omega⟩) (f ⟨1, by omega⟩)
      have := dle (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)
      omega
    · exact noC5 hT.isAcyclic (tf 0 2 (by omega) (by omega) (by omega) (by omega))
        (tf 2 4 (by omega) (by omega) (by omega) (by omega))
        (tf 1 4 (by omega) (by omega) (by omega) (by omega)).symm
        (tf 1 3 (by omega) (by omega) (by omega) (by omega))
        (tf 0 3 (by omega) (by omega) (by omega) (by omega))
        (fne 0 4 _ _ (by omega)) (fne 0 1 _ _ (by omega)) (fne 2 1 _ _ (by omega))
        (fne 2 3 _ _ (by omega)) (fne 4 3 _ _ (by omega))

/-! ### Paths and vertices with three neighbours -/

/-- Some vertex has three distinct neighbours. -/
def Deg3 (T : SimpleGraph V) : Prop :=
  ∃ v a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T.Adj v a ∧ T.Adj v b ∧ T.Adj v c

theorem codeg_le_two_iff {G : SimpleGraph V} [Finite V] :
    (∀ v, codegree G v ≤ 2) ↔ ¬ Deg3 Gᶜ := by
  simp only [codegree, Nat.card_coe_set_eq, Deg3]
  constructor
  · rintro h ⟨v, a, b, c, hab, hac, hbc, ha, hb, hc⟩
    have := (Set.two_lt_ncard_iff (s := Gᶜ.neighborSet v)).mpr
      ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    have := h v
    omega
  · intro h v
    by_contra hv
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
      (Set.two_lt_ncard_iff (s := Gᶜ.neighborSet v)).mp (by omega)
    exact h ⟨v, a, b, c, hab, hac, hbc, ha, hb, hc⟩

theorem codeg_ne_one_of_two {G : SimpleGraph V} [Finite V] {v a b : V} (hab : a ≠ b)
    (ha : Gᶜ.Adj v a) (hb : Gᶜ.Adj v b) : codegree G v ≠ 1 := by
  have := (Set.one_lt_ncard_iff (s := Gᶜ.neighborSet v)).mpr ⟨a, b, ha, hb, hab⟩
  simp only [codegree, Nat.card_coe_set_eq]
  omega

theorem exists_other {G : SimpleGraph V} {v a : V} (h : codegree G v ≠ 1)
    (ha : Gᶜ.Adj v a) : ∃ b, b ≠ a ∧ Gᶜ.Adj v b := by
  by_contra hno
  push Not at hno
  apply h
  simp only [codegree, Nat.card_coe_set_eq, Set.ncard_eq_one]
  refine ⟨a, Set.ext fun b => ?_⟩
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hb
    by_contra hne
    exact hno b hne hb
  · rintro rfl
    exact ha

theorem path_noDeg3 {T : SimpleGraph V} (h : PathShape T) : ¬ Deg3 T := by
  rintro ⟨v, a, b, c, hab, hac, hbc, ha, hb, hc⟩
  obtain ⟨n, ⟨e⟩⟩ := h
  have ha' := e.symm.map_rel_iff.mpr ha
  have hb' := e.symm.map_rel_iff.mpr hb
  have hc' := e.symm.map_rel_iff.mpr hc
  rw [pathGraph_adj] at ha' hb' hc'
  have hab' : (e.symm a).val ≠ (e.symm b).val := fun h => hab (e.symm.injective (Fin.ext h))
  have hac' : (e.symm a).val ≠ (e.symm c).val := fun h => hac (e.symm.injective (Fin.ext h))
  have hbc' : (e.symm b).val ≠ (e.symm c).val := fun h => hbc (e.symm.injective (Fin.ext h))
  omega

theorem pathShape_of_noDeg3 {T : SimpleGraph V} [Finite V] (ha : T.IsAcyclic)
    (hc : T.Preconnected) (h3 : ¬ Deg3 T) : PathShape T := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, ⟨⟨Equiv.equivOfIsEmpty _ _, by intro a; exact a.elim0⟩⟩⟩
  have := Fintype.ofFinite V
  obtain ⟨u, w, p, hp, hmax⟩ : ∃ (u w : V) (p : T.Walk u w), p.IsPath ∧
      ∀ (u' w' : V) (q : T.Walk u' w'), q.IsPath → q.length ≤ p.length := by
    by_contra hno
    push Not at hno
    have : ∀ m : ℕ, ∃ (u w : V) (p : T.Walk u w), p.IsPath ∧ m ≤ p.length := by
      intro m
      induction m with
      | zero => exact ⟨hV.some, hV.some, Walk.nil, Walk.IsPath.nil, le_rfl⟩
      | succ m ih =>
        obtain ⟨u, w, p, hp, hm⟩ := ih
        obtain ⟨u', w', q, hq, hlt⟩ := hno u w p hp
        exact ⟨u', w', q, hq, by omega⟩
    obtain ⟨u, w, p, hp, hm⟩ := this (Fintype.card V)
    have := hp.length_lt
    omega
  have cover : ∀ x, x ∈ p.support := by
    intro x
    by_contra hx
    obtain ⟨q⟩ := hc u x
    obtain ⟨d, -, hd1, hd2⟩ :=
      q.exists_boundary_dart {y | y ∈ p.support} p.start_mem_support hx
    obtain ⟨i, hi, hiL⟩ := Walk.mem_support_iff_exists_getVert.mp hd1
    have hadj : T.Adj (p.getVert i) d.snd := by
      rw [hi]
      exact d.adj
    have hy : d.snd ∉ p.support := hd2
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Walk.getVert_zero] at hadj
      have := hmax _ _ (Walk.cons hadj.symm p) (hp.cons hy)
      rw [Walk.length_cons] at this
      omega
    · rcases Nat.lt_or_ge i p.length with hlt | hge
      · have a1 := p.adj_getVert_succ (i := i - 1) (by omega)
        have a2 := p.adj_getVert_succ hlt
        rw [show i - 1 + 1 = i by omega] at a1
        refine h3 ⟨p.getVert i, p.getVert (i - 1), p.getVert (i + 1), d.snd, ?_, ?_, ?_,
          a1.symm, a2, hadj⟩
        · intro h
          have := hp.getVert_injOn (show i - 1 ≤ p.length by omega)
            (show i + 1 ≤ p.length by omega) h
          omega
        · intro h
          exact hy (by rw [← h]; exact p.getVert_mem_support _)
        · intro h
          exact hy (by rw [← h]; exact p.getVert_mem_support _)
      · have hiL' : i = p.length := by omega
        rw [hiL', Walk.getVert_length] at hadj
        have := hmax _ _ (p.concat hadj) (hp.concat hy hadj)
        rw [Walk.length_concat] at this
        omega
  have ginj : Function.Injective (fun i : Fin (p.length + 1) => p.getVert i) := fun i j h =>
    Fin.ext (hp.getVert_injOn (show i.val ≤ p.length by omega)
      (show j.val ≤ p.length by omega) h)
  have gsurj : Function.Surjective (fun i : Fin (p.length + 1) => p.getVert i) := fun x => by
    obtain ⟨i, hi, hiL⟩ := Walk.mem_support_iff_exists_getVert.mp (cover x)
    exact ⟨⟨i, by omega⟩, hi⟩
  have hle : (pathGraph (p.length + 1)).map (Equiv.ofBijective _ ⟨ginj, gsurj⟩).toEmbedding
      ≤ T := by
    rw [map_le_iff_le_comap]
    intro i j hij
    rw [pathGraph_adj] at hij
    show T.Adj (p.getVert i) (p.getVert j)
    rcases hij with h | h
    · rw [← h]
      exact p.adj_getVert_succ (by omega)
    · rw [← h]
      exact (p.adj_getVert_succ (by omega)).symm
  have hconn : ((pathGraph (p.length + 1)).map
      (Equiv.ofBijective _ ⟨ginj, gsurj⟩).toEmbedding).Preconnected :=
    ((Iso.map (Equiv.ofBijective _ ⟨ginj, gsurj⟩) _).connected_iff.mp
      (pathGraph_connected _)).preconnected
  have heq := eq_of_le_preconnected ha hle hconn
  rw [← heq]
  exact ⟨p.length + 1, ⟨Iso.map (Equiv.ofBijective _ ⟨ginj, gsurj⟩) _⟩⟩

theorem partD {G : SimpleGraph V} [Finite V] (hT : Gᶜ.IsTree) :
    PathShape Gᶜ ↔ ∀ v, codegree G v ≤ 2 := by
  rw [codeg_le_two_iff]
  exact ⟨path_noDeg3, pathShape_of_noDeg3 hT.isAcyclic hT.connected.preconnected⟩

/-! ### Deleting the leaves -/

theorem dco_adj {G : SimpleGraph V} (x y : {v : V // codegree G v ≠ 1}) :
    (deleteCodegreeOne G)ᶜ.Adj x y ↔ Gᶜ.Adj x.1 y.1 := by
  simp [deleteCodegreeOne, compl_adj, Subtype.ext_iff]

theorem dco_acyclic {G : SimpleGraph V} (h : Gᶜ.IsAcyclic) :
    (deleteCodegreeOne G)ᶜ.IsAcyclic :=
  IsAcyclic.comap ⟨Subtype.val, fun {a b} hab => (dco_adj a b).mp hab⟩ Subtype.val_injective h

theorem dco_preconnected {G : SimpleGraph V} [Finite V] (h : Gᶜ.Preconnected) :
    (deleteCodegreeOne G)ᶜ.Preconnected := by
  have key : ∀ {x y : V} (p : Gᶜ.Walk x y), p.IsPath →
      ∀ (hx : codegree G x ≠ 1) (hy : codegree G y ≠ 1),
        (deleteCodegreeOne G)ᶜ.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y p
    induction p with
    | nil =>
      intro _ hx hy
      exact Reachable.refl _
    | @cons a b c hab p ih =>
      intro hp ha hc
      rw [Walk.cons_isPath_iff] at hp
      have hb : codegree G b ≠ 1 := by
        cases p with
        | nil => exact hc
        | @cons _ b' _ hbb' p' =>
          refine codeg_ne_one_of_two (a := a) (b := b') ?_ hab.symm hbb'
          rintro rfl
          exact hp.2 (by simp)
      exact (Adj.reachable ((dco_adj ⟨a, ha⟩ ⟨b, hb⟩).mpr hab)).trans (ih hp.1 hb hc)
  intro x y
  obtain ⟨p⟩ := h x.1 y.1
  classical
  exact key (p.toPath : Gᶜ.Walk _ _) p.toPath.2 x.2 y.2

/-! ### Spiders -/

/-- An injective homomorphism of the spider with legs of length `k`. -/
def Emb (k : ℕ) (T : SimpleGraph V) : Prop :=
  ∃ f : Option (Fin 3 × Fin k) → V, Function.Injective f ∧
    ∀ x y, spiderAdj x y → T.Adj (f x) (f y)

theorem spider_reach (k : ℕ) : ∀ (m : ℕ) (hm : m < k) (i : Fin 3),
    (spider k).Reachable none (some (i, ⟨m, hm⟩))
  | 0, hm, i => Adj.reachable (show spiderAdj none (some (i, ⟨0, hm⟩)) from rfl)
  | m + 1, hm, i => (spider_reach k m (by omega) i).trans
      (Adj.reachable (show spiderAdj (some (i, ⟨m, by omega⟩)) (some (i, ⟨m + 1, hm⟩)) from
        ⟨rfl, Or.inl rfl⟩))

theorem spider_preconnected (k : ℕ) : (spider k).Preconnected := by
  have : ∀ x, (spider k).Reachable none x := by
    rintro (_ | ⟨i, ⟨m, hm⟩⟩)
    · exact Reachable.refl _
    · exact spider_reach k m hm i
  exact fun x y => (this x).symm.trans (this y)

theorem emb_iff {G : SimpleGraph V} (hT : Gᶜ.IsAcyclic) (k : ℕ) :
    Nonempty ((spider k)ᶜ ↪g G) ↔ Emb k Gᶜ := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f, f.injective, fun x y h => ?_⟩
    have hs : (spider k).Adj x y := h
    refine (compl_adj _ _ _).mpr ⟨fun e => hs.ne (f.injective e), fun hG => ?_⟩
    have := f.map_rel_iff.mp hG
    exact ((compl_adj _ _ _).mp this).2 hs
  · rintro ⟨f, finj, fhom⟩
    refine ⟨⟨⟨f, finj⟩, ?_⟩⟩
    intro x y
    show G.Adj (f x) (f y) ↔ (spider k)ᶜ.Adj x y
    rw [compl_adj]
    constructor
    · intro hG
      refine ⟨fun e => hG.ne (congrArg f e), fun hs => ?_⟩
      exact ((compl_adj _ _ _).mp (fhom x y hs)).2 hG
    · rintro ⟨hne, hs⟩
      by_contra hG
      have hTadj : Gᶜ.Adj (f x) (f y) := (compl_adj _ _ _).mpr ⟨fun e => hne (finj e), hG⟩
      obtain ⟨q⟩ := spider_preconnected k x y
      have := mem_edges_of_adj hT hTadj
        (q.map (⟨f, fun {a b} h => fhom a b h⟩ : spider k →g Gᶜ))
      rw [Walk.edges_map, List.mem_map] at this
      obtain ⟨e, he, hee⟩ := this
      have he' : e = s(x, y) := Sym2.map.injective finj (by simpa using hee)
      exact hs (q.adj_of_mem_edges (he' ▸ he))

theorem emb_of_rays {T : SimpleGraph V} (hT : T.IsTree) (k : ℕ) {v : V} (P : ℕ → Fin 3 → V)
    (h0 : ∀ i, T.Adj v (P 0 i)) (hstep : ∀ j i, j + 1 < k → T.Adj (P j i) (P (j + 1) i))
    (hlv : ∀ j i, j < k → T.dist v (P j i) = j + 1) (hinj : Function.Injective (P 0)) :
    Emb k T := by
  have inj : ∀ j, j < k → ∀ i i', P j i = P j i' → i = i' := by
    intro j
    induction j with
    | zero =>
      intro _ i i' h
      exact hinj h
    | succ j ih =>
      intro hj i i' h
      refine ih (by omega) i i' ?_
      refine parent_unique hT v (hstep j i hj).symm
        (by rw [h]; exact (hstep j i' hj).symm) ?_ ?_
      · rw [hlv j i (by omega), hlv (j + 1) i hj]
      · rw [hlv j i' (by omega), hlv (j + 1) i hj]
  refine ⟨fun x => match x with
    | none => v
    | some (i, j) => P j.val i, ?_, ?_⟩
  · rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h
    · rfl
    · exfalso
      have := hlv j'.val i' j'.isLt
      simp only at h
      rw [← h] at this
      simp at this
    · exfalso
      have := hlv j.val i j.isLt
      simp only at h
      rw [h] at this
      simp at this
    · simp only at h
      have e1 := hlv j.val i j.isLt
      have e2 := hlv j'.val i' j'.isLt
      rw [h] at e1
      have hj : j = j' := Fin.ext (by omega)
      subst hj
      rw [inj j.val j.isLt i i' h]
  · rintro (_ | ⟨i, j⟩) (_ | ⟨i', j'⟩) h
    · exact h.elim
    · simp only [spiderAdj] at h
      show T.Adj v (P j'.val i')
      rw [h]
      exact h0 i'
    · simp only [spiderAdj] at h
      show T.Adj (P j.val i) v
      rw [h]
      exact (h0 i).symm
    · simp only [spiderAdj] at h
      obtain ⟨rfl, h | h⟩ := h
      · show T.Adj (P j.val i) (P j'.val i)
        rw [← h]
        exact hstep _ _ (by omega)
      · show T.Adj (P j.val i) (P j'.val i)
        rw [← h]
        exact (hstep _ _ (by omega)).symm

theorem deg3_fun {T : SimpleGraph V} (h : Deg3 T) :
    ∃ (v : V) (A : Fin 3 → V), Function.Injective A ∧ ∀ i, T.Adj v (A i) := by
  obtain ⟨v, a, b, c, hab, hac, hbc, ha, hb, hc⟩ := h
  refine ⟨v, ![a, b, c], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h hab
      | exact absurd h hac
      | exact absurd h hbc
      | exact absurd h.symm hab
      | exact absurd h.symm hac
      | exact absurd h.symm hbc
  · intro i
    fin_cases i <;> first
      | exact ha
      | exact hb
      | exact hc

theorem deg3_of_fun {T : SimpleGraph V} {v : V} {A : Fin 3 → V} (hA : Function.Injective A)
    (h : ∀ i, T.Adj v (A i)) : Deg3 T :=
  ⟨v, A 0, A 1, A 2, hA.ne (by decide), hA.ne (by decide), hA.ne (by decide), h 0, h 1, h 2⟩

theorem partE {G : SimpleGraph V} [Finite V] (hT : Gᶜ.IsTree) :
    PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Nonempty ((spider 2)ᶜ ↪g G) := by
  rw [emb_iff hT.isAcyclic]
  have hps : PathShape (deleteCodegreeOne G)ᶜ ↔ ¬ Deg3 (deleteCodegreeOne G)ᶜ :=
    ⟨path_noDeg3, pathShape_of_noDeg3 (dco_acyclic hT.isAcyclic)
      (dco_preconnected hT.connected.preconnected)⟩
  rw [hps, not_iff_not]
  have hc := hT.connected
  constructor
  · intro h
    obtain ⟨v, A, hA, hvA⟩ := deg3_fun h
    have hvA' : ∀ i, Gᶜ.Adj v.1 (A i).1 := fun i => (dco_adj _ _).mp (hvA i)
    have hB : ∀ i, ∃ b, b ≠ v.1 ∧ Gᶜ.Adj (A i).1 b := fun i =>
      exists_other (A i).2 (hvA' i).symm
    choose B hBv hAB using hB
    refine emb_of_rays hT 2 (fun j i => if j = 0 then (A i).1 else B i)
      (fun i => hvA' i) ?_ ?_ ?_
    · intro j i hj
      have : j = 0 := by omega
      subst this
      simpa using hAB i
    · intro j i hj
      have l1 : Gᶜ.dist v.1 (A i).1 = 1 := dist_eq_one_iff_adj.mpr (hvA' i)
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · simpa using l1
      · have : j = 1 := by omega
        subst this
        have := lv_adj hT v.1 (hAB i)
        have : Gᶜ.dist v.1 (B i) ≠ 0 := fun h0 => hBv i (hc.dist_eq_zero_iff.mp h0).symm
        simp only [one_ne_zero, if_false]
        omega
    · intro i i' h
      exact hA (Subtype.ext (by simpa using h))
  · rintro ⟨f, finj, fhom⟩
    have adj0 : ∀ i : Fin 3, Gᶜ.Adj (f none) (f (some (i, 0))) := fun i =>
      fhom _ _ (by simp [spiderAdj])
    have adj1 : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 0))) (f (some (i, 1))) := fun i =>
      fhom _ _ (by simp [spiderAdj])
    have nl0 : codegree G (f none) ≠ 1 :=
      codeg_ne_one_of_two (finj.ne (by simp)) (adj0 0) (adj0 1)
    have nl1 : ∀ i, codegree G (f (some (i, 0))) ≠ 1 := fun i =>
      codeg_ne_one_of_two (finj.ne (by simp)) (adj0 i).symm (adj1 i)
    exact deg3_of_fun (v := ⟨f none, nl0⟩) (A := fun i => ⟨f (some (i, 0)), nl1 i⟩)
      (fun i j h => by simpa using finj (Subtype.ext_iff.mp h))
      (fun i => (dco_adj _ _).mpr (adj0 i))

theorem partF {G : SimpleGraph V} [Finite V] (hT : Gᶜ.IsTree) :
    PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔
      ¬ Nonempty ((spider 3)ᶜ ↪g G) := by
  rw [emb_iff hT.isAcyclic]
  have ha1 : (deleteCodegreeOne G)ᶜ.IsAcyclic := dco_acyclic hT.isAcyclic
  have hc1 : (deleteCodegreeOne G)ᶜ.Preconnected := dco_preconnected hT.connected.preconnected
  have hps : PathShape (deleteCodegreeOne (deleteCodegreeOne G))ᶜ ↔
      ¬ Deg3 (deleteCodegreeOne (deleteCodegreeOne G))ᶜ :=
    ⟨path_noDeg3, pathShape_of_noDeg3 (dco_acyclic ha1) (dco_preconnected hc1)⟩
  rw [hps, not_iff_not]
  have hc := hT.connected
  constructor
  · intro h
    obtain ⟨v, A, hA, hvA⟩ := deg3_fun h
    have hvA1 : ∀ i, (deleteCodegreeOne G)ᶜ.Adj v.1 (A i).1 := fun i =>
      (dco_adj _ _).mp (hvA i)
    have hvA0 : ∀ i, Gᶜ.Adj v.1.1 (A i).1.1 := fun i => (dco_adj _ _).mp (hvA1 i)
    have hB : ∀ i, ∃ b, b ≠ v.1 ∧ (deleteCodegreeOne G)ᶜ.Adj (A i).1 b := fun i =>
      exists_other (A i).2 (hvA1 i).symm
    choose B hBv hAB using hB
    have hAB0 : ∀ i, Gᶜ.Adj (A i).1.1 (B i).1 := fun i => (dco_adj _ _).mp (hAB i)
    have hC : ∀ i, ∃ c, c ≠ (A i).1.1 ∧ Gᶜ.Adj (B i).1 c := fun i =>
      exists_other (B i).2 (hAB0 i).symm
    choose C hCA hBC using hC
    have l1 : ∀ i, Gᶜ.dist v.1.1 (A i).1.1 = 1 := fun i => dist_eq_one_iff_adj.mpr (hvA0 i)
    have l2 : ∀ i, Gᶜ.dist v.1.1 (B i).1 = 2 := fun i => by
      have := lv_adj hT v.1.1 (hAB0 i)
      have : Gᶜ.dist v.1.1 (B i).1 ≠ 0 := fun h0 =>
        hBv i (Subtype.ext (hc.dist_eq_zero_iff.mp h0).symm)
      have := l1 i
      omega
    have l3 : ∀ i, Gᶜ.dist v.1.1 (C i) = 3 := fun i => by
      have := lv_adj hT v.1.1 (hBC i)
      have h1 := l1 i
      have h2 := l2 i
      have : Gᶜ.dist v.1.1 (C i) ≠ 1 := fun h1' =>
        hCA i (parent_unique hT v.1.1 (hAB0 i).symm (hBC i) (by omega) (by omega)).symm
      omega
    refine emb_of_rays hT 3
      (fun j i => if j = 0 then (A i).1.1 else if j = 1 then (B i).1 else C i) hvA0 ?_ ?_ ?_
    · intro j i hj
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · simpa using hAB0 i
      · simpa using hBC i
    · intro j i hj
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [l1, l2, l3]
    · intro i i' h
      exact hA (Subtype.ext (Subtype.ext (by simpa using h)))
  · rintro ⟨f, finj, fhom⟩
    have adj0 : ∀ i : Fin 3, Gᶜ.Adj (f none) (f (some (i, 0))) := fun i =>
      fhom _ _ (by simp [spiderAdj])
    have adj1 : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 0))) (f (some (i, 1))) := fun i =>
      fhom _ _ (by simp [spiderAdj])
    have adj2 : ∀ i : Fin 3, Gᶜ.Adj (f (some (i, 1))) (f (some (i, 2))) := fun i =>
      fhom _ _ (by simp [spiderAdj])
    have nlv : codegree G (f none) ≠ 1 :=
      codeg_ne_one_of_two (finj.ne (by simp)) (adj0 0) (adj0 1)
    have nla : ∀ i, codegree G (f (some (i, 0))) ≠ 1 := fun i =>
      codeg_ne_one_of_two (finj.ne (by simp)) (adj0 i).symm (adj1 i)
    have nlb : ∀ i, codegree G (f (some (i, 1))) ≠ 1 := fun i =>
      codeg_ne_one_of_two (finj.ne (by simp)) (adj1 i).symm (adj2 i)
    have nlv1 : codegree (deleteCodegreeOne G) ⟨f none, nlv⟩ ≠ 1 :=
      codeg_ne_one_of_two (a := ⟨f (some (0, 0)), nla 0⟩) (b := ⟨f (some (1, 0)), nla 1⟩)
        (by
          intro h
          have := finj (congrArg Subtype.val h)
          simp at this)
        ((dco_adj _ _).mpr (adj0 0)) ((dco_adj _ _).mpr (adj0 1))
    have nla1 : ∀ i, codegree (deleteCodegreeOne G) ⟨f (some (i, 0)), nla i⟩ ≠ 1 := fun i =>
      codeg_ne_one_of_two (a := ⟨f none, nlv⟩) (b := ⟨f (some (i, 1)), nlb i⟩)
        (by
          intro h
          have := finj (congrArg Subtype.val h)
          simp at this)
        ((dco_adj _ _).mpr (adj0 i).symm) ((dco_adj _ _).mpr (adj1 i))
    exact deg3_of_fun (v := ⟨⟨f none, nlv⟩, nlv1⟩)
      (A := fun i => ⟨⟨f (some (i, 0)), nla i⟩, nla1 i⟩)
      (fun i j h => by
        simpa using finj (congrArg Subtype.val (congrArg Subtype.val h)))
      (fun i => (dco_adj _ _).mpr ((dco_adj _ _).mpr (adj0 i)))

end OMA.P415193

theorem OMA.solution : type_of% @OMA.S_mo_415193.main := by
  refine ⟨fun n G hn => ?_, fun n G hT => ⟨OMA.P415193.partA hT, OMA.P415193.partB hT,
    fun hn => ?_, OMA.P415193.partD hT, OMA.P415193.partE hT, OMA.P415193.partF hT⟩⟩
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact OMA.P415193.part1 G
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact OMA.P415193.partC hT
