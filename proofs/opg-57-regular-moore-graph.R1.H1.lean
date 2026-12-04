import OMAReductions.R_opg_57_regular_moore_graph_R1

-- Credit: @Jivatmanx

/-!
Proves `opg-57-regular-moore-graph.R1.H1`, the equality case of the Moore bound: a `d`-regular
graph with `d ≥ 2`, `d ^ 2 + 1` vertices and girth at least `5` has diameter exactly `2` and girth
exactly `5`.

Girth at least `5` rules out triangles and 4-cycles, so two distinct vertices have at most one
common neighbour. Fix a vertex `v`. The sets `{v}`, `N(v)` and `N(u) \ {v}` for `u ∈ N(v)` are
pairwise disjoint, with `1 + d + d (d - 1) = d ^ 2 + 1` elements in all, so they cover every
vertex: each vertex is within distance `2` of `v`. Since `d ^ 2 + 1 > d + 1`, some vertex is
neither `v` nor a neighbour of `v`, so the diameter is exactly `2`. For the girth, take two
neighbours `x ≠ y` of `v`, a neighbour `x₁ ≠ v` of `x`, and a common neighbour `w` of `x₁` and `y`
(they are not adjacent and not equal, and are within distance `2`): `v x x₁ w y` is a 5-cycle.

* `exists_cycle_of_list` turns a duplicate-free list of at least three vertices, consecutive
  entries and the last and first entry adjacent, into a cycle of the same length.
* `near` is the counting step: every vertex is within distance `2` of `v`.
* `ediam_eq_two` and `egirth_le_five` give the two conclusions.
-/

open SimpleGraph

namespace OMA.P_opg_57_regular_moore_graph_R1_H1

/-- A chain of adjacent vertices is the support of a walk. -/
theorem exists_walk {V : Type*} (G : SimpleGraph V) :
    ∀ (l : List V) (a b : V), (a :: (l ++ [b])).IsChain G.Adj →
      ∃ p : G.Walk a b, p.support = a :: (l ++ [b])
  | [], a, b, h => ⟨Walk.cons (by simpa using h) Walk.nil, by simp⟩
  | c :: l, a, b, h => by
      rw [List.cons_append, List.isChain_cons_cons] at h
      obtain ⟨q, hq⟩ := exists_walk G l c b h.2
      exact ⟨Walk.cons h.1 q, by simp [hq]⟩

/-- Distinct vertices `x, y, z, rest`, consecutive ones adjacent and the last adjacent to `x`,
form a cycle of length `rest.length + 3`. -/
theorem exists_cycle_of_list {V : Type*} (G : SimpleGraph V) (x y z : V) (rest : List V)
    (hnd : (x :: y :: z :: rest).Nodup) (hch : (x :: y :: z :: (rest ++ [x])).IsChain G.Adj) :
    ∃ c : G.Walk x x, c.IsCycle ∧ c.length = rest.length + 3 := by
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
  obtain ⟨hxy, hyz, hzr⟩ := hch
  obtain ⟨q, hq⟩ := exists_walk G rest z x hzr
  have hperm : (y :: z :: (rest ++ [x])).Perm (x :: y :: z :: rest) :=
    List.perm_append_singleton x (y :: z :: rest)
  have hpnd : (y :: z :: (rest ++ [x])).Nodup := hperm.nodup_iff.2 hnd
  have hx : x ∉ y :: z :: rest := (List.nodup_cons.1 hnd).1
  refine ⟨Walk.cons hxy (Walk.cons hyz q), ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨by rw [Walk.isPath_def, Walk.support_cons, hq]; exact hpnd, ?_⟩
    rw [Walk.edges_cons, List.mem_cons, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hx (by simp [h1])
      · exact hx (by simp [h1])
    · have hy := Walk.snd_mem_support_of_mem_edges q h
      rw [hq] at hy
      exact (List.nodup_cons.1 hpnd).1 hy
  · have h := q.length_support
    rw [hq] at h
    simp only [List.length_cons, List.length_append, List.length_nil] at h
    simp only [Walk.length_cons]
    omega

/-- Girth at least `5`: no triangle. -/
theorem no_triangle {V : Type*} {G : SimpleGraph V} (h5 : 5 ≤ G.egirth) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  obtain ⟨w, hw, hlen⟩ := exists_cycle_of_list G a b c []
    (by simp [hab.ne, hbc.ne, hca.ne.symm]) (by simp [hab, hbc, hca])
  have h := le_egirth.1 h5 a w hw
  rw [hlen] at h
  norm_num at h

/-- Girth at least `5`: two distinct vertices have at most one common neighbour. -/
theorem common_nbr_unique {V : Type*} {G : SimpleGraph V} (h5 : 5 ≤ G.egirth) {u w a b : V}
    (huw : u ≠ w) (hua : G.Adj u a) (haw : G.Adj a w) (hub : G.Adj u b) (hbw : G.Adj b w) :
    a = b := by
  by_contra hab
  obtain ⟨c, hc, hlen⟩ := exists_cycle_of_list G u a w [b]
    (by simp [hua.ne, huw, hub.ne, haw.ne, hab, hbw.ne.symm])
    (by simp [hua, haw, hbw.symm, hub.symm])
  have h := le_egirth.1 h5 u c hc
  rw [hlen] at h
  norm_num at h

/-- Equality in the Moore bound: every vertex is within distance `2` of `v`. The sets `{v}`,
`N(v)` and `N(u) \ {v}` for `u ∈ N(v)` are pairwise disjoint and have `d ^ 2 + 1` elements in
all. -/
theorem near {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (hcard : Fintype.card V = d ^ 2 + 1)
    (h5 : 5 ≤ G.egirth) (v x : V) : x = v ∨ G.Adj v x ∨ ∃ u, G.Adj v u ∧ G.Adj u x := by
  classical
  have hdeg : ∀ w, (G.neighborFinset w).card = d := fun w => by
    rw [card_neighborFinset_eq_degree]
    exact hreg.degree_eq w
  set S2 := (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v) with hS2def
  have hS2 : S2.card = d * (d - 1) := by
    rw [hS2def, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun u hu => by
          rw [Finset.card_erase_of_mem (by
            rw [mem_neighborFinset] at hu ⊢
            exact hu.symm), hdeg u])]
      rw [Finset.sum_const, hdeg v, smul_eq_mul]
    · intro u hu u' hu' huu'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw hw'
      rw [Finset.mem_erase, mem_neighborFinset] at hw hw'
      rw [Finset.mem_coe, mem_neighborFinset] at hu hu'
      exact hw.1 (common_nbr_unique h5 huu' hu.symm hu' hw.2 hw'.2.symm).symm
  have hvN : v ∉ G.neighborFinset v := by simp
  have hvS2 : v ∉ S2 := by simp [hS2def]
  have hNS2 : Disjoint (G.neighborFinset v) S2 := by
    rw [Finset.disjoint_left]
    intro w hw hw2
    rw [hS2def, Finset.mem_biUnion] at hw2
    obtain ⟨u, hu, hwu⟩ := hw2
    rw [Finset.mem_erase, mem_neighborFinset] at hwu
    rw [mem_neighborFinset] at hu hw
    exact no_triangle h5 hu hwu.2 hw.symm
  have hcardU : (insert v (G.neighborFinset v ∪ S2)).card = d ^ 2 + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [hvN, hvS2]), Finset.card_union_of_disjoint hNS2,
      hdeg v, hS2]
    rcases d with _ | e
    · omega
    · simp only [Nat.add_sub_cancel]
      ring
  have hU : insert v (G.neighborFinset v ∪ S2) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcardU, hcard])
  have hx : x ∈ insert v (G.neighborFinset v ∪ S2) := by
    rw [hU]
    exact Finset.mem_univ x
  rw [Finset.mem_insert, Finset.mem_union, mem_neighborFinset, hS2def, Finset.mem_biUnion] at hx
  rcases hx with hx | hx | ⟨u, hu, hxu⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · rw [Finset.mem_erase, mem_neighborFinset] at hxu
    rw [mem_neighborFinset] at hu
    exact Or.inr (Or.inr ⟨u, hu, hxu.2⟩)

/-- The diameter is exactly `2`. -/
theorem ediam_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hreg : G.IsRegularOfDegree d) (hcard : Fintype.card V = d ^ 2 + 1)
    (h5 : 5 ≤ G.egirth) : G.ediam = 2 := by
  classical
  apply le_antisymm
  · rw [ediam_le_iff]
    intro u x
    rcases near (by omega) hreg hcard h5 u x with rfl | hadj | ⟨w, h1, h2⟩
    · rw [edist_self]
      simp
    · rw [edist_eq_one_iff_adj.2 hadj]
      norm_num
    · exact (edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans (by simp)
  · have hne : Nonempty V := by
      rw [← Fintype.card_pos_iff, hcard]
      omega
    obtain ⟨v⟩ := hne
    obtain ⟨x, hx⟩ : ∃ x, x ∉ insert v (G.neighborFinset v) := by
      by_contra h
      have h1 : insert v (G.neighborFinset v) = Finset.univ :=
        Finset.eq_univ_of_forall (fun x => by
          by_contra hx
          exact h ⟨x, hx⟩)
      have h2 := Finset.card_insert_le v (G.neighborFinset v)
      rw [h1, Finset.card_univ, hcard, card_neighborFinset_eq_degree, hreg.degree_eq v] at h2
      nlinarith
    rw [Finset.mem_insert, mem_neighborFinset, not_or] at hx
    have h0 : G.edist v x ≠ 0 := fun h => hx.1 (edist_eq_zero_iff.1 h).symm
    have h1 : G.edist v x ≠ 1 := fun h => hx.2 (edist_eq_one_iff_adj.1 h)
    refine le_trans ?_ (edist_le_ediam (u := v) (v := x))
    generalize G.edist v x = e at h0 h1
    induction e using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      norm_cast at h0 h1 ⊢
      omega

/-- The girth is at most `5`: there is a 5-cycle `v x x₁ w y`. -/
theorem egirth_le_five {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hreg : G.IsRegularOfDegree d) (hcard : Fintype.card V = d ^ 2 + 1)
    (h5 : 5 ≤ G.egirth) : G.egirth ≤ 5 := by
  classical
  have hdeg : ∀ w, (G.neighborFinset w).card = d := fun w => by
    rw [card_neighborFinset_eq_degree]
    exact hreg.degree_eq w
  have hne : Nonempty V := by
    rw [← Fintype.card_pos_iff, hcard]
    omega
  obtain ⟨v⟩ := hne
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Finset.one_lt_card.1 (show 1 < (G.neighborFinset v).card by rw [hdeg v]; omega)
  rw [mem_neighborFinset] at hx hy
  obtain ⟨x1, hx1⟩ : ((G.neighborFinset x).erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (by rw [mem_neighborFinset]; exact hx.symm),
      hdeg x]
    omega
  rw [Finset.mem_erase, mem_neighborFinset] at hx1
  obtain ⟨hx1v, hxx1⟩ := hx1
  have hxy' : ¬ G.Adj x y := fun h => no_triangle h5 hx h hy.symm
  have hvx1 : ¬ G.Adj v x1 := fun h => no_triangle h5 hx hxx1 h.symm
  have hx1y : x1 ≠ y := fun h => hxy' (h ▸ hxx1)
  have hx1y' : ¬ G.Adj x1 y := fun h =>
    hxy (common_nbr_unique h5 hx1v.symm hx hxx1 hy h.symm)
  obtain ⟨w, hx1w, hwy⟩ : ∃ w, G.Adj x1 w ∧ G.Adj w y := by
    rcases near (by omega) hreg hcard h5 x1 y with h | h | h
    · exact absurd h.symm hx1y
    · exact absurd h hx1y'
    · exact h
  have hwv : w ≠ v := fun h => hvx1 (h ▸ hx1w).symm
  have hwx : w ≠ x := fun h => hxy' (h ▸ hwy)
  obtain ⟨c, hc, hlen⟩ := exists_cycle_of_list G v x x1 [w, y]
    (by simp [hx.ne, hx1v.symm, hwv.symm, hy.ne, hxx1.ne, hwx.symm, hxy, hx1w.ne, hx1y, hwy.ne])
    (by simp [hx, hxx1, hx1w, hwy, hy.symm])
  calc G.egirth ≤ c.length := egirth_le_length hc
    _ = 5 := by
      rw [hlen]
      norm_num

end OMA.P_opg_57_regular_moore_graph_R1_H1

open OMA.P_opg_57_regular_moore_graph_R1_H1

theorem OMA.solution : OMA.R_opg_57_regular_moore_graph_R1.H1 := by
  intro V _ G _ d hd hreg hcard h5
  exact ⟨ediam_eq_two hd hreg hcard h5, le_antisymm (egirth_le_five hd hreg hcard h5) h5⟩
