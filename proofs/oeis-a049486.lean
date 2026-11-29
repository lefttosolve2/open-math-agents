import OMAStatements.S_oeis_a049486

-- Credit: @binharold

namespace SimpleGraph.Walk

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem exists_longest_trail_from (u : V) :
    ∃ v, ∃ p : G.Walk u v, p.IsTrail ∧
      ∀ w, ∀ q : G.Walk u w, q.IsTrail → q.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ v, ∃ p : G.Walk u v, p.IsTrail ∧ p.length = n
  have hzero : P 0 := ⟨u, .nil, by simp, rfl⟩
  obtain ⟨v, p, hp, hlen⟩ := Nat.findGreatest_spec
    (Nat.zero_le G.edgeFinset.card) hzero
  refine ⟨v, p, hp, ?_⟩
  intro w q hq
  rw [hlen]
  exact Nat.le_findGreatest hq.length_le_card_edgeFinset ⟨w, q, hq, rfl⟩

private theorem longest_trail_uses_final_edges {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail)
    (hmax : ∀ w, ∀ q : G.Walk u w, q.IsTrail → q.length ≤ p.length)
    {w : V} (hvw : G.Adj v w) : s(v, w) ∈ p.edges := by
  by_contra hmissing
  have hq : (p.concat hvw).IsTrail := by
    rw [isTrail_def, edges_concat, List.concat_eq_append, List.nodup_append']
    exact ⟨hp.edges_nodup, by simp, List.disjoint_singleton.mpr hmissing⟩
  have hlen := hmax w _ hq
  rw [length_concat] at hlen
  omega

private theorem remaining_degree_add_count {u v : V} {p : G.Walk u v} (hp : p.IsTrail)
    (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H = G.deleteEdges p.edgeSet) (x : V) :
    H.degree x + (p.edges.countP fun e => x ∈ e) = G.degree x := by
  classical
  have hedges : H.edgeFinset = G.edgeFinset \ hp.edgesFinset := by
    ext e
    rw [Finset.mem_sdiff, mem_edgeFinset, mem_edgeFinset, hH, edgeSet_deleteEdges, Set.mem_sdiff]
    rfl
  have hsub : hp.edgesFinset.filter (x ∈ ·) ⊆ G.edgeFinset.filter (x ∈ ·) := by
    intro e he
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet he.1), he.2⟩
  have hinc : H.incidenceFinset x =
      G.edgeFinset.filter (x ∈ ·) \ hp.edgesFinset.filter (x ∈ ·) := by
    rw [incidenceFinset_eq_filter, hedges]
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hG, hP⟩, hx⟩
      exact ⟨⟨hG, hx⟩, fun h => hP h.1⟩
    · rintro ⟨⟨hG, hx⟩, hP⟩
      exact ⟨⟨hG, fun h => hP ⟨h, hx⟩⟩, hx⟩
  have hcount : (hp.edgesFinset.filter (x ∈ ·)).card =
      p.edges.countP (fun e => x ∈ e) := by
    have heq : hp.edgesFinset = p.edges.toFinset := by
      ext e
      exact List.mem_toFinset.symm
    rw [heq]
    exact hp.edges_nodup.card_eq_countP (P := (x ∈ ·))
  rw [← H.card_incidenceFinset_eq_degree x, hinc, ← hcount,
    Finset.card_sdiff_add_card_eq_card hsub, ← G.incidenceFinset_eq_filter x,
    G.card_incidenceFinset_eq_degree x]

private theorem degree_eq_used_count_at_end {u v : V} {p : G.Walk u v}
    (hp : p.IsTrail)
    (hmax : ∀ w, ∀ q : G.Walk u w, q.IsTrail → q.length ≤ p.length) :
    G.degree v = p.edges.countP (fun e => v ∈ e) := by
  classical
  let H := G.deleteEdges p.edgeSet
  have hzero : H.degree v = 0 := by
    apply (H.degree_eq_zero v).mpr
    intro w hw
    have ⟨hvw, hmissing⟩ := deleteEdges_adj.mp hw
    exact hmissing (mem_edgeSet.mpr (longest_trail_uses_final_edges hp hmax hvw))
  have hadd := remaining_degree_add_count hp H rfl v
  simpa [hzero] using hadd.symm

private theorem exists_closed_trail_of_even_degrees (H : SimpleGraph V)
    [DecidableRel H.Adj] (heven : ∀ x, Even (H.degree x)) {x y : V} (hxy : H.Adj x y) :
    ∃ q : H.Walk x x, q.IsTrail ∧ 0 < q.length := by
  obtain ⟨v, q, hq, hmax⟩ := exists_longest_trail_from (G := H) x
  have hv : v = x := by
    by_contra hne
    have he := heven v
    rw [degree_eq_used_count_at_end hq hmax, hq.even_countP_edges_iff] at he
    exact (he (fun h => hne h.symm)).2 rfl
  subst v
  have hsingle : (Walk.cons hxy .nil).IsTrail := by simp
  have hlen := hmax y (Walk.cons hxy .nil) hsingle
  change 1 ≤ q.length at hlen
  exact ⟨q, hq, by omega⟩

private theorem splice_closed_trail {u v x : V} {p : G.Walk u v} {q : G.Walk x x}
    (hp : p.IsTrail) (hq : q.IsTrail) (hx : x ∈ p.support)
    (hdisjoint : q.edges.Disjoint p.edges) :
    ∃ r : G.Walk u v, r.IsTrail ∧ r.length = p.length + q.length := by
  let before := p.takeUntil x hx
  let after := p.dropUntil x hx
  have hsplit : before.append after = p := p.take_spec hx
  have hlen : before.length + after.length = p.length := by
    simpa only [length_append] using congrArg (fun w : G.Walk u v => w.length) hsplit
  have hleft : q.edges.Disjoint before.edges :=
    List.disjoint_left.mpr fun _ he hmem =>
      List.disjoint_left.mp hdisjoint he (p.edges_takeUntil_subset_edges hx hmem)
  have hright : q.edges.Disjoint after.edges :=
    List.disjoint_left.mpr fun _ he hmem =>
      List.disjoint_left.mp hdisjoint he (p.edges_dropUntil_subset_edges hx hmem)
  have hparts : before.edges.Disjoint after.edges := hp.disjoint_edges_takeUntil_dropUntil hx
  refine ⟨before.append (q.append after), ?_, ?_⟩
  · rw [isTrail_append, isTrail_append]
    exact ⟨hp.takeUntil hx, ⟨hq, hp.dropUntil hx, hright⟩, by
      rw [edges_append, List.disjoint_left]
      intro e he hmem
      rcases List.mem_append.mp hmem with hq' | hs'
      · exact List.disjoint_left.mp hleft hq' he
      · exact List.disjoint_left.mp hparts he hs'⟩
  · simp only [length_append]
    omega

/-- A finite graph with exactly two odd-degree vertices has a trail between them using every
edge, provided every vertex incident to an edge is reachable from the starting vertex. -/
theorem exists_eulerian_of_two_odd_degrees {a b : V} (hab : a ≠ b)
    (hdegree : ∀ x, Even (G.degree x) ↔ x ≠ a ∧ x ≠ b)
    (hreachable : ∀ x, (∃ y, G.Adj x y) → Nonempty (G.Walk a x)) :
    ∃ p : G.Walk a b, p.IsEulerian := by
  classical
  obtain ⟨v, p, hp, hmax⟩ := exists_longest_trail_from (G := G) a
  -- Every edge at the final vertex is used, so its parity determines the endpoint.
  have hav : a ≠ v := by
    intro heq
    subst v
    have hused := (hp.even_countP_edges_iff a).mpr (fun h => False.elim (h rfl))
    rw [← degree_eq_used_count_at_end hp hmax] at hused
    exact ((hdegree a).mp hused).1 rfl
  have hvb : v = b := by
    by_contra hne
    have hused := (hdegree v).mpr ⟨hav.symm, hne⟩
    rw [degree_eq_used_count_at_end hp hmax, hp.even_countP_edges_iff] at hused
    exact (hused hav).2 rfl
  subst v
  let H := G.deleteEdges p.edgeSet
  have hsub : H ≤ G := G.deleteEdges_le _
  have heven (x : V) : Even (H.degree x) := by
    have hadd := remaining_degree_add_count hp H rfl x
    have hparity := (hp.even_countP_edges_iff x).trans
      (show (a ≠ b → x ≠ a ∧ x ≠ b) ↔ Even (G.degree x) by simp [hab, hdegree])
    simp only [Nat.even_iff] at hparity ⊢
    omega
  -- An unused edge at a visited vertex gives a closed trail that could be spliced in.
  have hclosed {x y : V} (hx : x ∈ p.support) (hxy : G.Adj x y) : s(x, y) ∈ p.edges := by
    by_contra hmissing
    have hxy' : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, fun hm => hmissing (mem_edgeSet.mp hm)⟩
    obtain ⟨q, hq, hpos⟩ := exists_closed_trail_of_even_degrees H heven hxy'
    let q' := q.mapLe hsub
    have hq' : q'.IsTrail := (isTrail_mapLe hsub).mpr hq
    have hdisjoint : q'.edges.Disjoint p.edges := by
      rw [List.disjoint_left]
      intro e he hm
      have he' : e ∈ q.edges := by simpa [q', edges_mapLe_eq_edges] using he
      have hH := q.edges_subset_edgeSet he'
      change e ∈ (G.deleteEdges p.edgeSet).edgeSet at hH
      rw [edgeSet_deleteEdges] at hH
      exact hH.2 (mem_edgeSet.mpr hm)
    obtain ⟨r, hr, hlen⟩ := splice_closed_trail hp hq' hx hdisjoint
    have hle := hmax b r hr
    have hqpos : 0 < q'.length := by simpa [q', length_mapLe] using hpos
    omega
  have hmem {x y : V} (w : G.Walk x y) : x ∈ p.support → y ∈ p.support := by
    induction w with
    | nil => exact id
    | cons hxy _ ih =>
      intro hx
      exact ih (snd_mem_support_of_mem_edges (p := p) (hclosed hx hxy))
  refine ⟨p, hp.isEulerian_of_forall_mem ?_⟩
  intro e
  refine Sym2.inductionOn e ?_
  intro x y he
  have hxy : G.Adj x y := by simpa using he
  obtain ⟨w⟩ := hreachable x ⟨y, hxy⟩
  exact hclosed (hmem w p.start_mem_support) hxy

/-- A nonterminal vertex of odd degree is incident to an edge omitted by a trail. -/
theorem IsTrail.exists_unused_incident_edge {a b : V} {p : G.Walk a b} (hp : p.IsTrail)
    {x : V} (hxa : x ≠ a) (hxb : x ≠ b) (hodd : Odd (G.degree x)) :
    ∃ e ∈ G.edgeFinset \ hp.edgesFinset, x ∈ e := by
  classical
  let H := G.deleteEdges p.edgeSet
  by_contra h
  have hisolated : H.IsIsolated x := by
    intro y hxy
    obtain ⟨hadj, hmissing⟩ := deleteEdges_adj.mp hxy
    have he : s(x, y) ∈ G.edgeFinset \ hp.edgesFinset := by
      rw [Finset.mem_sdiff, mem_edgeFinset]
      exact ⟨by rwa [SimpleGraph.mem_edgeSet], fun hm => hmissing (mem_edgeSet.mpr hm)⟩
    exact h ⟨s(x, y), he, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  have hcount := remaining_degree_add_count hp H rfl x
  have heven := (hp.even_countP_edges_iff x).mpr (fun _ => ⟨hxa, hxb⟩)
  rw [hisolated.degree_eq_zero, zero_add] at hcount
  exact (Nat.not_even_iff_odd.mpr hodd) (hcount ▸ heven)

end SimpleGraph.Walk

namespace GridTrail

/-- The edge from column `c` to column `c+1` on row `r` is deleted. -/
def deletedHorizontal (n r c : Nat) : Prop :=
  (r = 0 ∧
    ((c % 2 = 1 ∧ c + 2 < n ∧ (n % 2 = 1 ∨ c ≠ 1)) ∨
      (n % 2 = 1 ∧ c + 2 = n))) ∨
  (r + 1 = n ∧ c % 2 = 1 ∧ c + 2 < n)

/-- The edge from row `r` to row `r+1` in column `c` is deleted. -/
def deletedVertical (n r c : Nat) : Prop :=
  (c = 0 ∧ r % 2 = 1 ∧ r + 2 < n) ∨
  (c + 1 = n ∧
    ((n % 2 = 0 ∧ r % 2 = 1 ∧ r + 2 < n) ∨
      (n % 2 = 1 ∧ (r = 0 ∨ (0 < r ∧ r % 2 = 0 ∧ r + 2 < n)))))

/-- The degree of a grid vertex after the boundary deletions. -/
noncomputable def remainingDegree (n r c : Nat) : Nat := by
  classical
  exact (if 0 < r ∧ ¬ deletedVertical n (r - 1) c then 1 else 0) +
    (if r + 1 < n ∧ ¬ deletedVertical n r c then 1 else 0) +
    (if 0 < c ∧ ¬ deletedHorizontal n r (c - 1) then 1 else 0) +
    (if c + 1 < n ∧ ¬ deletedHorizontal n r c then 1 else 0)

/-- The two endpoints left odd by the boundary deletions. -/
def oddEndpoint (n r c : Nat) : Prop :=
  if n % 2 = 0 then r = 0 ∧ (c = 1 ∨ c = 2)
  else (r + 1 = n ∧ c + 2 = n) ∨ (c = 0 ∧ r + 2 = n)

/-- Every retained interior edge remains available for connectivity. -/
theorem interior_horizontal {n r c : Nat} (hr : 0 < r) (hr' : r + 1 < n) :
    ¬ deletedHorizontal n r c := by
  simp only [deletedHorizontal]
  omega

theorem interior_vertical {n r c : Nat} (hc : 0 < c) (hc' : c + 1 < n) :
    ¬ deletedVertical n r c := by
  simp only [deletedVertical]
  omega

set_option maxHeartbeats 4000000 in
theorem remaining_degree_odd_iff {n r c : Nat} (hn : 3 ≤ n) (hr : r < n) (hc : c < n) :
    remainingDegree n r c % 2 = 1 ↔ oddEndpoint n r c := by
  classical
  have hmod : (n % 2 = 1) ↔ n % 2 ≠ 0 := by omega
  have hsmall : 1 < n := by omega
  have hnzero : 1 ≠ n := by omega
  unfold remainingDegree deletedVertical deletedHorizontal oddEndpoint
  by_cases ht : r = 0 <;> by_cases hb : r + 1 = n <;>
    by_cases hl : c = 0 <;> by_cases hr' : c + 1 = n <;>
    by_cases hpar : n % 2 = 0 <;> simp [ht, hb, hl, hr', hmod, hpar, hsmall, hnzero] <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all <;> omega

end GridTrail

namespace GridTrail

/-- The four sides of the square with their corners removed. -/
def OnOpenSide (n side row col : Nat) : Prop :=
  (side = 0 ∧ row = 0 ∧ 0 < col ∧ col + 1 < n) ∨
  (side = 1 ∧ row + 1 = n ∧ 0 < col ∧ col + 1 < n) ∨
  (side = 2 ∧ col = 0 ∧ 0 < row ∧ row + 1 < n) ∨
  (side = 3 ∧ col + 1 = n ∧ 0 < row ∧ row + 1 < n)

theorem open_side_unique {n i j row col : Nat} (hn : 3 ≤ n)
    (hi : OnOpenSide n i row col) (hj : OnOpenSide n j row col) : i = j := by
  simp only [OnOpenSide] at hi hj
  omega

/-- A single grid edge between two noncorner boundary points stays on one side. -/
theorem open_side_of_adjacent {n i j r₁ c₁ r₂ c₂ : Nat}
    (hn : 3 ≤ n) (hi : OnOpenSide n i r₁ c₁) (hj : OnOpenSide n j r₂ c₂)
    (hadj : (r₁ = r₂ ∧ (c₁ + 1 = c₂ ∨ c₂ + 1 = c₁)) ∨
      (c₁ = c₂ ∧ (r₁ + 1 = r₂ ∨ r₂ + 1 = r₁))) :
    i = j := by
  simp only [OnOpenSide] at hi hj
  omega

/-- The proposed length and the specified deletion count partition the full grid. -/
theorem length_formula_partition {n : Nat} (hn : 3 ≤ n) :
    (4 * n ^ 2 - 8 * n + 9 + if n % 2 = 0 then 1 else 0) / 2 +
        (if n % 2 = 0 then 2 * n - 5 else 2 * n - 4) =
      2 * n * (n - 1) := by
  have quadratic : 8 * n ≤ 4 * (n * n) := by
    have h := Nat.mul_le_mul_left (4 * n) (show 2 ≤ n by omega)
    simpa only [← Nat.mul_assoc, Nat.mul_comm (4 * n) 2, ← Nat.mul_assoc] using h
  simp only [Nat.pow_two, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_assoc]
  by_cases hparity : n % 2 = 0 <;> simp only [hparity, ite_true, ite_false] <;> omega

/-- Translate an unused-edge lower bound into the length bound in A049486. -/
theorem length_upper_from_deletions {n used removed : Nat} (hn : 3 ≤ n)
    (edgePartition : used + removed = 2 * n * (n - 1))
    (deletionBound : (if n % 2 = 0 then 2 * n - 5 else 2 * n - 4) ≤ removed) :
    used ≤ (4 * n ^ 2 - 8 * n + 9 + if n % 2 = 0 then 1 else 0) / 2 := by
  have hformula := length_formula_partition hn
  omega

end GridTrail

namespace GridTrail

abbrev Vertex (n : Nat) := Fin n × Fin n

/-- A grid edge kept by the given horizontal and vertical deletion rules. -/
def gridAdjacent (deleteH deleteV : Nat → Nat → Nat → Prop) {n : Nat} (p q : Vertex n) : Prop :=
  (p.1 = q.1 ∧
    ((p.2.val + 1 = q.2.val ∧ ¬ deleteH n p.1.val p.2.val) ∨
      (q.2.val + 1 = p.2.val ∧ ¬ deleteH n q.1.val q.2.val))) ∨
  (p.2 = q.2 ∧
    ((p.1.val + 1 = q.1.val ∧ ¬ deleteV n p.1.val p.2.val) ∨
      (q.1.val + 1 = p.1.val ∧ ¬ deleteV n q.1.val q.2.val)))

def gridGraph (deleteH deleteV : Nat → Nat → Nat → Prop) (n : Nat) : SimpleGraph (Vertex n) where
  Adj := gridAdjacent deleteH deleteV
  symm.symm p q h := by
    unfold gridAdjacent at *
    exact h.elim
      (fun ⟨heq, hs⟩ => Or.inl ⟨heq.symm, hs.symm⟩)
      (fun ⟨heq, hs⟩ => Or.inr ⟨heq.symm, hs.symm⟩)
  loopless.irrefl p h := by
    simp [gridAdjacent] at h

abbrev retainedAdjacent {n : Nat} : Vertex n → Vertex n → Prop :=
  gridAdjacent deletedHorizontal deletedVertical

abbrev retainedGrid (n : Nat) : SimpleGraph (Vertex n) :=
  gridGraph deletedHorizontal deletedVertical n

private theorem exists_walk_along_chain {n : Nat} {V : Type} {G : SimpleGraph V}
    (point : Fin n → V)
    (edge : ∀ (a b : Fin n), a.val + 1 = b.val → G.Adj (point a) (point b))
    (a b : Fin n) : Nonempty (G.Walk (point a) (point b)) := by
  let zero : Fin n := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
  have fromZero (i : Nat) : ∀ hi : i < n, Nonempty (G.Walk (point zero) (point ⟨i, hi⟩)) := by
    induction i with
    | zero =>
      intro hi
      exact ⟨.nil⟩
    | succ i ih =>
      intro hi
      have hi' : i < n := by omega
      obtain ⟨w⟩ := ih hi'
      exact ⟨w.concat (edge ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl)⟩
  obtain ⟨p⟩ := fromZero a.val a.isLt
  obtain ⟨q⟩ := fromZero b.val b.isLt
  exact ⟨p.reverse.append q⟩

private theorem retained_horizontal {n : Nat} (r a b : Fin n) (hr : 0 < r.val)
    (hr' : r.val + 1 < n) (hab : a.val + 1 = b.val) :
    (retainedGrid n).Adj (r, a) (r, b) :=
  Or.inl ⟨rfl, Or.inl ⟨hab, interior_horizontal hr hr'⟩⟩

private theorem retained_vertical {n : Nat} (c a b : Fin n) (hc : 0 < c.val)
    (hc' : c.val + 1 < n) (hab : a.val + 1 = b.val) :
    (retainedGrid n).Adj (a, c) (b, c) :=
  Or.inr ⟨rfl, Or.inl ⟨hab, interior_vertical hc hc'⟩⟩

private def one {n : Nat} (hn : 3 ≤ n) : Fin n := ⟨1, by omega⟩

private def interiorCoordinate {n : Nat} (i : Fin n) : Prop :=
  0 < i.val ∧ i.val + 1 < n

private theorem from_interior_coordinate {n : Nat} (hn : 3 ≤ n) (p : Vertex n)
    (hp : interiorCoordinate p.1 ∨ interiorCoordinate p.2) :
    Nonempty ((retainedGrid n).Walk p (one hn, one hn)) := by
  have h1 : (one hn).val + 1 < n := by change 2 < n; omega
  rcases hp with ⟨hr, hr'⟩ | ⟨hc, hc'⟩
  · obtain ⟨p₁⟩ :=
      exists_walk_along_chain (fun c => (p.1, c)) (fun a b => retained_horizontal p.1 a b hr hr') p.2 (one hn)
    obtain ⟨p₂⟩ :=
      exists_walk_along_chain (fun r => (r, one hn))
        (fun a b => retained_vertical (one hn) a b (by change 0 < 1; omega) h1) p.1 (one hn)
    exact ⟨p₁.append p₂⟩
  · obtain ⟨p₁⟩ :=
      exists_walk_along_chain (fun r => (r, p.2)) (fun a b => retained_vertical p.2 a b hc hc') p.1 (one hn)
    obtain ⟨p₂⟩ :=
      exists_walk_along_chain (fun c => (one hn, c))
        (fun a b => retained_horizontal (one hn) a b (by change 0 < 1; omega) h1) p.2 (one hn)
    exact ⟨p₁.append p₂⟩

private theorem neighbor_of_corner_has_interior_coordinate {n : Nat} (hn : 3 ≤ n)
    {p q : Vertex n} (hr : ¬ interiorCoordinate p.1) (hc : ¬ interiorCoordinate p.2)
    (hpq : (retainedGrid n).Adj p q) :
    interiorCoordinate q.1 ∨ interiorCoordinate q.2 := by
  have hpr := p.1.isLt
  have hpc := p.2.isLt
  have hqr := q.1.isLt
  have hqc := q.2.isLt
  change retainedAdjacent p q at hpq
  unfold interiorCoordinate at *
  rcases hpq with ⟨_, h⟩ | ⟨_, h⟩
  · right
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  · left
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

/-- All vertices incident to retained edges are in the central component. The
one isolated corner in the odd case does not affect an Euler trail. -/
theorem retained_grid_walk_between {n : Nat} (hn : 3 ≤ n)
    {p q : Vertex n} (hp : ∃ v, (retainedGrid n).Adj p v)
    (hq : ∃ v, (retainedGrid n).Adj q v) :
    Nonempty ((retainedGrid n).Walk p q) := by
  classical
  have toCenter (x : Vertex n) (hx : ∃ v, (retainedGrid n).Adj x v) :
      Nonempty ((retainedGrid n).Walk x (one hn, one hn)) := by
    by_cases hi : interiorCoordinate x.1 ∨ interiorCoordinate x.2
    · exact from_interior_coordinate hn x hi
    · obtain ⟨y, hxy⟩ := hx
      have hy := neighbor_of_corner_has_interior_coordinate hn
        (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)) hxy
      obtain ⟨walk⟩ := from_interior_coordinate hn y hy
      exact ⟨walk.cons hxy⟩
  obtain ⟨walk₁⟩ := toCenter p hp
  obtain ⟨walk₂⟩ := toCenter q hq
  exact ⟨walk₁.append walk₂.reverse⟩

private def gridIndex {n : Nat} (p : Vertex n) (i : Nat) : Fin n :=
  ⟨i % n, Nat.mod_lt _ (Nat.zero_lt_of_lt p.1.isLt)⟩

private def move {n : Nat} (p : Vertex n) (d : Fin 4) : Vertex n :=
  match d.val with
  | 0 => (gridIndex p (p.1.val - 1), p.2)
  | 1 => (gridIndex p (p.1.val + 1), p.2)
  | 2 => (p.1, gridIndex p (p.2.val - 1))
  | _ => (p.1, gridIndex p (p.2.val + 1))

private def allowed (deleteH deleteV : Nat → Nat → Nat → Prop) {n : Nat} (p : Vertex n) (d : Fin 4) : Prop :=
  match d.val with
  | 0 => 0 < p.1.val ∧ ¬ deleteV n (p.1.val - 1) p.2.val
  | 1 => p.1.val + 1 < n ∧ ¬ deleteV n p.1.val p.2.val
  | 2 => 0 < p.2.val ∧ ¬ deleteH n p.1.val (p.2.val - 1)
  | _ => p.2.val + 1 < n ∧ ¬ deleteH n p.1.val p.2.val

theorem four_cases (d : Fin 4) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
  have hv : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 := by omega
  rcases hv with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

section Degrees

variable {deleteH deleteV : Nat → Nat → Nat → Prop}

private theorem neighbor_of_allowed {n : Nat} (p : Vertex n) (d : Fin 4) (h : allowed deleteH deleteV p d) :
    (gridGraph deleteH deleteV n).Adj p (move p d) := by
  have hr := p.1.isLt
  have hc := p.2.isLt
  have hrsub : p.1.val - 1 < n := by omega
  have hcsub : p.2.val - 1 < n := by omega
  change gridAdjacent deleteH deleteV p (move p d)
  rcases four_cases d with rfl | rfl | rfl | rfl
  · change 0 < p.1.val ∧ _ at h
    refine Or.inr ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
    · simp [move, gridIndex, Nat.mod_eq_of_lt hrsub]
      omega
    · simpa [move, gridIndex, Nat.mod_eq_of_lt hrsub] using h.2
  · change p.1.val + 1 < n ∧ _ at h
    exact Or.inr ⟨rfl, Or.inl ⟨by simp [move, gridIndex, Nat.mod_eq_of_lt h.1], h.2⟩⟩
  · change 0 < p.2.val ∧ _ at h
    refine Or.inl ⟨rfl, Or.inr ⟨?_, ?_⟩⟩
    · simp [move, gridIndex, Nat.mod_eq_of_lt hcsub]
      omega
    · simpa [move, gridIndex, Nat.mod_eq_of_lt hcsub] using h.2
  · change p.2.val + 1 < n ∧ _ at h
    exact Or.inl ⟨rfl, Or.inl ⟨by simp [move, gridIndex, Nat.mod_eq_of_lt h.1], h.2⟩⟩

private theorem neighbor_iff_move {n : Nat} (p q : Vertex n) :
    (gridGraph deleteH deleteV n).Adj p q ↔ ∃ d : Fin 4, allowed deleteH deleteV p d ∧ move p d = q := by
  refine ⟨?_, ?_⟩
  · intro h
    change gridAdjacent deleteH deleteV p q at h
    have hr := p.1.isLt
    have hc := p.2.isLt
    have hqr := q.1.isLt
    have hqc := q.2.isLt
    rcases h with ⟨hrow, ⟨hright, hkeep⟩ | ⟨hleft, hkeep⟩⟩ |
      ⟨hcol, ⟨hdown, hkeep⟩ | ⟨hup, hkeep⟩⟩
    · have hbound : p.2.val + 1 < n := hright ▸ hqc
      exact ⟨3, ⟨hbound, hkeep⟩, Prod.ext hrow
        (Fin.ext (by simpa [move, gridIndex, Nat.mod_eq_of_lt hbound] using hright))⟩
    · have hbound : 0 < p.2.val := by omega
      have hvalue : p.2.val - 1 = q.2.val := by omega
      refine ⟨2, ⟨hbound, ?_⟩, Prod.ext hrow (Fin.ext ?_)⟩
      · simpa only [hrow, hvalue] using hkeep
      · simp [move, gridIndex, hvalue, Nat.mod_eq_of_lt hqc]
    · have hbound : p.1.val + 1 < n := hdown ▸ hqr
      exact ⟨1, ⟨hbound, hkeep⟩, Prod.ext
        (Fin.ext (by simpa [move, gridIndex, Nat.mod_eq_of_lt hbound] using hdown)) hcol⟩
    · have hbound : 0 < p.1.val := by omega
      have hvalue : p.1.val - 1 = q.1.val := by omega
      refine ⟨0, ⟨hbound, ?_⟩, Prod.ext (Fin.ext ?_) hcol⟩
      · simpa only [hcol, hvalue] using hkeep
      · simp [move, gridIndex, hvalue, Nat.mod_eq_of_lt hqr]
  · rintro ⟨d, hd, rfl⟩
    exact neighbor_of_allowed p d hd

private theorem move_injective_on_allowed {n : Nat} (p : Vertex n) :
    Set.InjOn (move p) {d | allowed deleteH deleteV p d} := by
  intro d hd e he h
  change allowed deleteH deleteV p d at hd
  change allowed deleteH deleteV p e at he
  have hr := p.1.isLt
  have hc := p.2.isLt
  have hrsub : p.1.val - 1 < n := by omega
  have hcsub : p.2.val - 1 < n := by omega
  have hrow := congrArg (fun q : Vertex n => q.1.val) h
  have hcol := congrArg (fun q : Vertex n => q.2.val) h
  rcases four_cases d with rfl | rfl | rfl | rfl <;>
    rcases four_cases e with rfl | rfl | rfl | rfl <;> try rfl
  all_goals
    simp only [allowed] at hd he
    have hdpos := hd.1
    have hepos := he.1
    simp [move, gridIndex, Nat.mod_eq_of_lt, hrsub, hcsub, hdpos, hepos] at hrow hcol <;> omega

private theorem card_allowed_directions (P : Fin 4 → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin 4)).filter P).card =
      (if P 0 then 1 else 0) + (if P 1 then 1 else 0) +
      (if P 2 then 1 else 0) + (if P 3 then 1 else 0) := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3 <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h0, h1, h2, h3, Finset.card_insert_of_notMem]

/-- Count the valid directions from a vertex after arbitrary edge deletions. -/
theorem grid_degree {n : Nat} [DecidableRel (gridGraph deleteH deleteV n).Adj] (p : Vertex n) :
    letI : DecidablePred (allowed deleteH deleteV p) := Classical.decPred _
    (gridGraph deleteH deleteV n).degree p =
      (if allowed deleteH deleteV p 0 then 1 else 0) +
      (if allowed deleteH deleteV p 1 then 1 else 0) +
      (if allowed deleteH deleteV p 2 then 1 else 0) +
      (if allowed deleteH deleteV p 3 then 1 else 0) := by
  classical
  let directions := Finset.univ.filter (allowed deleteH deleteV p)
  have neighbors : (gridGraph deleteH deleteV n).neighborFinset p = directions.image (move p) := by
    ext q
    simpa [directions] using neighbor_iff_move p q
  have injective : Set.InjOn (move p) (↑directions : Set (Fin 4)) :=
    (move_injective_on_allowed (deleteH := deleteH) (deleteV := deleteV) p).mono (by simp [directions])
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighbors, Finset.card_image_of_injOn injective]
  change (Finset.univ.filter (allowed deleteH deleteV p)).card = _
  exact card_allowed_directions (allowed deleteH deleteV p)

end Degrees

theorem retained_grid_degree {n : Nat} [DecidableRel (retainedGrid n).Adj] (p : Vertex n) :
    (retainedGrid n).degree p = remainingDegree n p.1.val p.2.val := by
  classical
  rw [grid_degree]
  unfold remainingDegree
  by_cases h0 : allowed deletedHorizontal deletedVertical p 0 <;>
    by_cases h1 : allowed deletedHorizontal deletedVertical p 1 <;>
    by_cases h2 : allowed deletedHorizontal deletedVertical p 2 <;>
    by_cases h3 : allowed deletedHorizontal deletedVertical p 3 <;>
    simp [allowed] at h0 h1 h2 h3 <;> simp [allowed, h0, h1, h2, h3]

abbrev fullGrid (n : Nat) : SimpleGraph (Vertex n) :=
  gridGraph (fun _ _ _ => False) (fun _ _ _ => False) n

theorem full_grid_degree {n : Nat} [DecidableRel (fullGrid n).Adj] (p : Vertex n) :
    (fullGrid n).degree p =
      (if 0 < p.1.val then 1 else 0) + (if p.1.val + 1 < n then 1 else 0) +
      (if 0 < p.2.val then 1 else 0) + (if p.2.val + 1 < n then 1 else 0) := by
  classical
  rw [grid_degree]
  by_cases h0 : 0 < p.1.val <;> by_cases h1 : p.1.val + 1 < n <;>
    by_cases h2 : 0 < p.2.val <;> by_cases h3 : p.2.val + 1 < n <;>
    simp [allowed, h0, h1, h2, h3]

private def firstEndpoint {n : Nat} (hn : 3 ≤ n) : Vertex n :=
  if n % 2 = 0 then (⟨0, by omega⟩, one hn)
  else (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)

private def secondEndpoint {n : Nat} (hn : 3 ≤ n) : Vertex n :=
  if n % 2 = 0 then (⟨0, by omega⟩, ⟨2, by omega⟩)
  else (⟨n - 2, by omega⟩, ⟨0, by omega⟩)

private theorem endpoints_distinct {n : Nat} (hn : 3 ≤ n) :
    firstEndpoint hn ≠ secondEndpoint hn := by
  intro heq
  have hv := congrArg (fun p : Vertex n => p.2.val) heq
  by_cases h : n % 2 = 0 <;>
    simp [firstEndpoint, secondEndpoint, one, h] at hv ; omega

private theorem odd_endpoint_iff_eq {n : Nat} (hn : 3 ≤ n) (p : Vertex n) :
    oddEndpoint n p.1.val p.2.val ↔ p = firstEndpoint hn ∨ p = secondEndpoint hn := by
  by_cases h : n % 2 = 0 <;>
    simp [oddEndpoint, firstEndpoint, secondEndpoint, one, h, Prod.ext_iff, Fin.ext_iff] <;> omega

private theorem even_degree_iff_not_endpoint {n : Nat} (hn : 3 ≤ n)
    [DecidableRel (retainedGrid n).Adj] (p : Vertex n) :
    Even ((retainedGrid n).degree p) ↔ p ≠ firstEndpoint hn ∧ p ≠ secondEndpoint hn := by
  have h := (remaining_degree_odd_iff hn p.1.isLt p.2.isLt).trans (odd_endpoint_iff_eq hn p)
  rw [retained_grid_degree, Nat.even_iff, ← not_or, ← h]
  omega

/-- The retained edges of the square grid have a single Eulerian trail. -/
theorem retained_grid_is_eulerian {n : Nat} (hn : 3 ≤ n) :
    ∃ p : (retainedGrid n).Walk (firstEndpoint hn) (secondEndpoint hn), p.IsEulerian := by
  classical
  have firstHasEdge : ∃ v, (retainedGrid n).Adj (firstEndpoint hn) v := by
    by_contra h
    have isolated : (retainedGrid n).IsIsolated (firstEndpoint hn) := fun v hv => h ⟨v, hv⟩
    have degreeZero := isolated.degree_eq_zero
    have degreeEven : Even ((retainedGrid n).degree (firstEndpoint hn)) := by
      rw [degreeZero]
      simp
    exact ((even_degree_iff_not_endpoint hn (firstEndpoint hn)).mp degreeEven).1 rfl
  exact SimpleGraph.Walk.exists_eulerian_of_two_odd_degrees
    (endpoints_distinct hn) (even_degree_iff_not_endpoint hn)
    (fun _ h => retained_grid_walk_between hn firstHasEdge h)

end GridTrail

namespace GridTrail

/-- An axis, a fixed coordinate, and the smaller varying coordinate of a grid edge. -/
abbrev EdgeLabel (n : Nat) := Fin 2 × Fin n × Fin (n - 1)

private def lower {n : Nat} (j : Fin (n - 1)) : Fin n := ⟨j.val, by omega⟩
private def upper {n : Nat} (j : Fin (n - 1)) : Fin n := ⟨j.val + 1, by omega⟩

private def endpoints {n : Nat} (e : EdgeLabel n) : Vertex n × Vertex n :=
  if e.1 = 0 then ((e.2.1, lower e.2.2), (e.2.1, upper e.2.2))
  else ((lower e.2.2, e.2.1), (upper e.2.2, e.2.1))

def labeledEdge {n : Nat} (e : EdgeLabel n) : Sym2 (Vertex n) :=
  s((endpoints e).1, (endpoints e).2)

def deletedLabel {n : Nat} (e : EdgeLabel n) : Prop :=
  if e.1 = 0 then deletedHorizontal n e.2.1.val e.2.2.val
  else deletedVertical n e.2.2.val e.2.1.val

theorem labeledEdge_injective (n : Nat) : Function.Injective (labeledEdge (n := n)) := by
  intro e f heq
  have axes {x y : Fin 2} (hx : x ≠ 0) (hy : y ≠ 0) : x = y := by
    have hx' : x.val ≠ 0 := fun h => hx (Fin.ext h)
    have hy' : y.val ≠ 0 := fun h => hy (Fin.ext h)
    apply Fin.ext
    omega
  unfold labeledEdge at heq
  rcases Sym2.eq_iff.mp heq with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · by_cases he : e.1 = 0 <;> by_cases hf : f.1 = 0
    all_goals
      simp [endpoints, he, hf, lower, upper, Prod.ext_iff, Fin.ext_iff] at hs ht
    · exact Prod.ext (he.trans hf.symm) (Prod.ext (Fin.ext hs.1) (Fin.ext hs.2))
    · omega
    · omega
    · exact Prod.ext (axes he hf) (Prod.ext (Fin.ext hs.2) (Fin.ext hs.1))
  · by_cases he : e.1 = 0 <;> by_cases hf : f.1 = 0 <;>
      simp [endpoints, he, hf, lower, upper, Prod.ext_iff, Fin.ext_iff] at hs ht <;> omega

private def gridDeletedLabel (deleteH deleteV : Nat → Nat → Nat → Prop) {n : Nat}
    (e : EdgeLabel n) : Prop :=
  if e.1 = 0 then deleteH n e.2.1.val e.2.2.val else deleteV n e.2.2.val e.2.1.val

private theorem labeledEdge_mem_grid_iff (deleteH deleteV : Nat → Nat → Nat → Prop)
    {n : Nat} (e : EdgeLabel n) :
    labeledEdge e ∈ (gridGraph deleteH deleteV n).edgeSet ↔ ¬ gridDeletedLabel deleteH deleteV e := by
  rw [labeledEdge, SimpleGraph.mem_edgeSet]
  change gridAdjacent deleteH deleteV (endpoints e).1 (endpoints e).2 ↔ ¬ gridDeletedLabel deleteH deleteV e
  by_cases h : e.1 = 0 <;>
    simp [gridDeletedLabel, endpoints, h, gridAdjacent, lower, upper, Fin.ext_iff] <;> omega

private theorem grid_edge_has_label {deleteH deleteV : Nat → Nat → Nat → Prop}
    {n : Nat} (e : Sym2 (Vertex n)) (he : e ∈ (gridGraph deleteH deleteV n).edgeSet) : ∃ label, labeledEdge label = e := by
  revert he
  refine Sym2.inductionOn e ?_
  intro p q h
  rw [SimpleGraph.mem_edgeSet] at h
  change gridAdjacent deleteH deleteV p q at h
  have hpr := p.1.isLt
  have hpc := p.2.isLt
  have hqr := q.1.isLt
  have hqc := q.2.isLt
  rcases h with ⟨hs, ⟨hforward, _⟩ | ⟨hback, _⟩⟩ |
    ⟨hs, ⟨hforward, _⟩ | ⟨hback, _⟩⟩
  · refine ⟨(0, p.1, ⟨p.2.val, by omega⟩), Sym2.eq_iff.mpr (Or.inl ⟨?_, ?_⟩)⟩
    · rfl
    · exact Prod.ext hs (Fin.ext hforward)
  · refine ⟨(0, q.1, ⟨q.2.val, by omega⟩), Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩
    · rfl
    · exact Prod.ext hs.symm (Fin.ext hback)
  · refine ⟨(1, p.2, ⟨p.1.val, by omega⟩), Sym2.eq_iff.mpr (Or.inl ⟨?_, ?_⟩)⟩
    · rfl
    · exact Prod.ext (Fin.ext hforward) hs
  · refine ⟨(1, q.2, ⟨q.1.val, by omega⟩), Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩
    · rfl
    · exact Prod.ext (Fin.ext hback) hs.symm

private theorem grid_edge_partition (deleteH deleteV : Nat → Nat → Nat → Prop) (n : Nat)
    [DecidableRel (gridGraph deleteH deleteV n).Adj] :
    letI : DecidablePred (gridDeletedLabel deleteH deleteV (n := n)) := Classical.decPred _
    (gridGraph deleteH deleteV n).edgeFinset.card +
      ((Finset.univ : Finset (EdgeLabel n)).filter (gridDeletedLabel deleteH deleteV)).card = 2 * n * (n - 1) := by
  classical
  let kept := (Finset.univ : Finset (EdgeLabel n)).filter (fun e => ¬ gridDeletedLabel deleteH deleteV e)
  have eqImage : (gridGraph deleteH deleteV n).edgeFinset = kept.image labeledEdge := by
    ext e
    rw [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · intro h
      obtain ⟨label, rfl⟩ := grid_edge_has_label e h
      exact ⟨label, by simpa [kept] using (labeledEdge_mem_grid_iff deleteH deleteV label).mp h, rfl⟩
    · rintro ⟨label, h, rfl⟩
      apply (labeledEdge_mem_grid_iff deleteH deleteV label).mpr
      simpa [kept] using h
  rw [eqImage, Finset.card_image_of_injective _ (labeledEdge_injective n)]
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (EdgeLabel n))) (gridDeletedLabel deleteH deleteV)
  simpa [kept, Nat.add_comm, Fintype.card_prod, Nat.mul_assoc] using hcard

/-- The number of kept edges plus the number deleted equals the full grid size. -/
theorem retained_edge_partition (n : Nat) [DecidableRel (retainedGrid n).Adj] :
    letI : DecidablePred (deletedLabel (n := n)) := Classical.decPred _
    (retainedGrid n).edgeFinset.card +
      ((Finset.univ : Finset (EdgeLabel n)).filter deletedLabel).card = 2 * n * (n - 1) :=
  grid_edge_partition deletedHorizontal deletedVertical n

theorem full_grid_edge_count (n : Nat) [DecidableRel (fullGrid n).Adj] :
    (fullGrid n).edgeFinset.card = 2 * n * (n - 1) := by
  classical
  have noDeletion (e : EdgeLabel n) : ¬ gridDeletedLabel (fun _ _ _ => False) (fun _ _ _ => False) e := by
    unfold gridDeletedLabel
    split <;> simp
  have h := grid_edge_partition (fun _ _ _ => False) (fun _ _ _ => False) n
  have empty : (Finset.univ.filter (gridDeletedLabel (fun _ _ _ => False) (fun _ _ _ => False) (n := n))) = ∅ := by
    ext e
    simp [noDeletion]
  rw [empty] at h
  simpa using h

private def matchingStarts (n start : Nat) : Finset (Fin (n - 1)) :=
  Finset.univ.filter (fun j => start ≤ j.val ∧ j.val % 2 = start % 2 ∧ j.val + 2 < n)

private theorem matching_starts_card (n start : Nat) :
    (matchingStarts n start).card = (n - start - 1) / 2 := by
  let label (i : Fin ((n - start - 1) / 2)) : Fin (n - 1) := ⟨start + 2 * i.val, by omega⟩
  have labels : matchingStarts n start = Finset.univ.image label := by
    ext j
    simp only [matchingStarts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ⟨hlo, hpar, hhi⟩
      refine ⟨⟨(j.val - start) / 2, by omega⟩, Fin.ext ?_⟩
      change start + 2 * ((j.val - start) / 2) = j.val
      omega
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      change start ≤ start + 2 * i.val ∧ (start + 2 * i.val) % 2 = start % 2 ∧
        start + 2 * i.val + 2 < n
      omega
  rw [labels, Finset.card_image_of_injective]
  · simp
  · intro i j h
    have h' := congrArg Fin.val h
    change start + 2 * i.val = start + 2 * j.val at h'
    apply Fin.ext
    omega

private def onSide {n : Nat} (axis : Fin 2) (fixed : Fin n) (starts : Finset (Fin (n - 1))) :
    Finset (EdgeLabel n) :=
  starts.image (fun j => (axis, fixed, j))

@[simp] private theorem mem_onSide {n : Nat} {e : EdgeLabel n} {axis : Fin 2}
    {fixed : Fin n} {starts : Finset (Fin (n - 1))} :
    e ∈ onSide axis fixed starts ↔ e.1 = axis ∧ e.2.1 = fixed ∧ e.2.2 ∈ starts := by
  unfold onSide
  rw [Finset.mem_image]
  exact ⟨fun ⟨j, hj, he⟩ => he ▸ ⟨rfl, rfl, hj⟩,
    fun ⟨ha, hf, hm⟩ => ⟨e.2.2, hm, Prod.ext ha.symm (Prod.ext hf.symm rfl)⟩⟩

private theorem on_side_card {n : Nat} (axis : Fin 2) (fixed : Fin n)
    (starts : Finset (Fin (n - 1))) : (onSide axis fixed starts).card = starts.card :=
  Finset.card_image_of_injective _ fun _ _ he => congrArg (fun e : EdgeLabel n => e.2.2) he

private theorem different_sides_disjoint {n : Nat} {a b : Fin 2} {x y : Fin n}
    {S T : Finset (Fin (n - 1))} (distinct : a ≠ b ∨ x ≠ y) :
    Disjoint (onSide a x S) (onSide b y T) := by
  rw [Finset.disjoint_left]
  intro e he hf
  obtain ⟨ha, hx, _⟩ := mem_onSide.mp he
  obtain ⟨hb, hy, _⟩ := mem_onSide.mp hf
  exact distinct.elim (fun h => h (ha.symm.trans hb)) (fun h => h (hx.symm.trans hy))

theorem deleted_grid_edge_count {n : Nat} (hn : 3 ≤ n) :
    letI : DecidablePred (deletedLabel (n := n)) := Classical.decPred _
    ((Finset.univ : Finset (EdgeLabel n)).filter deletedLabel).card =
      if n % 2 = 0 then 2 * n - 5 else 2 * n - 4 := by
  classical
  let zero : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let firstStart : Fin (n - 1) := ⟨1, by omega⟩
  let lastStart : Fin (n - 1) := ⟨n - 2, by omega⟩
  let zeroStart : Fin (n - 1) := ⟨0, by omega⟩
  let oddStarts := matchingStarts n 1
  let evenStarts := matchingStarts n 2
  let topStarts := if n % 2 = 0 then oddStarts.erase firstStart else insert lastStart oddStarts
  let rightStarts := if n % 2 = 0 then oddStarts else insert zeroStart evenStarts
  let top := onSide 0 zero topStarts
  let bottom := onSide 0 last oddStarts
  let left := onSide 1 zero oddStarts
  let right := onSide 1 last rightStarts
  have sides : (Finset.univ.filter (deletedLabel (n := n))) =
      (top ∪ bottom) ∪ (left ∪ right) := by
    ext e
    have fixedBound := e.2.1.isLt
    have startBound := e.2.2.isLt
    have axisBound := e.1.isLt
    have axis : e.1 = 0 ∨ e.1 = 1 := by
      have values : e.1.val = 0 ∨ e.1.val = 1 := by omega
      exact values.imp Fin.ext Fin.ext
    have parity : n % 2 = 1 ↔ n % 2 ≠ 0 := by omega
    rcases axis with ha | ha <;> by_cases he : n % 2 = 0
    all_goals
      simp [deletedLabel, deletedHorizontal, deletedVertical, top, bottom, left, right,
        topStarts, rightStarts, oddStarts, evenStarts, matchingStarts, zero, last, firstStart,
        lastStart, zeroStart, Fin.ext_iff, -Fin.val_eq_zero_iff, ha, he, parity]; omega
  have fixedDistinct : zero ≠ last := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = n - 1 at hv
    omega
  have htb : Disjoint top bottom := different_sides_disjoint (Or.inr fixedDistinct)
  have hlr : Disjoint left right := different_sides_disjoint (Or.inr fixedDistinct)
  have hcross : Disjoint (top ∪ bottom) (left ∪ right) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    have axes : (0 : Fin 2) ≠ 1 := by decide
    exact ⟨⟨different_sides_disjoint (Or.inl axes), different_sides_disjoint (Or.inl axes)⟩,
      different_sides_disjoint (Or.inl axes), different_sides_disjoint (Or.inl axes)⟩
  rw [sides, Finset.card_union_of_disjoint hcross, Finset.card_union_of_disjoint htb,
    Finset.card_union_of_disjoint hlr]
  simp only [top, bottom, left, right, on_side_card]
  have hodd : oddStarts.card = (n - 2) / 2 := by simpa [oddStarts, Nat.sub_sub] using matching_starts_card n 1
  have heven : evenStarts.card = (n - 3) / 2 := by simpa [evenStarts, Nat.sub_sub] using matching_starts_card n 2
  by_cases hpar : n % 2 = 0
  · have hfirst : firstStart ∈ oddStarts := by
      simp [firstStart, oddStarts, matchingStarts]
      omega
    simp only [topStarts, rightStarts, hpar, ite_true, Finset.card_erase_of_mem hfirst, hodd]
    omega
  · have hlast : lastStart ∉ oddStarts := by simp [lastStart, oddStarts, matchingStarts]; omega
    have hzero : zeroStart ∉ evenStarts := by simp [zeroStart, evenStarts, matchingStarts]
    simp only [topStarts, rightStarts, hpar, ite_false, Finset.card_insert_of_notMem hlast,
      Finset.card_insert_of_notMem hzero, hodd, heven]
    omega

/-- The boundary construction attains the length predicted by A049486. -/
theorem exists_retained_grid_trail_of_formula_length {n : Nat} (hn : 3 ≤ n) :
    ∃ a b : Vertex n, ∃ p : (retainedGrid n).Walk a b,
      p.IsTrail ∧ p.length =
        (4 * n ^ 2 - 8 * n + 9 + if n % 2 = 0 then 1 else 0) / 2 := by
  classical
  obtain ⟨p, hp⟩ := retained_grid_is_eulerian hn
  have lengthEqualsEdgeCount : p.length = (retainedGrid n).edgeFinset.card := by
    rw [← hp.edgesFinset_eq]
    exact (SimpleGraph.Walk.length_edges p).symm
  have hpartition := retained_edge_partition n
  have hdeleted := deleted_grid_edge_count hn
  have hformula := length_formula_partition hn
  exact ⟨_, _, p, hp.isTrail, by omega⟩

end GridTrail

namespace GridTrail

open OMA.S_oeis_a049486

private theorem retained_is_adjacent {n : ℕ} {p q : Point n} (h : (retainedGrid n).Adj p q) :
    Adjacent p q := by
  change retainedAdjacent p q at h
  unfold retainedAdjacent at h
  exact h.elim
    (fun ⟨heq, hor⟩ => Or.inl ⟨heq, hor.imp And.left And.left⟩)
    (fun ⟨heq, hor⟩ => Or.inr ⟨heq, hor.imp And.left And.left⟩)

theorem support_edge_list {n : ℕ} {G : SimpleGraph (Point n)}
    {a b : Point n} (p : G.Walk a b) : edgeList p.support = p.edges := by
  induction p with
  | nil => rfl
  | cons _ p ih =>
    cases p <;> simp_all [edgeList]

private theorem retained_support_edgewise {n : ℕ} {a b : Point n}
    (p : (retainedGrid n).Walk a b) : Edgewise p.support := by
  induction p with
  | nil => exact True.intro
  | cons h p ih =>
    have h' := retained_is_adjacent h
    cases p <;> simp_all [Edgewise]

/-- The length in the OEIS statement is attained by a trail in every square grid. -/
theorem answer_mem_lengths {n : ℕ} (hn : 2 < n) : answer n ∈ lengths n := by
  obtain ⟨a, b, p, hp, hlen⟩ := exists_retained_grid_trail_of_formula_length hn
  refine ⟨p.support, ⟨retained_support_edgewise p, ?_⟩, ?_⟩
  · rw [support_edge_list]
    exact hp.edges_nodup
  · simp [SimpleGraph.Walk.length_support, hlen, answer, Nat.even_iff]

end GridTrail

namespace GridTrail

open OMA.S_oeis_a049486

private theorem full_grid_adj_iff {n : ℕ} (p q : Point n) :
    (fullGrid n).Adj p q ↔ Adjacent p q := by
  change gridAdjacent (fun _ _ _ => False) (fun _ _ _ => False) p q ↔ _
  simp [gridAdjacent, Adjacent]

private theorem edgewise_has_walk {n : ℕ} {a : Point n} {rest : List (Point n)}
    (h : Edgewise (a :: rest)) :
    ∃ b, ∃ p : (fullGrid n).Walk a b, p.support = a :: rest := by
  induction rest generalizing a with
  | nil => exact ⟨a, .nil, rfl⟩
  | cons b rest ih =>
    change Adjacent a b ∧ Edgewise (b :: rest) at h
    obtain ⟨c, p, hp⟩ := ih h.2
    refine ⟨c, p.cons ((full_grid_adj_iff a b).mpr h.1), ?_⟩
    simp [hp]

private def sidePoint {n : ℕ} (hn : 3 ≤ n) (i : Fin 4) (j : Fin (n - 2)) : Point n :=
  let first : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let inner : Fin n := ⟨j.val + 1, by omega⟩
  match i.val with
  | 0 => (first, inner)
  | 1 => (last, inner)
  | 2 => (inner, first)
  | _ => (inner, last)

private def side {n : ℕ} (hn : 3 ≤ n) (i : Fin 4) : Finset (Point n) :=
  Finset.univ.image (sidePoint hn i)

private theorem side_card {n : ℕ} (hn : 3 ≤ n) (i : Fin 4) : (side hn i).card = n - 2 := by
  unfold side
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b h
  have hr := congrArg (fun p : Point n => p.1.val) h
  have hc := congrArg (fun p : Point n => p.2.val) h
  apply Fin.ext
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    simp [sidePoint] at hr hc <;> omega

private theorem side_is_open {n : ℕ} {hn : 3 ≤ n} {i : Fin 4} {x : Point n} (hx : x ∈ side hn i) :
    OnOpenSide n i.val x.1.val x.2.val := by
  unfold side at hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  have hj := j.isLt
  rcases four_cases i with rfl | rfl | rfl | rfl <;>
    simp [sidePoint, OnOpenSide] <;> omega

private theorem same_side_of_adjacent_open_vertices {n : ℕ} {hn : 3 ≤ n}
    {i j : Fin 4} {x y : Point n} (hx : x ∈ side hn i) (hy : y ∈ side hn j)
    (hxy : (fullGrid n).Adj x y) : i = j := by
  apply Fin.ext
  apply open_side_of_adjacent hn (side_is_open hx) (side_is_open hy)
  have h := (full_grid_adj_iff x y).mp hxy
  exact h.elim
    (fun ⟨heq, h⟩ => Or.inl ⟨congrArg Fin.val heq, h⟩)
    (fun ⟨heq, h⟩ => Or.inr ⟨congrArg Fin.val heq, h⟩)

private theorem side_has_odd_degree {n : ℕ} [DecidableRel (fullGrid n).Adj] {hn : 3 ≤ n}
    {i : Fin 4} {x : Point n} (hx : x ∈ side hn i) :
    Odd ((fullGrid n).degree x) := by
  have h := side_is_open hx
  have hr := x.1.isLt
  have hc := x.2.isLt
  rw [full_grid_degree, Nat.odd_iff]
  simp only [OnOpenSide] at h
  rcases h with h | h | h | h <;>
    split <;> split <;> split <;> split <;> omega

private theorem incident_vertices_card {V : Type} [DecidableEq V] (edges : Finset (Sym2 V)) :
    (edges.biUnion Sym2.toFinset).card ≤ 2 * edges.card := by
  induction edges using Finset.induction_on with
  | empty => simp
  | @insert e edges hm ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hm]
    have he : e.toFinset.card ≤ 2 := by rw [Sym2.card_toFinset]; split <;> omega
    have hu := Finset.card_union_le e.toFinset (edges.biUnion Sym2.toFinset)
    omega

private def touching {V : Type} [DecidableEq V] (edges : Finset (Sym2 V)) (vertices : Finset V) :
    Finset (Sym2 V) := by
  classical
  exact edges.filter (fun e => ∃ v ∈ vertices, v ∈ e)

private theorem mem_touching {V : Type} [DecidableEq V] {e : Sym2 V}
    {edges : Finset (Sym2 V)} {vertices : Finset V} :
    e ∈ touching edges vertices ↔ e ∈ edges ∧ ∃ v ∈ vertices, v ∈ e := by
  classical
  simp [touching]

private theorem unused_belongs_to_at_most_one_side {n : ℕ} [DecidableRel (fullGrid n).Adj]
    {hn : 3 ≤ n} {edges : Finset (Sym2 (Point n))} (hgrid : edges ⊆ (fullGrid n).edgeFinset)
    {i j : Fin 4} {e : Sym2 (Point n)}
    (hi : e ∈ touching edges (side hn i)) (hj : e ∈ touching edges (side hn j)) :
    i = j := by
  obtain ⟨he, x, hx, hxedge⟩ := mem_touching.mp hi
  obtain ⟨_, y, hy, hyedge⟩ := mem_touching.mp hj
  have hfull := SimpleGraph.mem_edgeFinset.mp (hgrid he)
  have samePoint {v : Point n} (hv : v ∈ side hn i) (hv' : v ∈ side hn j) : i = j :=
    Fin.ext (open_side_unique hn (side_is_open hv) (side_is_open hv'))
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : (fullGrid n).Adj u v := by rwa [← SimpleGraph.mem_edgeSet]
    simp only [Sym2.mem_iff] at hxedge hyedge
    rcases hxedge with rfl | rfl <;> rcases hyedge with rfl | rfl
    · exact samePoint hx hy
    · exact same_side_of_adjacent_open_vertices hx hy huv
    · exact same_side_of_adjacent_open_vertices hx hy huv.symm
    · exact samePoint hx hy

private def unionFour {V : Type} [DecidableEq V] (sets : Fin 4 → Finset V) : Finset V :=
  (sets 0 ∪ sets 1) ∪ (sets 2 ∪ sets 3)

private theorem union_four_card {V : Type} [DecidableEq V] (sets : Fin 4 → Finset V)
    (h : Pairwise fun i j => Disjoint (sets i) (sets j)) :
    (unionFour sets).card = (sets 0).card + (sets 1).card + (sets 2).card + (sets 3).card := by
  have h01 : Disjoint (sets 0) (sets 1) := h (by decide)
  have h23 : Disjoint (sets 2) (sets 3) := h (by decide)
  have hcross : Disjoint (sets 0 ∪ sets 1) (sets 2 ∪ sets 3) := by
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨h (by decide), h (by decide)⟩, h (by decide), h (by decide)⟩
  simp only [unionFour, Finset.card_union_of_disjoint hcross, Finset.card_union_of_disjoint h01,
    Finset.card_union_of_disjoint h23]
  omega

private theorem unused_count_from_side_covers {n removed : ℕ} (hn : 3 ≤ n)
    (excluded sideUsed : Fin 4 → ℕ)
    (hExcluded : excluded 0 + excluded 1 + excluded 2 + excluded 3 ≤ 2)
    (hUsed : sideUsed 0 + sideUsed 1 + sideUsed 2 + sideUsed 3 ≤ removed)
    (hcover : ∀ i, n - 2 ≤ 2 * sideUsed i + excluded i) :
    (if n % 2 = 0 then 2 * n - 5 else 2 * n - 4) ≤ removed := by
  by_cases he : n % 2 = 0
  · simp only [he, ite_true]
    have h0 := hcover 0
    have h1 := hcover 1
    have h2 := hcover 2
    have h3 := hcover 3
    omega
  · simp only [he, ite_false]
    have perSide (i : Fin 4) : (n - 1) / 2 ≤ sideUsed i + excluded i := by
      have h := hcover i
      omega
    have h0 := perSide 0
    have h1 := perSide 1
    have h2 := perSide 2
    have h3 := perSide 3
    omega

private theorem full_grid_walk_length_le_formula {n : ℕ} (hn : 3 ≤ n)
    {a b : Point n} {p : (fullGrid n).Walk a b} (hp : p.IsTrail) :
    p.length ≤ (4 * n ^ 2 - 8 * n + 9 + if n % 2 = 0 then 1 else 0) / 2 := by
  classical
  let unused := (fullGrid n).edgeFinset \ hp.edgesFinset
  let endpoints : Finset (Point n) := {a} ∪ {b}
  let excluded (i : Fin 4) := (side hn i).filter (· ∈ endpoints)
  let sideUsed (i : Fin 4) := touching unused (side hn i)
  have husedSub : hp.edgesFinset ⊆ (fullGrid n).edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have usedCount : hp.edgesFinset.card = p.length := SimpleGraph.Walk.length_edges p
  have hpartition : p.length + unused.card = 2 * n * (n - 1) := by
    have h := Finset.card_sdiff_add_card_eq_card husedSub
    rw [usedCount, full_grid_edge_count] at h
    exact Nat.add_comm p.length unused.card |>.trans h
  have unusedGrid : unused ⊆ (fullGrid n).edgeFinset := Finset.sdiff_subset
  have unusedDisjoint : Pairwise fun i j => Disjoint (sideUsed i) (sideUsed j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro e he hf
    exact hne (unused_belongs_to_at_most_one_side unusedGrid he hf)
  have unusedSub : unionFour sideUsed ⊆ unused := by
    intro e he
    simp only [unionFour, Finset.mem_union] at he
    rcases he with (he | he) | (he | he)
    all_goals exact (mem_touching.mp he).1
  have hSideSum := Finset.card_le_card unusedSub
  rw [union_four_card sideUsed unusedDisjoint] at hSideSum
  have excludedDisjoint : Pairwise fun i j => Disjoint (excluded i) (excluded j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro x hi hj
    have hi' : x ∈ side hn i := (Finset.mem_filter.mp hi).1
    have hj' : x ∈ side hn j := (Finset.mem_filter.mp hj).1
    exact hne (Fin.ext (open_side_unique hn (side_is_open hi') (side_is_open hj')))
  have excludedSub : unionFour excluded ⊆ endpoints := by
    intro x hx
    simp only [unionFour, Finset.mem_union] at hx
    rcases hx with (hx | hx) | (hx | hx)
    all_goals exact (Finset.mem_filter.mp hx).2
  have hExcluded := Finset.card_le_card excludedSub
  rw [union_four_card excluded excludedDisjoint] at hExcluded
  have hEndpointCard : endpoints.card ≤ 2 := by
    simpa [endpoints] using Finset.card_union_le ({a} : Finset (Point n)) {b}
  have hcover (i : Fin 4) : n - 2 ≤ 2 * (sideUsed i).card + (excluded i).card := by
    let needed := side hn i \ endpoints
    have neededCount : needed.card + (excluded i).card = n - 2 := by
      have eqFilter : needed = (side hn i).filter (· ∉ endpoints) := by
        ext x
        simp [needed]
      rw [eqFilter, ← side_card hn i]
      exact Nat.add_comm _ _ |>.trans
        (Finset.card_filter_add_card_filter_not (s := side hn i) (· ∈ endpoints))
    have neededCovered : needed ⊆ (sideUsed i).biUnion Sym2.toFinset := by
      intro x hx
      have ⟨hxside, hxnot⟩ := Finset.mem_sdiff.mp hx
      have hne : x ≠ a ∧ x ≠ b := by simpa [endpoints] using hxnot
      have hodd := side_has_odd_degree hxside
      obtain ⟨e, he, hxe⟩ := hp.exists_unused_incident_edge hne.1 hne.2 hodd
      apply Finset.mem_biUnion.mpr
      exact ⟨e, mem_touching.mpr ⟨he, x, hxside, hxe⟩, by simpa using hxe⟩
    have hc := Finset.card_le_card neededCovered
    have htwo := incident_vertices_card (sideUsed i)
    omega
  have hrem := unused_count_from_side_covers hn (fun i => (excluded i).card)
    (fun i => (sideUsed i).card) (hExcluded.trans hEndpointCard) hSideSum hcover
  exact length_upper_from_deletions hn hpartition hrem

/-- No trail in the original grid representation exceeds the predicted length. -/
theorem lengths_le_answer {n : ℕ} (hn : 2 < n) {m : ℕ} (hm : m ∈ lengths n) : m ≤ answer n := by
  obtain ⟨vs, ht, hlen⟩ := hm
  cases vs with
  | nil =>
    have hz : m = 0 := by simpa using hlen
    exact hz ▸ Nat.zero_le _
  | cons a rest =>
    obtain ⟨b, p, hsupport⟩ := edgewise_has_walk ht.1
    have hp : p.IsTrail := by
      rw [SimpleGraph.Walk.isTrail_def, ← support_edge_list, hsupport]
      exact ht.2
    have hlen' : m = p.length := by
      rw [← hsupport, SimpleGraph.Walk.length_support] at hlen
      simpa using hlen
    simpa [hlen', answer, Nat.even_iff] using full_grid_walk_length_le_formula hn hp

/-- The longest trail has exactly the length stated in A049486. -/
theorem longest_grid_trail :
    ∀ n : ℕ, 2 < n → IsGreatest (lengths n) (answer n) := by
  intro n hn
  exact ⟨answer_mem_lengths hn, fun _ hm => lengths_le_answer hn hm⟩

end GridTrail

theorem OMA.solution : type_of% @OMA.S_oeis_a049486.main := by
  exact GridTrail.longest_grid_trail
