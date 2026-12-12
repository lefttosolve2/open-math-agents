import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1.H2.R2 of step BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1.H2
-- Credit: @vovakirdan
/-
After choosing four perfect matchings with each edge used at most twice,
put weight 2 minus its multiplicity on each edge. Every row has sum 2.
A set of vertices is free of residual edges if every edge inside the set
was already used twice. Such a set occupying half the graph is enough
for completion: use Hall on the residual matrix, match the half to its
complement, and then use the five-cover argument of @TheBeems (the
merged R1 of this step). Every edge of residual weight two is forced.

It therefore suffices to find a packing of four matchings and to improve
a locally maximal free set below half size, allowing changes to the
packing. A maximal set already covers at least a third of all vertices.
Both remaining hypotheses concern only four matchings. The construction
of the other two is unconditional.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R2

open SimpleGraph BergeFulkersonConjecture Finset

variable {V : Type} [Fintype V]

/-- A symmetric residual multiplicity matrix with row sums two
admits a permutation of positive entries, by Hall. -/
lemma permute (r : V → V → ℕ) (sym : ∀ v w, r v w = r w v)
    (row : ∀ v, ∑ w, r v w = 2) :
    ∃ f : V → V, Function.Injective f ∧ ∀ v, 0 < r v (f v) := by
  classical
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun v w => 0 < r v w)).mp
  intro S
  let T := univ.filter (fun w => ∃ v ∈ S, 0 < r v w)
  have col (w : V) : ∑ v ∈ S, r v w ≤ 2 := by
    simp_rw [fun v => sym v w]
    exact (sum_le_sum_of_subset (subset_univ S)).trans (row w).le
  have full (v : V) (hv : v ∈ S) : ∑ w ∈ T, r v w = 2 := by
    rw [← row v]
    refine sum_subset (subset_univ _) ?_
    intro w hw out
    by_contra! h
    exact out (mem_filter.mpr ⟨hw,v,hv,Nat.pos_of_ne_zero h⟩)
  have sum : S.card*2 ≤ T.card*2 := by
    calc
      _ = ∑ _v ∈ S, (2:ℕ) := by simp
      _ = ∑ v ∈ S, ∑ w ∈ T, r v w := (sum_congr rfl full).symm
      _ = ∑ w ∈ T, ∑ v ∈ S, r v w := sum_comm
      _ ≤ ∑ _w ∈ T, 2 := sum_le_sum (fun w _ => col w)
      _ = _ := by simp
  exact Nat.le_of_mul_le_mul_right sum (by decide)

lemma only_entry [DecidableEq V] {r : V → V → ℕ} (row : ∀ v, ∑ w, r v w = 2)
    {v w z : V} (full : r v w = 2) (pos : 0 < r v z) : w = z := by
  by_contra diff
  have h := sum_le_sum_of_subset (f:=r v) (subset_univ ({w,z} : Finset V))
  rw [sum_pair diff, full, row] at h
  omega

open Classical in
lemma residual [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : IsCubic G) (M : Fin 4 → G.Subgraph)
    (pm : ∀ i, (M i).IsPerfectMatching) (q : Sym2 V → ℕ)
    (cnt : ∀ e, q e = (univ.filter fun i => e ∈ (M i).edgeSet).card)
    (cap : ∀ e ∈ G.edgeSet, q e ≤ 2) (v : V) :
    ∑ w, (if G.Adj v w then 2-q s(v,w) else 0) = 2 := by
  classical
  have inc (i : Fin 4) :
      ((G.neighborFinset v).filter fun w => (M i).Adj v w).card = 1 := by
    rw [card_eq_one_iff_existsUnique]
    obtain ⟨w, hw, unique⟩ := (Subgraph.isPerfectMatching_iff.mp (pm i)) v
    exact ⟨w, mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr ((M i).adj_sub hw),hw⟩,
      fun z hz => unique z (mem_filter.mp hz).2⟩
  have sum : ∑ w ∈ G.neighborFinset v, q s(v,w) = 4 := by
    calc
      _ = ∑ i : Fin 4, ((G.neighborFinset v).filter fun w => (M i).Adj v w).card := by
        simp only [cnt, card_filter, Subgraph.mem_edgeSet]
        rw [sum_comm]
      _ = _ := by simp [inc]
  have total : ∑ w ∈ G.neighborFinset v, (2-q s(v,w)+q s(v,w)) = 6 := by
    calc
      _ = ∑ _w ∈ G.neighborFinset v, (2:ℕ) := by
        exact sum_congr rfl fun w hw => Nat.sub_add_cancel
          (cap _ (G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw)))
      _ = _ := by simp [cub v]
  rw [sum_add_distrib, sum] at total
  rw [← sum_filter, ← G.neighborFinset_eq_filter]
  omega

variable [DecidableEq V]

/-- At the half-size threshold the injective image of A fills the
entire complement. Full residual entries are forced into the matching. -/
lemma matching_of_half (G : SimpleGraph V) (r : V → V → ℕ)
    (sym : ∀ v w, r v w = r w v) (row : ∀ v, ∑ w, r v w = 2)
    (supp : ∀ v w, 0 < r v w → G.Adj v w)
    (A : Finset V) (free : ∀ v ∈ A, ∀ w ∈ A, r v w = 0)
    (size : Fintype.card V ≤ 2*A.card) :
    ∃ S : G.Subgraph, S.IsPerfectMatching ∧
      (∀ v w, S.Adj v w → 0 < r v w) ∧ (∀ v w, r v w = 2 → S.Adj v w) := by
  classical
  obtain ⟨f,inj,pos⟩ := permute r sym row
  have out (v) (hv : v ∈ A) : f v ∉ A :=
    fun h => (pos v).ne' (free v hv _ h)
  have covers : A.image f = Aᶜ := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact mem_compl.mpr (out w hw)
    · rw [card_image_of_injective _ inj, card_compl]
      omega
  let S : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => (v ∈ A ∧ f v = w) ∨ (w ∈ A ∧ f w = v)
      adj_sub := by
        intro v w h
        rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact supp _ _ (pos _)
        · exact (supp _ _ (pos _)).symm
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => h.symm⟩ }
  have pm : S.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    by_cases h : v ∈ A
    · refine ⟨f v, Or.inl ⟨h,rfl⟩, ?_⟩
      intro z hz
      rcases hz with ⟨_,e⟩ | ⟨hz,e⟩
      · exact e.symm
      · exact (out z hz (e.symm ▸ h)).elim
    · have h' : v ∈ A.image f := covers.symm ▸ mem_compl.mpr h
      obtain ⟨w, hw, e⟩ := mem_image.mp h'
      refine ⟨w, Or.inr ⟨hw,e⟩, ?_⟩
      intro z hz
      rcases hz with ⟨bad,_⟩ | ⟨_,eq⟩
      · exact (h bad).elim
      · exact inj (eq.trans e.symm)
  have present (v w) (h : S.Adj v w) : 0 < r v w := by
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact pos _
    · rw [sym]; exact pos _
  refine ⟨S,pm,present,?_⟩
  intro v w full
  obtain ⟨z,hz,_⟩ := Subgraph.isPerfectMatching_iff.mp pm v
  rwa [only_entry row full (present _ _ hz)]

-- Completion of a five-cover, from the merged R1 of this step by @TheBeems.
open Classical in
private theorem fromFiveCover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : IsCubic G)
    (M : Fin 5 → G.Subgraph) (hM : ∀ i, (M i).IsPerfectMatching)
    (hcount : ∀ e ∈ G.edgeSet,
      1 ≤ (univ.filter fun i => e ∈ (M i).edgeSet).card ∧
      (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2) :
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N := by
  let q : Sym2 V → ℕ := fun e => (univ.filter fun i => e ∈ (M i).edgeSet).card
  have hbounds (e : Sym2 V) (he : e ∈ G.edgeSet) : 1 ≤ q e ∧ q e ≤ 2 :=
    hcount e he
  let S : G.Subgraph :=
    { verts := Set.univ
      Adj := fun v w => G.Adj v w ∧ q s(v, w) = 1
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro v w h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap (a := w) (b := v), h.2]⟩⟩ }
  have incidenceCount (v : V) (i : Fin 5) :
      ((G.neighborFinset v).filter fun w => (M i).Adj v w).card = 1 := by
    rw [Finset.card_eq_one_iff_existsUnique]
    obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp (hM i)) v
    refine ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v w).mpr ((M i).adj_sub hw), hw⟩, ?_⟩
    intro z hz
    exact huniq z (Finset.mem_filter.mp hz).2
  have rowSum (v : V) : (∑ w ∈ G.neighborFinset v, q s(v, w)) = 5 := by
    calc
      (∑ w ∈ G.neighborFinset v, q s(v, w)) =
          ∑ i : Fin 5, ((G.neighborFinset v).filter fun w => (M i).Adj v w).card := by
        simp only [q, Finset.card_filter, Subgraph.mem_edgeSet]
        rw [Finset.sum_comm]
      _ = 5 := by simp [incidenceCount]
  have hS : S.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    let found := (G.neighborFinset v).filter fun w => q s(v, w) = 1
    have hsum : (∑ w ∈ G.neighborFinset v,
        (q s(v, w) + if q s(v, w) = 1 then 1 else 0)) = 2 * (G.neighborFinset v).card := by
      calc
        _ = ∑ w ∈ G.neighborFinset v, (2 : ℕ) := by
          apply Finset.sum_congr rfl
          intro w hw
          have he : s(v, w) ∈ G.edgeSet :=
            G.mem_edgeSet.mpr ((G.mem_neighborFinset v w).mp hw)
          obtain ⟨lo, hi⟩ := hbounds _ he
          split <;> omega
        _ = _ := by simp [Nat.mul_comm]
    have hfound : found.card = 1 := by
      rw [Finset.sum_add_distrib, rowSum, ← Finset.card_filter,
        G.card_neighborFinset_eq_degree v, hcubic v] at hsum
      change 5 + found.card = 2 * 3 at hsum
      omega
    have hmembers (w : V) : w ∈ found ↔ S.Adj v w := by
      simp [found, S, G.mem_neighborFinset]
    obtain ⟨w, hw, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp hfound
    exact ⟨w, (hmembers w).mp hw, fun z hz => huniq z ((hmembers z).mpr hz)⟩
  have hSedge : ∀ e ∈ G.edgeSet, e ∈ S.edgeSet ↔ q e = 1 := by
    refine Sym2.ind (fun v w => ?_)
    intro he
    change G.Adj v w ∧ q s(v, w) = 1 ↔ q s(v, w) = 1
    exact and_iff_right (G.mem_edgeSet.mp he)
  let N : Fin 6 → G.Subgraph := Fin.snoc M S
  refine ⟨N, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hlast : N (Fin.last 5) = S :=
        Fin.snoc_last (α := fun _ : Fin 6 => G.Subgraph) (x := S) (p := M)
      rw [hlast]
      exact hS
    · simpa [N] using hM j
  · intro e he
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [N, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.card_filter]
    change q e + (if e ∈ S.edgeSet then 1 else 0) = 2
    rw [hSedge e he]
    obtain ⟨lo, hi⟩ := hbounds e he
    split <;> omega


open Classical in
theorem complete_four (G : SimpleGraph V) [DecidableRel G.Adj]
    (cub : IsCubic G) (M : Fin 4 → G.Subgraph)
    (pm : ∀ i, (M i).IsPerfectMatching)
    (cap : ∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2)
    (A : Finset V) (size : Fintype.card V ≤ 2*A.card)
    (sat : ∀ v ∈ A, ∀ w ∈ A, G.Adj v w →
      (univ.filter fun i => s(v,w) ∈ (M i).edgeSet).card = 2) :
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N := by
  let q := fun e => (univ.filter fun i => e ∈ (M i).edgeSet).card
  let r := fun v w => if G.Adj v w then 2-q s(v,w) else 0
  have row : ∀ v, ∑ w, r v w = 2 := residual G cub M pm q (fun _ => rfl) cap
  have sym (v w) : r v w = r w v := by
    unfold r
    rw [Sym2.eq_swap (a:=v) (b:=w)]
    split <;> split <;> first | rfl | solve_by_elim [SimpleGraph.Adj.symm]
  have supp (v w) (h : 0 < r v w) : G.Adj v w := by
    by_contra ne
    simp [r,ne] at h
  have free : ∀ v ∈ A, ∀ w ∈ A, r v w = 0 := by
    intro v hv w hw
    unfold r
    split
    · rename_i edge
      rw [show q s(v,w) = 2 from sat _ hv _ hw edge]
    · rfl
  obtain ⟨S,hs,valid,forced⟩ := matching_of_half G r sym row supp A free size
  let N : Fin 5 → G.Subgraph := Fin.snoc M S
  apply fromFiveCover G cub N
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hlast : N (Fin.last 4) = S :=
        Fin.snoc_last (α := fun _ : Fin 5 => G.Subgraph) (x := S) (p := M)
      rw [hlast]
      exact hs
    · simpa [N] using pm j
  · refine Sym2.ind fun v w => ?_
    intro edge
    have vw := G.mem_edgeSet.mp edge
    have hq : q s(v,w) ≤ 2 := cap _ edge
    have re : r v w = 2 - q s(v,w) := if_pos vw
    have cnt : (univ.filter fun i => s(v,w) ∈ (N i).edgeSet).card =
        q s(v,w) + if S.Adj v w then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc]
      simp only [N, Fin.snoc_castSucc, Fin.snoc_last, Subgraph.mem_edgeSet, q, card_filter]
    rw [cnt]
    split
    · rename_i hit
      have := valid _ _ hit
      omega
    · rename_i no
      have := mt (forced v w) no
      omega

lemma maximal_size (r : V → V → ℕ) (row : ∀ v, ∑ w, r v w = 2)
    (A : Finset V) (dom : ∀ w ∉ A, ∃ v ∈ A, 0 < r v w) :
    Fintype.card V ≤ 3*A.card := by
  let D := fun v => univ.filter (fun w => 0 < r v w)
  have size (v : V) : (D v).card ≤ 2 := by
    calc
      _ = ∑ _w ∈ D v, (1:ℕ) := by simp
      _ ≤ ∑ w ∈ D v, r v w := sum_le_sum (fun w hw => (mem_filter.mp hw).2)
      _ ≤ ∑ w, r v w := sum_le_sum_of_subset (subset_univ _)
      _ = _ := row v
  have cover : (univ : Finset V) ⊆ A.biUnion (fun v => insert v (D v)) := by
    intro w _
    by_cases hw : w ∈ A
    · exact mem_biUnion.mpr ⟨w,hw,mem_insert_self _ _⟩
    obtain ⟨v,hv,hit⟩ := dom w hw
    exact mem_biUnion.mpr ⟨v,hv,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hit⟩)⟩
  rw [← card_univ]
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _v ∈ A, (3:ℕ) := sum_le_sum fun v _ => (card_insert_le _ _).trans (by have := size v; omega)
    _ = _ := by simp [Nat.mul_comm]

open Classical in
/-- Existence of a partial packing. Edges may be completely uncovered. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin (2*m))) [DecidableRel G.Adj],
    3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    ∃ M : Fin 4 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2

open Classical in
/-- Escape a locally maximal packing below the half-size threshold.
A new packing need not contain the old set or preserve its matchings. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin (2*m))) [DecidableRel G.Adj],
    3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    let valid := fun A : Finset (Fin (2*m)) =>
      ∃ M : Fin 4 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        (∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2) ∧
        ∀ v ∈ A, ∀ w ∈ A, G.Adj v w →
          (univ.filter fun i => s(v,w) ∈ (M i).edgeSet).card = 2
    ∀ A : Finset (Fin (2*m)), valid A → 2*m ≤ 3*A.card → A.card < m →
      (∀ w ∉ A, ¬ valid (insert w A)) → ∃ B, valid B ∧ A.card < B.card

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1.H2 := by
  classical
  intro start improve m G _ hm conn cub br nc
  let valid := fun A : Finset (Fin (2*m)) =>
    ∃ M : Fin 4 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      (∀ e ∈ G.edgeSet, (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2) ∧
      ∀ v ∈ A, ∀ w ∈ A, G.Adj v w →
        (univ.filter fun i => s(v,w) ∈ (M i).edgeSet).card = 2
  obtain ⟨M₀,p₀,c₀⟩ := start m G hm conn cub br nc
  have empty : valid ∅ := ⟨M₀,p₀,c₀,by simp⟩
  let options := univ.filter valid
  have ex : options.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  obtain ⟨A,ha,best⟩ := options.exists_max_image Finset.card ex
  have va := (mem_filter.mp ha).2
  obtain ⟨M,pm,cap,sat⟩ := va
  have opt (B) (v : valid B) : B.card ≤ A.card :=
    best B (mem_filter.mpr ⟨mem_univ _,v⟩)
  have no (w) (out : w ∉ A) : ¬ valid (insert w A) := by
    intro ok
    have := opt _ ok
    rw [card_insert_of_notMem out] at this
    omega
  by_cases size : m ≤ A.card
  · exact complete_four G cub M pm cap A (by rw [Fintype.card_fin]; omega) sat
  let q := fun e => (univ.filter fun i => e ∈ (M i).edgeSet).card
  let r := fun v w => if G.Adj v w then 2-q s(v,w) else 0
  have row : ∀ v, ∑ w, r v w = 2 := residual G cub M pm q (fun _ => rfl) cap
  have dom (w) (out : w ∉ A) : ∃ v ∈ A, 0 < r v w := by
    by_contra! h
    apply no w out
    have join (v) (hv : v ∈ A) (adj : G.Adj v w) : q s(v,w) = 2 := by
      have zero := h v hv
      unfold r at zero
      rw [if_pos adj] at zero
      have hq : q s(v,w) ≤ 2 := cap _ (G.mem_edgeSet.mpr adj)
      omega
    refine ⟨M,pm,cap,?_⟩
    intro u hu v hv edge
    change q s(u,v) = 2
    rcases mem_insert.mp hu with rfl|au <;> rcases mem_insert.mp hv with rfl|av
    · exact (edge.ne rfl).elim
    · rw [Sym2.eq_swap]
      exact join v av edge.symm
    · exact join _ au edge
    · exact sat _ au _ av edge
  have bound := maximal_size r row A dom
  rw [Fintype.card_fin] at bound
  obtain ⟨B,hB,lt⟩ := improve m G hm conn cub br nc A
    ⟨M,pm,cap,sat⟩ bound (by omega) no
  exact (lt.not_ge (opt B hB)).elim

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R2
