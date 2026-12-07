import FormalConjectures.WrittenOnTheWallII.GraphConjecture13

/-! Shorter proof of `WrittenOnTheWallII.GraphConjecture13.conjecture13`. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture13.conjecture13 := by
  intro V _ _ _ G hc
  obtain ⟨x, -, hx⟩ := mem_image.mp (max'_mem (univ.image (indepNeighborsCard G)) (by simp))
  obtain ⟨a, z, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a z
  let r := G.dist a x
  let I := range (p.length + 1) \ Icc (r - 1) (r + 1)
  let T := I.image p.getVert
  have pos (i) (hi : i ∈ I) : G.dist a (p.getVert i) = i := by
    have := length_eq_dist_of_subwalk hp (p.isSubwalk_take i)
    simp [I] at hi this; omega
  have gap (y) (hy : y ∈ T) : G.dist a y + 1 < r ∨ r + 1 < G.dist a y := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; rw [pos _ hi]; simp [I] at hi; omega
  have xT : x ∉ T := fun h => by have := gap x h; omega
  have tc : T.card = I.card := card_image_of_injOn fun i hi j hj he => by
    rw [← pos i hi, ← pos j hj, he]
  have hI : _ ≤ I.card := le_card_sdiff (Icc (r - 1) (r + 1)) (range (p.length + 1))
  rw [Nat.card_Icc, card_range] at hI
  let C := insert x T
  have cg (v) (hv : v ∈ C) : v = x ∨ G.dist a v + 1 < r ∨ r + 1 < G.dist a v :=
    (mem_insert.mp hv).imp_right (gap v)
  have uq {v w} (hv : v ∈ C) (hw : w ∈ C) (he : G.dist a v = G.dist a w) : v = w := by
    rcases mem_insert.mp hv with rfl | hv <;> rcases mem_insert.mp hw with rfl | hw
    · rfl
    · have := gap w hw; omega
    · have := gap v hv; omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv; obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
      rw [pos _ hi, pos _ hj] at he; rw [he]
  obtain ⟨M, ad, ix, hM⟩ := G.exists_indepSet_finset_neighbors x
  have dj : Disjoint C M := disjoint_left.mpr fun v hv hm => by
    have := (ad _ hm).diff_dist_adj (u := a); exact (cg v hv).elim (ad _ hm).ne' (by omega)
  have bd {v w} (hv : v ∈ M) (hw : w ∈ C) (he : G.Adj v w) : G.dist a w % 2 = r % 2 := by
    have := (ad _ hv).diff_dist_adj (u := a); have := he.diff_dist_adj (u := a)
    rcases cg w hw with rfl | h | h <;> omega
  have sz : (C ∪ M).card ≤ G.largestInducedBipartiteSubgraphSize :=
    le_csSup ⟨Fintype.card V, fun _ ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩ ⟨C ∪ M,
      (induce_isBipartite_iff_exists_coloring _ _).mpr ⟨fun v =>
        if v ∈ M then 1 else if G.dist a v % 2 = r % 2 then 0 else 1, fun v hv w hw he => by
      rw [mem_union] at hv hw
      by_cases vm : v ∈ M <;> by_cases wm : w ∈ M
      · exact (ix vm wm he.ne he).elim
      · simp [vm, wm, bd vm (hw.resolve_right wm) he]
      · simp [vm, wm, bd wm (hv.resolve_right vm) he.symm]
      · have : G.dist a v ≠ G.dist a w := fun h => he.ne (uq (hv.resolve_right vm) (hw.resolve_right wm) h)
        have := he.diff_dist_adj (u := a); simp only [vm, wm, if_false]; split_ifs <;> omega⟩, rfl⟩
  rw [card_union_of_disjoint dj, card_insert_of_notMem xT, tc] at sz
  rw [b, sub_le_iff_le_add, ← hx]
  norm_cast
  omega
