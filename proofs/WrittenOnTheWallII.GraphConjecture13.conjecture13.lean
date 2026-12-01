import FormalConjectures.WrittenOnTheWallII.GraphConjecture13

open SimpleGraph Finset

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture13.conjecture13 := by
  intro V _ _ _ G hc
  classical
  let vl := univ.image fun v => G.indepNeighborsCard v
  have hn : vl.Nonempty := by simp [vl]
  set maxL := vl.max' hn
  obtain ⟨x, -, hx⟩ := mem_image.1 (vl.max'_mem hn)
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  let r := G.dist a x
  let I := range (p.length + 1) \ Icc (r - 1) (r + 1)
  let T := I.image p.getVert
  have pos i (hi : i ∈ I) : G.dist a (p.getVert i) = i := by
    have hle : i ≤ p.length := by simp [I] at hi; omega
    simpa [Walk.take_length, Nat.min_eq_left hle] using
      (length_eq_dist_of_subwalk hp (p.isSubwalk_take i)).symm
  have gap y (hy : y ∈ T) : G.dist a y + 1 < r ∨ r + 1 < G.dist a y := by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy; rw [pos _ hi]; simp [I] at hi; omega
  let C := insert x T
  have cg v (hv : v ∈ C) : v = x ∨ G.dist a v + 1 < r ∨ r + 1 < G.dist a v :=
    (mem_insert.1 hv).imp_right (gap v)
  have uq {v w} (hv : v ∈ C) (hw : w ∈ C) (he : G.dist a v = G.dist a w) : v = w := by
    rcases mem_insert.1 hv with rfl | hv <;> rcases mem_insert.1 hw with rfl | hw
    · rfl
    · have := gap w hw; omega
    · have := gap v hv; omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hv; obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
      rw [pos _ hi, pos _ hj] at he; rw [he]
  obtain ⟨N, hN⟩ := (G.induce (G.neighborSet x)).exists_isNIndepSet_indepNum
  let M := N.map ⟨_, Subtype.val_injective⟩
  have ad {v} (hv : v ∈ M) : G.Adj x v := by obtain ⟨y, -, rfl⟩ := mem_map.1 hv; exact y.2
  have dj : Disjoint C M := disjoint_left.2 fun v hv hm => by
    have he := ad hm; have := he.diff_dist_adj (u := a)
    rcases cg v hv with rfl | _ | _
    · exact he.ne rfl
    all_goals omega
  let col (v : V) : Fin 2 := if v ∈ M then 1 else if G.dist a v % 2 = r % 2 then 0 else 1
  have bp : (G.induce (↑(C ∪ M) : Set V)).IsBipartite :=
    (induce_isBipartite_iff_exists_coloring _ _).2 ⟨col, fun v hv w hw he => by
      have bd {u z} (hu : u ∈ M) (hz : z ∈ C) (h : G.Adj u z) : G.dist a z % 2 = r % 2 := by
        have := (ad hu).diff_dist_adj (u := a); have := h.diff_dist_adj (u := a)
        rcases cg z hz with rfl | _ | _ <;> omega
      by_cases vm : v ∈ M <;> by_cases wm : w ∈ M
      · obtain ⟨u, hu, rfl⟩ := mem_map.1 vm; obtain ⟨z, hz, rfl⟩ := mem_map.1 wm
        exact (hN.isIndepSet hu hz (Subtype.ext_iff.not.2 he.ne) he).elim
      · simp [col, vm, wm, bd vm ((mem_union.1 hw).resolve_right wm) he]
      · simp [col, vm, wm, bd wm ((mem_union.1 hv).resolve_right vm) he.symm]
      · have := mt (uq ((mem_union.1 hv).resolve_right vm) ((mem_union.1 hw).resolve_right wm)) he.ne
        have := he.diff_dist_adj (u := a); simp only [col, vm, wm, if_false]; split_ifs <;> omega⟩
  have sz : #(C ∪ M) ≤ G.largestInducedBipartiteSubgraphSize :=
    le_csSup ⟨_, fun _ ⟨s, _, hs⟩ => hs ▸ s.card_le_univ⟩ ⟨_, bp, rfl⟩
  have hI := le_card_sdiff (Icc (r - 1) (r + 1)) (range (p.length + 1))
  rw [Nat.card_Icc, card_range] at hI; change _ ≤ #I at hI
  have hM : #M = maxL := (show #M = G.indepNeighborsCard x by simpa [M, indepNeighborsCard] using hN.card_eq).trans hx
  rw [card_union_of_disjoint dj, card_insert_of_notMem fun h => by have := gap x h; omega,
    card_image_of_injOn fun i hi j hj e => by simpa [pos i hi, pos j hj] using congrArg (G.dist a) e, hM] at sz
  unfold SimpleGraph.b; exact sub_le_iff_le_add'.2 (mod_cast by dsimp [maxL] at sz ⊢; omega)
