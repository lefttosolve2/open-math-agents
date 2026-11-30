import OMAStatements.S_arxiv_2302_00760

private theorem unique_closer {V : Type} {G : SimpleGraph V}
    (tree : G.IsTree) (root child parent other : V)
    (hp : G.Adj child parent) (hq : G.Adj child other)
    (hdp : G.dist parent root + 1 = G.dist child root)
    (hdq : G.dist other root + 1 = G.dist child root) :
    parent = other := by
  obtain ⟨p, hpDist⟩ := tree.connected.exists_walk_length_eq_dist parent root
  obtain ⟨q, hqDist⟩ := tree.connected.exists_walk_length_eq_dist other root
  have pDist : (p.cons hp).length = G.dist child root := by simpa [hpDist] using hdp
  have qDist : (q.cons hq).length = G.dist child root := by simpa [hqDist] using hdq
  have h := (tree.existsUnique_path child root).unique
    ((p.cons hp).isPath_of_length_eq_dist pDist) ((q.cons hq).isPath_of_length_eq_dist qDist)
  simpa only [SimpleGraph.Walk.snd_cons] using congrArg SimpleGraph.Walk.snd h

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_00760.main := by
  intro V _ G _ d hd tree regular J hJ
  classical
  obtain ⟨root, hroot⟩ := hJ
  let children (u : V) := (G.neighborFinset u).filter
    (fun v => G.dist v root = G.dist u root + 1)
  have childrenSubset (u : V) : children u ⊆ G.neighborFinset u := Finset.filter_subset _ _
  have bound (u : V) : d - 1 ≤ (children u).card := by
    let rest := (G.neighborFinset u).filter (fun v => G.dist v root ≠ G.dist u root + 1)
    have restCard : rest.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have aa : G.Adj u a := (G.mem_neighborFinset u a).mp (Finset.mem_filter.mp ha).1
      have ab : G.Adj u b := (G.mem_neighborFinset u b).mp (Finset.mem_filter.mp hb).1
      have depth {v : V} (h : G.Adj u v) (hn : G.dist v root ≠ G.dist u root + 1) :
          G.dist v root + 1 = G.dist u root := by
        rcases tree.dist_eq_dist_add_one_of_adj root h with h | h
        · simpa [G.dist_comm (u := root) (v := u), G.dist_comm (u := root) (v := v)] using h.symm
        · exact (hn (by simpa [G.dist_comm (u := root) (v := u), G.dist_comm (u := root) (v := v)] using h)).elim
      exact unique_closer tree root u a b aa ab
        (depth aa (Finset.mem_filter.mp ha).2) (depth ab (Finset.mem_filter.mp hb).2)
    have split := Finset.card_filter_add_card_filter_not
      (s := G.neighborFinset u) (fun v => G.dist v root = G.dist u root + 1)
    change (children u).card + rest.card = (G.neighborFinset u).card at split
    rw [SimpleGraph.card_neighborFinset_eq_degree, regular] at split
    omega
  have rootCard : (children root).card = d := by
    have hr : children root = G.neighborFinset root := by
      apply Finset.filter_true_of_mem
      intro v hv
      simpa [G.dist_comm (u := v) (v := root)] using
        (SimpleGraph.dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset root v).mp hv))
    rw [hr, SimpleGraph.card_neighborFinset_eq_degree, regular]
  have disj : (↑J : Set V).PairwiseDisjoint children := by
    intro u _ v _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨hu, hdu⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv, hdv⟩ := Finset.mem_filter.mp hx'
    exact hne (unique_closer tree root x u v ((G.mem_neighborFinset u x).mp hu).symm
      ((G.mem_neighborFinset v x).mp hv).symm hdu.symm hdv.symm)
  have leSum : (∑ u ∈ J, ((d - 1) + (if u = root then 1 else 0))) ≤
      ∑ u ∈ J, (children u).card := by
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : u = root
    · subst u
      rw [if_pos rfl, rootCard]
      omega
    · simpa [hu] using bound u
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq',
    if_pos hroot, ← Finset.card_biUnion disj] at leSum
  have sub : J.biUnion children ⊆ J.biUnion (fun u => G.neighborFinset u) := by
    intro x hx
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨u, hu, childrenSubset u hxu⟩
  simpa [Nat.mul_comm, Nat.add_comm] using leSum.trans (Finset.card_le_card sub)
