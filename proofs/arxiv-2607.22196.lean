import OMAStatements.S_arxiv_2607_22196

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  classical
  intro X F
  let U (n : ℕ) := (Finset.range n).biUnion F
  let D (n : ℕ) := F n \ U n
  have fresh_infinite : Set.Infinite {n | (D n).Nonempty} := by
    intro hfinite
    obtain ⟨b, hb⟩ := hfinite.bddAbove
    have contained (n : ℕ) : F n ⊆ U (b + 1) := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro x hx
        by_cases hn : n ≤ b
        · exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega), hx⟩
        · by_cases hu : x ∈ U n
          · obtain ⟨m, hm, hxm⟩ := Finset.mem_biUnion.mp hu
            exact ih m (Finset.mem_range.mp hm) hxm
          · exact (hn (hb (show n ∈ {n | (D n).Nonempty} from
                ⟨x, Finset.mem_sdiff.mpr ⟨hx, hu⟩⟩))).elim
    exact (Set.infinite_range_of_injective F.injective)
      ((U (b + 1)).powerset.finite_toSet.subset (by
        rintro _ ⟨n, rfl⟩
        exact Finset.mem_powerset.mpr (contained n)))
  let e := Set.Infinite.natEmbedding _ fresh_infinite
  refine ⟨fun n => D (e n).val, fun n => (e n).property, ?_⟩
  have ordered {n m : ℕ} (hnm : n < m) : Disjoint (D n) (D m) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hx, _⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_sdiff.mp hy).2
      (Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr hnm, hx⟩)
  intro n m hnm
  have hne : (e n).val ≠ (e m).val := fun h => hnm (e.injective (Subtype.ext h))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered h
  · exact (ordered h).symm
