import OMAStatements.S_arxiv_2609_20422

/-!
Proof. Since `|M| ≤ k − 1`, some `j ∈ [1, k]` is not in `M`; take the largest one, so every
`i ∈ (j, k]` lies in `M`. The map `i ↦ i` for `i < j` and `i ↦ i − 1` for `i > j` sends `M`
injectively into `P(M) ∩ [1, k − 1]` (images below `j` and at least `j` respectively).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_20422.main := by
  intro k hk M hM h1 hMk
  have hne : (Finset.Icc 1 k \ M).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
    intro hsub
    have := Finset.card_le_card hsub
    simp only [Nat.card_Icc] at this
    omega
  set j := (Finset.Icc 1 k \ M).max' hne with hjdef
  have hjmem : j ∈ Finset.Icc 1 k \ M := Finset.max'_mem _ _
  rw [Finset.mem_sdiff, Finset.mem_Icc] at hjmem
  obtain ⟨⟨hj1, hjk⟩, hjM⟩ := hjmem
  have hjmax : ∀ i, j < i → i ≤ k → i ∈ M := by
    intro i hji hik
    by_contra hiM
    have : i ∈ Finset.Icc 1 k \ M := by
      rw [Finset.mem_sdiff, Finset.mem_Icc]; exact ⟨⟨by omega, hik⟩, hiM⟩
    have := Finset.le_max' _ _ this
    omega
  refine Finset.card_le_card_of_injOn (fun i => if i < j then i else i - 1) ?_ ?_
  · intro i hi
    have hik := Finset.mem_Icc.1 (hM hi)
    have hij : i ≠ j := fun h => hjM (h ▸ hi)
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    refine ⟨⟨i, hi, ?_⟩, ?_⟩
    · split_ifs <;> simp
    · split_ifs with h <;> omega
  · intro a ha b hb hab
    have hak := Finset.mem_Icc.1 (hM ha)
    have hbk := Finset.mem_Icc.1 (hM hb)
    have haj : a ≠ j := fun h => hjM (h ▸ ha)
    have hbj : b ≠ j := fun h => hjM (h ▸ hb)
    simp only at hab
    split_ifs at hab <;> omega
