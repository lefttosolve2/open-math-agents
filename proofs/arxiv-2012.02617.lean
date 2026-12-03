import OMAStatements.S_arxiv_2012_02617

open OMA.S_arxiv_2012_02617 Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c _ _ _ hr _ htotal
  constructor
  · exact fun h k hk _ => h k hk
  · intro h k hk
    by_cases hb : k ≤ b
    · exact h k hk hb
    · have hz (j : Fin n) (hj : ¬ j.val < k) : conjugate r j = 0 := by
        unfold conjugate
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro i _ hir
        have hi := hr i
        omega
      have hs : prefixSum (conjugate (n := n) r) k = ∑ j : Fin n, conjugate r j := by
        unfold prefixSum
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        split
        · rfl
        · exact (hz j (by assumption)).symm
      rw [hs, ← htotal]
      unfold prefixSum
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
