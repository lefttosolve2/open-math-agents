import OMAStatements.S_arxiv_2012_02617

namespace OMA.P_arxiv_2012_02617

open OMA.S_arxiv_2012_02617

theorem solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c _ _ _ hrb _ hsum
  constructor
  · intro h k hk _
    exact h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · have hbk : b ≤ k := by omega
      have hconj_zero : ∀ j : Fin n, b ≤ j.val → conjugate r j = 0 := by
        intro j hbj
        simp only [conjugate, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have := hrb i
        omega
      have hconj_eq : prefixSum (conjugate (n := n) r) k = ∑ j : Fin n, conjugate r j := by
        unfold prefixSum
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
        exact hconj_zero j (le_trans hbk hj)
      rw [hconj_eq, ← hsum]
      unfold prefixSum
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

end OMA.P_arxiv_2012_02617

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main :=
  OMA.P_arxiv_2012_02617.solution
