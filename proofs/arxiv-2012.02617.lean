import OMAStatements.S_arxiv_2012_02617
import Mathlib

open OMA.S_arxiv_2012_02617 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c _ _ _ hrb _ hsum
  constructor
  · intro h k hk _
    exact h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · push_neg at hkb
      have hz : ∀ j : Fin n, b ≤ j.val → conjugate r j = 0 := by
        intro j hj
        unfold conjugate
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        have := hrb i
        omega
      have h1 : prefixSum (conjugate (n := n) r) k = ∑ j : Fin n, conjugate r j := by
        unfold prefixSum
        apply Finset.sum_filter_of_ne
        intro j _ hne
        by_contra hjk
        exact hne (hz j (by omega))
      have h2 : prefixSum c k ≤ ∑ j, c j := by
        unfold prefixSum
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      rw [h1, ← hsum]
      exact h2
