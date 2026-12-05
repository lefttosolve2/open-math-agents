import OMAStatements.S_arxiv_2012_02617
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c hm hn hrn hrb hc hsum
  constructor
  · intro h k hk _
    exact h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · push_neg at hkb
      have h1 : OMA.S_arxiv_2012_02617.prefixSum c k ≤ ∑ j, c j := by
        unfold OMA.S_arxiv_2012_02617.prefixSum
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have h2 : OMA.S_arxiv_2012_02617.prefixSum
          (OMA.S_arxiv_2012_02617.conjugate (n := n) r) k
          = ∑ j : Fin n, OMA.S_arxiv_2012_02617.conjugate r j := by
        unfold OMA.S_arxiv_2012_02617.prefixSum
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs with hj
        · rfl
        · unfold OMA.S_arxiv_2012_02617.conjugate
          rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _
          have := hrb i
          omega
      omega
