import OMAStatements.S_arxiv_2012_02617

open OMA.S_arxiv_2012_02617

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_02617.main := by
  intro m n b r c _ _ _ hr _ htotal
  constructor
  · exact fun h k hk _ => h k hk
  · intro h k hk
    by_cases hkb : k ≤ b
    · exact h k hk hkb
    · unfold prefixSum
      rw [show (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), conjugate r j) =
          ∑ j : Fin n, conjugate r j from by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        have hjk : k ≤ j.val := Nat.le_of_not_gt (fun hjk => hj (by simp [hjk]))
        unfold conjugate
        have he : Finset.univ.filter (fun i : Fin m => j.val < r i) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun i _ =>
            Nat.not_lt_of_ge ((hr i).trans ((Nat.le_of_lt (Nat.lt_of_not_ge hkb)).trans hjk))
        rw [he, Finset.card_empty]]
      rw [← htotal]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
