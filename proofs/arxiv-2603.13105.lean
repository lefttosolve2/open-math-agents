import OMAStatements.S_arxiv_2603_13105

open OMA.S_arxiv_2603_13105 in
open scoped Nat in
theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  intro V _ r free hr remaining
  classical
  unfold removalCoeff
  have hsumF : ∀ g : V →₀ ℕ, (g.sum fun _ m => m) = ∑ v, g v := fun g =>
    Finsupp.sum_fintype _ _ (by simp)
  by_cases h0 : remaining = 0
  · subst h0
    rw [if_pos (by simp), if_pos rfl, tsub_zero, MvPolynomial.coeff_sum_X_pow_of_fintype,
      hsumF, ← hr, if_pos rfl, Nat.cast_id,
      Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    unfold Nat.multinomial
    rw [← hr]
  · rw [if_neg h0]
    by_cases hle : remaining ≤ free
    · have hne : ∑ v, (free - remaining) v ≠ r := by
        intro heq
        apply h0
        have hsplit : ∑ v, (free - remaining) v + ∑ v, remaining v = ∑ v, free v := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [Finsupp.tsub_apply, tsub_add_cancel_of_le (hle v)]
        have hrem : ∑ v, remaining v = 0 := by omega
        ext v
        have := (Finset.sum_eq_zero_iff.1 hrem) v (Finset.mem_univ v)
        simpa using this
      rw [if_pos hle, MvPolynomial.coeff_sum_X_pow_of_fintype, hsumF, if_neg hne]
      rfl
    · rw [if_neg hle]
