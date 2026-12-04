import OMAStatements.S_arxiv_2603_13105

-- Credit: @AgenticEdge-CA
open scoped BigOperators Nat
open OMA.S_arxiv_2603_13105

private theorem profile_sum {V : Type} [Fintype V] (d : V →₀ ℕ) :
    d.sum (fun _ m => m) = ∑ v, d v :=
  Finsupp.sum_fintype d _ (fun _ => rfl)

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  classical
  intro V inst r free hr remaining
  by_cases hz : remaining = 0
  · subst remaining
    simp only [removalCoeff, zero_le, tsub_zero]
    rw [MvPolynomial.coeff_sum_X_pow_of_fintype, profile_sum, ← hr, if_pos rfl,
      Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ free.support)]
    simp [Nat.multinomial, ← hr]
  · rw [if_neg hz, removalCoeff]
    by_cases hle : remaining ≤ free
    · rw [if_pos hle, MvPolynomial.coeff_sum_X_pow_of_fintype, profile_sum]
      have hnonzero : ∃ v, remaining v ≠ 0 := by
        by_contra! h
        exact hz (Finsupp.ext fun v => by simpa using h v)
      obtain ⟨v, hv⟩ := hnonzero
      have hlt : (∑ i, (free - remaining) i) < r := by
        rw [hr]
        apply Finset.sum_lt_sum
        · intro i _
          rw [Finsupp.tsub_apply]
          exact Nat.sub_le _ _
        · refine ⟨v, Finset.mem_univ v, ?_⟩
          have hvle : remaining v ≤ free v := hle v
          rw [Finsupp.tsub_apply]
          omega
      rw [if_neg hlt.ne]
      rfl
    · rw [if_neg hle]
