import OMAStatements.S_arxiv_2604_00124

open scoped BigOperators
open OMA.S_arxiv_2604_00124

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  constructor
  · intro L R K _ _ _ P weight f g z
    simp only [multiplyBySum, shuffle, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    have hsplit : (∑ i, z i) =
        (∑ i, z (σ (Sum.inl i))) + ∑ j, z (σ (Sum.inr j)) :=
      (Equiv.sum_comp σ z).symm.trans (Fintype.sum_sum_type (z ∘ σ))
    rw [hsplit]
    ring
  · intro ι R _ _ _ pairing d f _ hf k p hk hp hprod
    rw [map_mul] at hprod ⊢
    have hf_ne : translate p f ≠ 0 := by
      intro h
      exact hprod (by rw [h, zero_mul])
    have hsum : (translate p (∑ i, (MvPolynomial.X i : MvPolynomial ι R))).totalDegree ≤ 1 := by
      rw [map_sum]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      rw [OMA.S_arxiv_2604_00124.translate, MvPolynomial.eval₂Hom_X']
      exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
    have hdegree : (translate p f * translate p (∑ i, MvPolynomial.X i)).totalDegree ≤
        (translate p f).totalDegree + 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left hsum _)
    have hdegree_int :
        ((translate p f * translate p (∑ i, MvPolynomial.X i)).totalDegree : ℤ) ≤
        ((translate p f).totalDegree : ℤ) + 1 := by exact_mod_cast hdegree
    have hbound := hf k p hk hp hf_ne
    omega
