import OMAStatements.S_arxiv_2604_00124

open OMA.S_arxiv_2604_00124 in
open scoped BigOperators in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  constructor
  · intro L R K _ _ _ P weight f g z
    unfold multiplyBySum shuffle
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsum : (∑ i : L ⊕ R, z i) =
        (∑ i : L, z (σ (Sum.inl i))) + (∑ j : R, z (σ (Sum.inr j))) := by
      rw [← Equiv.sum_comp σ z, Fintype.sum_sum_type]
    rw [hsum]
    ring
  · intro ι R _ _ _ pairing d f _ hf k p hk hsurj hne
    have hmap : translate p (f * ∑ i, MvPolynomial.X i) =
        translate p f * ∑ i, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X (p i)) := by
      rw [map_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [OMA.S_arxiv_2604_00124.translate]
    have hne_f : translate p f ≠ 0 := by
      intro h0
      apply hne
      rw [hmap, h0, zero_mul]
    have hdeg_sum :
        (∑ i : ι, (MvPolynomial.C (MvPolynomial.X i : MvPolynomial ι R) +
          MvPolynomial.X (p i) : MvPolynomial (Fin k) (MvPolynomial ι R))).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      refine Finset.sup_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      refine max_le ?_ ?_
      · simp
      · simp [MvPolynomial.totalDegree_X]
    have hdeg_mul : (translate p (f * ∑ i, MvPolynomial.X i)).totalDegree ≤
        (translate p f).totalDegree + 1 := by
      rw [hmap]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left hdeg_sum _)
    have hbase := hf k p hk hsurj hne_f
    omega
