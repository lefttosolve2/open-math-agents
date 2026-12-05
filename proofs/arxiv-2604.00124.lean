import OMAStatements.S_arxiv_2604_00124

namespace OMA.P_arxiv_2604_00124
open OMA.S_arxiv_2604_00124

open scoped BigOperators

theorem solution :
    (∀ {L R K : Type*} [Fintype L] [Fintype R] [Field K]
      (P : Finset (Equiv.Perm (L ⊕ R))) (weight : (L ⊕ R → K) → K)
      (f : (L → K) → K) (g : (R → K) → K) (z : L ⊕ R → K),
      multiplyBySum (shuffle P weight f g) z =
        shuffle P weight (multiplyBySum f) g z + shuffle P weight f (multiplyBySum g) z) ∧
    (∀ {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R] (pairing : ι → ι → ℤ) (d : ℤ)
      (f : MvPolynomial ι R), 1 ≤ d → inFiltration pairing d f →
        inFiltration pairing (d + 2) (f * ∑ i, MvPolynomial.X i)) := by
  constructor
  · intro L R K _ _ _ P weight f g z
    unfold multiplyBySum shuffle
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hsum : ∑ i : L ⊕ R, z i =
        (∑ i : L, z (σ (Sum.inl i))) + ∑ j : R, z (σ (Sum.inr j)) := by
      rw [← Equiv.sum_comp σ z, Fintype.sum_sum_type]
    rw [hsum]
    ring
  · intro ι R _ _ _ pairing d f _ hf k p hk hsurj hne
    rw [map_mul] at hne ⊢
    have hfne : translate p f ≠ 0 := left_ne_zero_of_mul hne
    have hdeg_sum : (translate p (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι R))).totalDegree ≤ 1 := by
      rw [map_sum]
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      refine Finset.sup_le fun i _ => ?_
      unfold S_arxiv_2604_00124.translate
      rw [MvPolynomial.eval₂Hom_X']
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      exact max_le (Nat.zero_le 1) le_rfl
    have hdeg_mul : (translate p f * translate p (∑ i : ι, MvPolynomial.X i)).totalDegree ≤
        (translate p f).totalDegree + 1 :=
      le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left hdeg_sum _)
    have hbound := hf k p hk hsurj hfne
    have hcast : ((translate p f * translate p (∑ i : ι, MvPolynomial.X i)).totalDegree : ℤ) ≤
        ((translate p f).totalDegree : ℤ) + 1 := by
      exact_mod_cast hdeg_mul
    linarith

end OMA.P_arxiv_2604_00124

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := OMA.P_arxiv_2604_00124.solution
