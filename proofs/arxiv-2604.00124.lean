import OMAStatements.S_arxiv_2604_00124
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  refine ⟨?_, ?_⟩
  · intro L R K _ _ _ P weight f g z
    simp only [OMA.S_arxiv_2604_00124.multiplyBySum, OMA.S_arxiv_2604_00124.shuffle]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro σ _
    have hS : ∑ i, z i = (∑ l : L, z (σ (Sum.inl l))) + ∑ r : R, z (σ (Sum.inr r)) := by
      rw [← Equiv.sum_comp σ z, Fintype.sum_sum_type]
    rw [hS]
    ring
  · intro ι R _ _ _ pairing d f hd hf k p hk hp hne
    have hne' : OMA.S_arxiv_2604_00124.translate p f ≠ 0 :=
      fun h => hne (by rw [map_mul, h, zero_mul])
    have H := hf k p hk hp hne'
    have h1 : (OMA.S_arxiv_2604_00124.translate p
        (∑ i, MvPolynomial.X i : MvPolynomial ι R)).totalDegree ≤ 1 := by
      rw [map_sum]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      have hX : OMA.S_arxiv_2604_00124.translate p (MvPolynomial.X i : MvPolynomial ι R)
          = MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X (p i) := by
        unfold OMA.S_arxiv_2604_00124.translate
        exact MvPolynomial.eval₂Hom_X' _ _ i
      rw [hX]
      refine (MvPolynomial.totalDegree_add _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      simp
    have hdeg : (OMA.S_arxiv_2604_00124.translate p
        (f * ∑ i, MvPolynomial.X i)).totalDegree
        ≤ (OMA.S_arxiv_2604_00124.translate p f).totalDegree + 1 := by
      rw [map_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left h1 _)
    have hdeg' : ((OMA.S_arxiv_2604_00124.translate p
        (f * ∑ i, MvPolynomial.X i)).totalDegree : ℤ)
        ≤ ((OMA.S_arxiv_2604_00124.translate p f).totalDegree : ℤ) + 1 := by
      exact_mod_cast hdeg
    linarith
