import OMAStatements.S_arxiv_2604_00124
import Mathlib

/-!
Part 1: for each permutation, the sum of all variables equals the sum over the left sites plus
the sum over the right sites (reindex by the permutation and split the sum over L ⊕ R).
Part 2: the translate of f * (sum of variables) is the translate of f times a polynomial of
total degree at most 1, so it is nonzero only when the translate of f is, and its total degree
grows by at most 1.
-/

open OMA.S_arxiv_2604_00124 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  refine ⟨?_, ?_⟩
  · intro L R K _ _ _ P weight f g z
    simp only [multiplyBySum, shuffle]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.sum_comp σ z, Fintype.sum_sum_type]
    ring
  · intro ι R _ _ _ pairing d f _ hf k p hk hp hne
    have hmul : translate p (f * ∑ i, MvPolynomial.X i) =
        translate p f * ∑ i, (MvPolynomial.C (MvPolynomial.X i) + MvPolynomial.X (p i)) := by
      rw [map_mul, map_sum]
      simp only [OMA.S_arxiv_2604_00124.translate, MvPolynomial.eval₂Hom_X']
    have hf0 : translate p f ≠ 0 := by
      intro h
      apply hne
      rw [hmul, h, zero_mul]
    have h1 := hf k p hk hp hf0
    have hdeg : (translate p (f * ∑ i, MvPolynomial.X i)).totalDegree ≤
        (translate p f).totalDegree + 1 := by
      rw [hmul]
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ?_ _)
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_C]
        exact Nat.zero_le 1
      · exact (MvPolynomial.totalDegree_X _).le
    have h2 : ((translate p (f * ∑ i, MvPolynomial.X i)).totalDegree : ℤ) ≤
        (translate p f).totalDegree + 1 := by
      exact_mod_cast hdeg
    linarith
