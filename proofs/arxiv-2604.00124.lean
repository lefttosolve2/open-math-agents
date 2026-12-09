import OMAStatements.S_arxiv_2604_00124
import Mathlib

open OMA.S_arxiv_2604_00124

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main := by
  refine ⟨fun P weight f g z => ?_, ?_⟩
  · unfold multiplyBySum shuffle
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.sum_comp σ z, Fintype.sum_sum_type]
    ring
  · intro ι R _ _ _ pairing d f _ hf k p hk hp hne
    rw [map_mul] at hne ⊢
    have h1 := hf k p hk hp fun h => hne (by rw [h, zero_mul])
    have h2 := MvPolynomial.totalDegree_mul (translate p f) (translate p (∑ i, MvPolynomial.X i))
    have h3 : (translate p (∑ i, MvPolynomial.X i : MvPolynomial ι R)).totalDegree ≤ 1 := by
      rw [map_sum]
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      simp only [OMA.S_arxiv_2604_00124.translate, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) (by simp))
    omega
