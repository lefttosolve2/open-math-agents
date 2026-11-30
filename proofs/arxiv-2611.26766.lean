import OMAStatements.S_arxiv_2611_26766
import Mathlib

/-!
arxiv-2611.26766: the pairwise cancellation identity
`∑_j ∑_k (d_j − d_k)(p_j − p_k) = 2n ∑_j d_j p_j − 2 (∑_j d_j)(∑_k p_k)`
(arXiv 2611.26766, Section 2, used in the proof of Theorem 2.1).

Expand the product into four terms. The two diagonal terms `d_j p_j` and `d_k p_k` do not depend
on one of the summation indices, so each contributes `n ∑ d p`; the two cross terms factor as
`(∑ d)(∑ p)`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_26766.main := by
  intro n d p
  have h : ∀ j k, (d j - d k) * (p j - p k) =
      d j * p j - d j * p k - d k * p j + d k * p k := by
    intro j k
    ring
  have h1 : ∑ j : Fin n, ∑ _k : Fin n, d j * p j = n * ∑ j, d j * p j := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h2 : ∑ j : Fin n, ∑ k : Fin n, d j * p k = (∑ j, d j) * ∑ k, p k := by
    rw [Finset.sum_mul_sum]
  have h3 : ∑ j : Fin n, ∑ k : Fin n, d k * p j = (∑ j, d j) * ∑ k, p k := by
    rw [Finset.sum_comm, Finset.sum_mul_sum]
  have h4 : ∑ _j : Fin n, ∑ k : Fin n, d k * p k = n * ∑ j, d j * p j := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]
  ring
