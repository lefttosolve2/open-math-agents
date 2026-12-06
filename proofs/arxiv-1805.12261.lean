import OMAStatements.S_arxiv_1805_12261

-- Toledano Laredo and Yang, Lemma 8.11; statement by @unbowedgod.
-- Lean proof: @my-other-github-account (Apache-2.0).
open OMA.S_arxiv_1805_12261

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ root opp h u v E h0 d0 d1 du d2 p q hpq
  classical
  have ds (f : ι → A) : adjoint E (∑ i, f i) = ∑ i, adjoint E (f i) := by
    simp [adjoint, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have dd (a b : A) : adjoint E (adjoint E (symmetricProduct a b)) =
      symmetricProduct (adjoint E (adjoint E a)) b +
      (2 : ℕ) • symmetricProduct (adjoint E a) (adjoint E b) +
      symmetricProduct a (adjoint E (adjoint E b)) := by
    simp only [adjoint, symmetricProduct, two_nsmul]
    noncomm_ring
  rw [ds, ds, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [dd]
  have casespq : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
  rcases casespq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [d0, d1, du, d2] <;>
    simp [adjoint, symmetricProduct, h0] <;> noncomm_ring
