import OMAStatements.S_arxiv_1805_12261
import Mathlib

/-!
`D = adjoint E` is a derivation, so on a symmetrised product
`D² (a ∘ b) = (D² a) ∘ b + 2 (D a) ∘ (D b) + a ∘ (D² b)`, and `D` commutes with finite sums.
With `p + q = 2` there are three cases. For `(0, 2)` and `(2, 0)` only the term with `D²` on the
degree-two factor survives, and it is twice the corresponding `u`-product; for `(1, 1)` only the
middle term survives.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E h0 h0' h1 h1' h2 p q hpq
  have h0'' : ∀ x, OMA.S_arxiv_1805_12261.adjoint E (u 0 x) = 0 := fun x => by
    rw [← h0]
    exact h0' x
  have hsum : ∀ g : ι → A, OMA.S_arxiv_1805_12261.adjoint E (∑ α, g α)
      = ∑ α, OMA.S_arxiv_1805_12261.adjoint E (g α) := by
    intro g
    unfold OMA.S_arxiv_1805_12261.adjoint
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have hD2 : ∀ a b : A, OMA.S_arxiv_1805_12261.adjoint E (OMA.S_arxiv_1805_12261.adjoint E
        (OMA.S_arxiv_1805_12261.symmetricProduct a b))
      = OMA.S_arxiv_1805_12261.symmetricProduct
          (OMA.S_arxiv_1805_12261.adjoint E (OMA.S_arxiv_1805_12261.adjoint E a)) b
        + (2 : ℕ) • OMA.S_arxiv_1805_12261.symmetricProduct
          (OMA.S_arxiv_1805_12261.adjoint E a) (OMA.S_arxiv_1805_12261.adjoint E b)
        + OMA.S_arxiv_1805_12261.symmetricProduct a
          (OMA.S_arxiv_1805_12261.adjoint E (OMA.S_arxiv_1805_12261.adjoint E b)) := by
    intro a b
    unfold OMA.S_arxiv_1805_12261.adjoint OMA.S_arxiv_1805_12261.symmetricProduct
    noncomm_ring
  rw [hsum, hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hD2]
  have hp : p ≤ 2 := by omega
  interval_cases p
  · have hq : q = 2 := by omega
    subst hq
    simp only [h0, h0'', h2]
    unfold OMA.S_arxiv_1805_12261.symmetricProduct OMA.S_arxiv_1805_12261.adjoint
    noncomm_ring
  · have hq : q = 1 := by omega
    subst hq
    simp only [h1, h1']
    unfold OMA.S_arxiv_1805_12261.symmetricProduct
    noncomm_ring
  · have hq : q = 0 := by omega
    subst hq
    simp only [h0, h0'', h2]
    unfold OMA.S_arxiv_1805_12261.symmetricProduct OMA.S_arxiv_1805_12261.adjoint
    noncomm_ring
