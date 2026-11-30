import Mathlib

/-!
# Lattice lower bound from Gram–Schmidt orthogonalization

Annika Burmester, Steven Charlton, Abhiram Kidambi, Felix Lotter, and Rosa Preiß,
*Toric Varieties from Multiple Zeta Values*, Lemma 7.1.
https://arxiv.org/abs/2610.37351

A nonzero vector in the integer span of a lattice basis has squared norm at least
the minimum squared norm of the unnormalized Gram–Schmidt vectors.
The ordered real-linearly independent generators specify a basis of that lattice.
-/

namespace OMA.S_arxiv_2610_37351

open InnerProductSpace

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (b : Fin (n + 1) → E) (_hb : LinearIndependent ℝ b)
    (v : E) (hv : v ∈ Submodule.span ℤ (Set.range b)) (hne : v ≠ 0),
    Finset.univ.inf' Finset.univ_nonempty (fun i => ‖gramSchmidt ℝ b i‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  sorry

end OMA.S_arxiv_2610_37351
