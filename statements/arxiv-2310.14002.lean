import Mathlib

/-!
# Symmetry of the squared norms of Chern torsion coefficients

Fabio Podestà and Fangyang Zheng,
*A note on compact homogeneous manifolds with Bismut parallel torsion*,
the conjugation identity preceding equation (3.2) and equation (3.2).
https://arxiv.org/abs/2310.14002

The second coefficient equation in (2.4) forces a four-index Hermitian
symmetry. Setting the third and fourth indices equal to the second and
first respectively gives the squared norm symmetry used in the proof of
Theorem 1.2.
-/

namespace OMA.S_arxiv_2310_14002

open scoped BigOperators ComplexConjugate

theorem main : ∀ {n : ℕ} (T : Fin n → Fin n → Fin n → ℂ),
    (∀ i j k l, ∑ r, (T i r j * conj (T l r k) -
      T k r j * conj (T l r i) + T i k r * conj (T j l r)) = 0) →
    (∀ i j k l, ∑ r, (T i r j * conj (T l r k) - T k r l * conj (T j r i)) = 0) ∧
    (∀ i j, ∑ r, Complex.normSq (T i r j) = ∑ r, Complex.normSq (T j r i)) := by
  sorry

end OMA.S_arxiv_2310_14002
