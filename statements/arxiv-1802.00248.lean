import Mathlib

/-!
# Contraction of a top-degree form in pseudo-Riemannian signature

Dmitri Alekseevsky, Ioannis Chrysikos and Arman Taghavi-Chabert,
*Decomposable (4,7) solutions in eleven-dimensional supergravity*,
equation (2.7) of Lemma 2.6.
https://arxiv.org/abs/1802.00248

An oriented pseudo-orthonormal coframe has signs ε, with each sign equal
to one or minus one. The squared norm of a top form is its volume
coefficient squared times the product of all signs. Its contraction has
coefficient (-1)^i c X_i in the basis obtained by omitting coframe index
i, whose squared norm is the product of the signs at all other indices.
-/

namespace OMA.S_arxiv_1802_00248

open scoped BigOperators

def contraction {n : ℕ} (c : ℝ) (X : Fin n → ℝ) (i : Fin n) : ℝ :=
  (-1 : ℝ) ^ i.val * c * X i

theorem main : ∀ (n : ℕ) (ε : Fin n → ℝ) (c : ℝ) (X Y : Fin n → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1),
    (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, ε j) *
        contraction c X i * contraction c Y i) =
      ((∏ i, ε i) * c ^ 2) * (∑ i, ε i * X i * Y i) := by
  sorry

end OMA.S_arxiv_1802_00248
