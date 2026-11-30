import Mathlib

/-!
# Nondegeneracy of the symplectic form on zero-sum tuples

Lie Fu and Zhiyuan Li, *Supersingular irreducible symplectic varieties*,
Lemma 6.6.
https://arxiv.org/abs/1808.05851

For a nonzero symplectic vector space and a positive number of copies, the
sum form restricted to the kernel of the summation map is nondegenerate
exactly when the characteristic does not divide the number of copies.
The positive number of copies and the nonzero vector space are implicit
in the paper's proof. For an alternating form, vanishing of the left
radical is equivalent to nondegeneracy.
-/

namespace OMA.S_arxiv_1808_05851

open scoped BigOperators

theorem main :
    ∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
      (p m : ℕ) [CharP K p] (_hp : 0 < p) (hm : 0 < m)
      (ω : LinearMap.BilinForm K V) (_hAlt : ω.IsAlt) (_hω : ω.Nondegenerate),
    (∀ x : Fin m → V, (∑ i, x i) = 0 →
      (∀ y : Fin m → V, (∑ i, y i) = 0 → (∑ i, ω (x i) (y i)) = 0) → x = 0)
      ↔ ¬ p ∣ m := by
  sorry

end OMA.S_arxiv_1808_05851
