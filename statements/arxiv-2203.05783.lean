import Mathlib

/-!
Conjecture 1.1 of Dan Yan, "The images of some simple derivations".
Source: https://arxiv.org/abs/2203.05783
-/

namespace OMA.S_arxiv_2203_05783

def IsSimpleDerivation {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) : Prop :=
  ∀ I : Ideal A, (∀ a ∈ I, D a ∈ I) → I = ⊥ ∨ I = ⊤

def IsMathieuZhao {A : Type*} [CommRing A] (M : Set A) : Prop :=
  ∀ a b : A, (∀ m : ℕ, 0 < m → a ^ m ∈ M) →
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → b * a ^ m ∈ M

theorem main : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ), 2 ≤ n →
    ∀ D : Derivation K (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K),
      IsSimpleDerivation D → ¬ IsMathieuZhao (Set.range D) := by
  sorry

end OMA.S_arxiv_2203_05783
