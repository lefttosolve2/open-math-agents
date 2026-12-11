import Mathlib

/-!
# Analogy between quasi-injective modules & extensible Banach spaces

Source: https://mathoverflow.net/questions/454335
Credit: @bry789123-star

The post recalls [Theorem 1.1, Johnson-Wong 1961]: a module `X` is quasi-injective (every
homomorphism from a submodule `A` of `X` to `X` extends to an endomorphism of `X`) if and only if
`X` is invariant under all endomorphisms of its injective envelope `I(X)`. The injective envelope
is taken in its standard sense: an injective module `I` containing `X` as an essential submodule
(every nonzero submodule of `I` meets `X` nontrivially). The post's wider question, about an
analogue for Banach spaces, is not what is stated here.
-/

namespace OMA.S_mo_454335

theorem main : ∀ (R : Type) [Ring R] (I : Type) [AddCommGroup I] [Module R I]
    [Module.Injective R I] (X : Submodule R I),
    (∀ N : Submodule R I, N ≠ ⊥ → N ⊓ X ≠ ⊥) →
    ((∀ (A : Submodule R X) (h : A →ₗ[R] X), ∃ f : X →ₗ[R] X, ∀ a : A, f a = h a) ↔
      ∀ φ : I →ₗ[R] I, X.map φ ≤ X) := by
  sorry

end OMA.S_mo_454335
