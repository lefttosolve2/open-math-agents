import Mathlib

/-!
# Banach algebras that are nearly isomorphic to their duals as bimodules

Source: MathOverflow question 485384, https://mathoverflow.net/questions/485384

Let `A` be a simple unital Banach algebra and let `A*` be its Banach space dual, an `A`-bimodule
via `(a • f)(x) = f(x a)` and `(f • a)(x) = f(a x)`. If there is a continuous bijective bimodule
map `D : A → A*`, i.e. `a • D(b) = D(a b) = D(a) • b`, then `A` is finite dimensional (this is
proved in the question using a theorem of Tullo). The question asks: if there merely exists an
injective continuous bimodule map `D : A → A*` with dense range, must `A` be finite dimensional?
`main` states that the answer is yes.

Formalization. A unital Banach algebra is a complete `NormedRing` with a `NormedAlgebra ℂ`
structure (complex scalars, the standard convention). Simplicity is `IsSimpleRing A`, i.e. there
are no two-sided ideals other than `⊥` and `⊤`; for unital Banach algebras this agrees with the
topological notion (no nontrivial closed two-sided ideals), since every proper two-sided ideal
lies in a maximal one and maximal ideals are closed. The dual `A*` is `A →L[ℂ] ℂ` with the
operator norm, and `D` is a continuous linear map `A →L[ℂ] (A →L[ℂ] ℂ)`. The two bimodule
identities `D (a b) = a • D b` and `D (a b) = D a • b` are written pointwise using the actions
above: `D (a * b) x = D b (x * a)` and `D (a * b) x = D a (b * x)`. Dense range is `DenseRange D`
for the norm topology of `A*`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_485384

def IsBimoduleMap {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    (D : A →L[ℂ] (A →L[ℂ] ℂ)) : Prop :=
  (∀ a b x : A, D (a * b) x = D b (x * a)) ∧ (∀ a b x : A, D (a * b) x = D a (b * x))

theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A], IsSimpleRing A →
      ∀ D : A →L[ℂ] (A →L[ℂ] ℂ), Function.Injective D → DenseRange D → IsBimoduleMap D →
        FiniteDimensional ℂ A := by
  sorry

end OMA.S_mo_485384
