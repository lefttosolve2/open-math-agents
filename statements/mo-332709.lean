import Mathlib

/-!
# MathOverflow 332709: Weak amenability hereditary properties

Source: https://mathoverflow.net/questions/332709
Credit: @YevhenDiachenko0

The question: if `A` is a weakly amenable Banach algebra (not necessarily commutative), `B` a
Banach algebra and `θ : A → B` a continuous homomorphism with dense range, is `B` weakly
amenable? (For commutative `A` this is known.) Banach algebras are complex, possibly non-unital
(`NonUnitalNormedRing` with a compatible complete normed `ℂ`-space structure). Weak amenability
is the standard notion: every bounded derivation `D : A → A*` into the dual bimodule, with
`(a · f)(x) = f(x a)` and `(f · a)(x) = f(a x)`, is inner, i.e. `D a = a · f - f · a` for some
`f ∈ A*`. A bounded linear `D : A → A*` is a continuous linear map `A →L[ℂ] (A →L[ℂ] ℂ)`.
-/

namespace OMA.S_mo_332709

/-- `D : A → A*` is a derivation into the dual module `A*`, whose module actions are
`(a · f)(x) = f (x * a)` and `(f · a)(x) = f (a * x)`. -/
def IsDualDerivation {A : Type} [NonUnitalNormedRing A] [NormedSpace ℂ A]
    (D : A →L[ℂ] (A →L[ℂ] ℂ)) : Prop :=
  ∀ a b x : A, D (a * b) x = D b (x * a) + D a (b * x)

/-- Weak amenability: every bounded derivation `A → A*` is inner, i.e. of the form
`a ↦ a · f - f · a` for some `f ∈ A*`. -/
def WeaklyAmenable (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] : Prop :=
  ∀ D : A →L[ℂ] (A →L[ℂ] ℂ), IsDualDerivation D →
    ∃ f : A →L[ℂ] ℂ, ∀ a x : A, D a x = f (x * a) - f (a * x)

theorem main : ∀ (A B : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [CompleteSpace A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B] (θ : A →ₙₐ[ℂ] B),
    Continuous θ → DenseRange θ → WeaklyAmenable A → WeaklyAmenable B := by
  sorry

end OMA.S_mo_332709
