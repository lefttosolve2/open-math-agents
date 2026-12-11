import Mathlib

/-!
# The ideal of intersection of varieties

Source: https://mathoverflow.net/questions/271642

Let `X` be a smooth algebraic variety over `ℂ` and let `Y₁, Y₂ ⊆ X` be two smooth closed
subvarieties with corresponding ideals `I₁, I₂` and intersection `Z = Y₁ ∩ Y₂`. If the locus of
points `p ∈ Z` where `Y₁` and `Y₂` do not intersect transversally has codimension at least `2` in
`Z`, is `√(I₁ + I₂) = I₁ + I₂`?

Conventions:
* Since equality of ideal sheaves `√(I₁ + I₂) = I₁ + I₂` is local on affine charts and smoothness
  of a finite-type `ℂ`-algebra is equivalent to regularity (`IsRegularRing`), we formalize an
  arbitrary smooth affine variety `X = Spec A` over `ℂ` (`A` a finitely generated `ℂ`-algebra
  domain with `IsRegularRing A`) and two smooth closed subvarieties `Y₁ = V(I₁)`, `Y₂ = V(I₂)`
  (`I₁, I₂` prime ideals of `A` with `IsRegularRing (A ⧸ I₁)` and `IsRegularRing (A ⧸ I₂)`).
* For a closed point `p : PrimeSpectrum A` in `Z = V(I₁ + I₂)` (i.e., `p.asIdeal.IsMaximal` and
  `I₁ ⊔ I₂ ≤ p.asIdeal`), the Zariski cotangent space of `X` at `p` is
  `IsLocalRing.CotangentSpace (Localization.AtPrime p.asIdeal)`. The conormal subspace of `Yᵢ` at
  `p` is the `ResidueField`-span of the image of `Iᵢ` under `toCotangent`. Transversality
  `T_p Y₁ + T_p Y₂ = T_p X` is dual to trivial intersection of the two conormal subspaces
  (`conormalSubspace I₁ p ⊓ conormalSubspace I₂ p = ⊥`).
* The non-transversal locus `N` in `Z` is the Zariski closure in `PrimeSpectrum A` of the set of
  closed points of `Z` at which `Y₁` and `Y₂` do not intersect transversally, and codimension at
  least `2` in `Z` is `topologicalKrullDim N + 2 ≤ topologicalKrullDim Z`.
-/

namespace OMA.S_mo_271642

open Ideal IsLocalRing

/-- The image of an ideal `I` of `A` in the Zariski cotangent space of `Localization.AtPrime p`
(the conormal subspace of `V(I)` at `p`). -/
noncomputable def conormalSubspace {A : Type*} [CommRing A] (I : Ideal A)
    (p : PrimeSpectrum A) :
    Submodule (ResidueField (Localization.AtPrime p.asIdeal))
      (CotangentSpace (Localization.AtPrime p.asIdeal)) :=
  Submodule.span (ResidueField (Localization.AtPrime p.asIdeal))
    { v : CotangentSpace (Localization.AtPrime p.asIdeal) |
      ∃ (x : maximalIdeal (Localization.AtPrime p.asIdeal)),
        (x : Localization.AtPrime p.asIdeal) ∈
          I.map (algebraMap A (Localization.AtPrime p.asIdeal)) ∧
        (maximalIdeal (Localization.AtPrime p.asIdeal)).toCotangent x = v }

/-- Two closed subvarieties `V(I₁)` and `V(I₂)` intersect transversally at `p ∈ V(I₁ + I₂)` iff
their conormal subspaces in the Zariski cotangent space at `p` intersect trivially
(dually, `T_p Y₁ + T_p Y₂ = T_p X`). -/
def IsTransversalAt {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) (p : PrimeSpectrum A) : Prop :=
  conormalSubspace I₁ p ⊓ conormalSubspace I₂ p = ⊥

/-- The intersection locus `Z = V(I₁ + I₂)` inside `PrimeSpectrum A`. -/
def intersectionLocus {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) : Set (PrimeSpectrum A) :=
  { p : PrimeSpectrum A | I₁ ⊔ I₂ ≤ p.asIdeal }

/-- The Zariski closure in `PrimeSpectrum A` of the closed points of `Z` where `V(I₁)` and `V(I₂)`
do not intersect transversally. -/
def nonTransversalLocus {A : Type*} [CommRing A] (I₁ I₂ : Ideal A) : Set (PrimeSpectrum A) :=
  closure { p : PrimeSpectrum A |
    p.asIdeal.IsMaximal ∧ I₁ ⊔ I₂ ≤ p.asIdeal ∧ ¬ IsTransversalAt I₁ I₂ p }

theorem main :
    ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
      [IsRegularRing A] (I₁ I₂ : Ideal A) [I₁.IsPrime] [I₂.IsPrime],
      IsRegularRing (A ⧸ I₁) → IsRegularRing (A ⧸ I₂) →
        topologicalKrullDim (nonTransversalLocus I₁ I₂) + 2 ≤
          topologicalKrullDim (intersectionLocus I₁ I₂) →
        (I₁ ⊔ I₂).radical = I₁ ⊔ I₂ := by
  sorry

end OMA.S_mo_271642
