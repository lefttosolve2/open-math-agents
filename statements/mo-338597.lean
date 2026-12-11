import Mathlib

/-!
# Isomorphism on open sets in a flat deformation

Source: https://mathoverflow.net/questions/338597

Write a finite affine morphism as the spectrum of a finite algebra map.
At a point of its target, the ring of the inverse image of the local
spectrum is obtained by inverting the elements outside that prime.
Bijectivity of the resulting ring map describes the isomorphism locus.
Reduction by the extended maximal ideal of the base gives the special
fiber of this local map.

Only target density is assumed. Source density is an additional
sufficient condition for the two-sided conclusion. The plane together
with a disjoint copy of its axis shows why this distinction matters.
The principal-open criterion identifies the local test with actual
isomorphisms on a cover by distinguished affine opens. For integral
varieties, a nonempty open on either spectrum is dense. The result on Noetherian total spaces includes finite-type affine
deformations over a Noetherian base. Over an Artinian base, finite type
of the special fiber already forces finite type upstairs. A finite-type
counterexample to density uses a component supported over the punctured
base. With only flatness of the total spaces, a square-zero extension
by a localized module gives a closed immersion with empty isomorphism
locus. Both examples have an affine line as each special fiber.
-/

open IsLocalRing

namespace OMA.S_mo_338597

noncomputable section

variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]

/-- The ideal defining the special fiber. -/
abbrev fiberIdeal [IsLocalRing A] [Algebra A B] : Ideal B :=
  (maximalIdeal A).map (algebraMap A B)

/-- The special-fiber map is bijective, expressed on representatives. -/
def FiberIso [IsLocalRing A] [Algebra A B] [Algebra A C] (f : B →+* C) : Prop :=
  (∀ c, ∃ b, c - f b ∈ fiberIdeal A C) ∧
  (∀ b, f b ∈ fiberIdeal A C → b ∈ fiberIdeal A B)

/-- The closed subset occupied by the special fiber. -/
def specialFiber [IsLocalRing A] [Algebra A B] : Set (PrimeSpectrum B) :=
  PrimeSpectrum.zeroLocus (fiberIdeal A B : Set B)

variable [Algebra B C]

/-- The algebra of the inverse image of a local spectrum. -/
abbrev SourceAt (p : PrimeSpectrum B) :=
  Localization (Algebra.algebraMapSubmonoid C p.asIdeal.primeCompl)

/-- The locus on which the original map is an isomorphism. -/
def isoLocus : Set (PrimeSpectrum B) :=
  {p | Function.Bijective (algebraMap (Localization.AtPrime p.asIdeal) (SourceAt B C p))}

/-- The isomorphism locus on the special fiber, viewed in the total space. -/
def fiberLocus [IsLocalRing A] [Algebra A B] [Algebra A C] : Set (PrimeSpectrum B) :=
  {p | p ∈ specialFiber A B ∧
    FiberIso A (Localization.AtPrime p.asIdeal) (SourceAt B C p)
      (algebraMap (Localization.AtPrime p.asIdeal) (SourceAt B C p))}

abbrev ExampleBase := PowerSeries ℚ
abbrev ExampleSource := Polynomial ExampleBase
abbrev ExampleGeneric := Localization.Away (PowerSeries.X : ExampleBase)
abbrev ExampleTarget := ExampleSource × ExampleGeneric

/-- The counterexample morphism includes the first component. -/
def exampleMap : ExampleTarget →+* ExampleSource :=
  RingHom.fst _ _

abbrev ThickModule := Localization.Away
  (algebraMap ExampleBase ExampleSource PowerSeries.X)
abbrev ThickTarget := TrivSqZeroExt ExampleSource ThickModule

/-- The morphism associated with the square-zero quotient. -/
def thickMap : ThickTarget →+* ExampleSource :=
  (TrivSqZeroExt.fstHom ExampleBase ExampleSource ThickModule).toRingHom

/-- Coordinate rings of a plane and a disjoint union of the plane and a line. -/
abbrev Axis := Polynomial ℚ
abbrev Plane := Polynomial Axis
abbrev UnionRing := Plane × Axis

def foldMap : Plane →+* UnionRing :=
  (RingHom.id Plane).prod Polynomial.constantCoeff

/-- The coordinate map on the full inverse image of a principal open. -/
abbrev overOpen (s : B) :=
  algebraMap (Localization (Submonoid.powers s))
    (Localization (Algebra.algebraMapSubmonoid C (Submonoid.powers s)))

theorem main :
    (∀ (A B C : Type) [CommRing A] [IsLocalRing A] [CommRing B] [CommRing C]
      [Algebra A B] [Algebra A C] (g : B →+* C)
      (_ : fiberIdeal A B ≤ (fiberIdeal A C).comap g),
      FiberIso A B C g ↔
        ∃ e : (B ⧸ fiberIdeal A B) ≃+* (C ⧸ fiberIdeal A C),
          ∀ b, e (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (g b)) ∧
    (∀ (B C : Type) [CommRing B] [CommRing C] [Algebra B C]
      [IsNoetherianRing B] [Module.Finite B C] (p : PrimeSpectrum B),
      p ∈ isoLocus B C ↔ ∃ s : B, p ∈ PrimeSpectrum.basicOpen s ∧
        Function.Bijective (overOpen B C s)) ∧
    (letI := foldMap.toAlgebra
     foldMap.Finite ∧ IsArtinianRing ℚ ∧
     Algebra.FiniteType ℚ Plane ∧ Algebra.FiniteType ℚ UnionRing ∧
     IsReduced Plane ∧ IsReduced UnionRing ∧ Module.Flat ℚ Plane ∧
     Module.Flat ℚ UnionRing ∧ IsScalarTower ℚ Plane UnionRing ∧
     (specialFiber ℚ Plane).Nonempty ∧ Dense (fiberLocus ℚ Plane UnionRing) ∧
     ∀ U : Set (PrimeSpectrum UnionRing), IsOpen U → Dense U →
       ¬ IsOpenMap (fun x : U => PrimeSpectrum.comap foldMap x.val)) ∧
    (∀ (A B C : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
      [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [Algebra B C]
      [IsScalarTower A B C] [Module.Finite B C]
      [Module.Flat A B] [Module.Flat A C],
      (specialFiber A B).Nonempty →
      specialFiber A B ⊆ closure (fiberLocus A B C) →
      (IsNoetherianRing B → IsOpen (isoLocus B C) ∧ (isoLocus B C).Nonempty) ∧
      (IsArtinianRing A → Algebra.FiniteType A (B ⧸ fiberIdeal A B) →
        IsOpen (isoLocus B C) ∧ (isoLocus B C).Nonempty ∧ Dense (isoLocus B C) ∧
        (specialFiber A C ⊆
          closure (PrimeSpectrum.comap (algebraMap B C) ⁻¹' fiberLocus A B C) →
          Dense (PrimeSpectrum.comap (algebraMap B C) ⁻¹' isoLocus B C)))) ∧
    (exampleMap.Finite ∧ Algebra.FiniteType ExampleBase ExampleTarget ∧
      Algebra.FiniteType ExampleBase ExampleSource ∧
      Module.Flat ExampleBase ExampleTarget ∧ Module.Flat ExampleBase ExampleSource ∧
      Nonempty ((ExampleTarget ⧸ fiberIdeal ExampleBase ExampleTarget) ≃+*
        Polynomial (ResidueField ExampleBase)) ∧
      Nonempty ((ExampleSource ⧸ fiberIdeal ExampleBase ExampleSource) ≃+*
        Polynomial (ResidueField ExampleBase)) ∧
      FiberIso ExampleBase ExampleTarget ExampleSource exampleMap ∧
      ¬ Dense (Set.range (PrimeSpectrum.comap exampleMap))) ∧
    (RingHom.Finite (A := ThickTarget) (B := ExampleSource) thickMap ∧
      Function.Surjective thickMap ∧ Module.Flat ExampleBase ThickTarget ∧
      FiberIso ExampleBase ThickTarget ExampleSource thickMap ∧
      Nonempty ((ThickTarget ⧸ fiberIdeal ExampleBase ThickTarget) ≃+*
        Polynomial (ResidueField ExampleBase)) ∧
      (letI := TrivSqZeroExt.algebraBase ExampleSource ThickModule
       isoLocus ThickTarget ExampleSource = ∅)) := by sorry

end

end OMA.S_mo_338597
