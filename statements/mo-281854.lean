import Mathlib

/-!
# Gorenstein normalization of an irreducible demi-normal variety

Source: https://mathoverflow.net/questions/281854
Credit: @xstreck1

Section 2 of the reference in the question (arXiv:1506.02002) works over an
algebraically closed field of characteristic zero and uses S₂, G₁ and seminormality.
-/

namespace OMA.S_mo_281854

open CategoryTheory

/-- A Noetherian local ring is Gorenstein when its self-injective dimension is finite. -/
def LocalGorenstein (R : Type) [CommRing R] : Prop :=
  ∃ n : ℕ, injectiveDimension (ModuleCat.of R R) ≤ (n : WithBot ℕ∞)

def Gorenstein (A : Type) [CommRing A] : Prop :=
  ∀ p : PrimeSpectrum A, LocalGorenstein (Localization.AtPrime p.asIdeal)

/-- Depth at least the minimum of two and the local dimension, at every point. -/
def SerreS2 (A : Type) [CommRing A] : Prop :=
  ∀ p : PrimeSpectrum A, let R := Localization.AtPrime p.asIdeal
    ∀ n : ℕ, n ≤ 2 → (n : WithBot ℕ∞) ≤ ringKrullDim R →
      ∃ s : List R, s.length = n ∧ (∀ r ∈ s, r ∈ IsLocalRing.maximalIdeal R) ∧
        RingTheory.Sequence.IsRegular R s

/-- The square-and-cube criterion for seminormality of a domain. -/
def Seminormal (A : Type) [CommRing A] [IsDomain A] : Prop :=
  ∀ z : FractionRing A, z ^ 2 ∈ Set.range (algebraMap A (FractionRing A)) →
    z ^ 3 ∈ Set.range (algebraMap A (FractionRing A)) →
    z ∈ Set.range (algebraMap A (FractionRing A))

/-- The question is local on the variety: normalization restricts to the
integral closure of the coordinate ring of every affine open. Thus the
universal assertion is equivalently stated for finite-type domains. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (A : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    SerreS2 A → Seminormal A →
    (∀ p : PrimeSpectrum A, ringKrullDim (Localization.AtPrime p.asIdeal) ≤ 1 →
      LocalGorenstein (Localization.AtPrime p.asIdeal)) →
    Gorenstein (integralClosure A (FractionRing A)) → Gorenstein A := by
  sorry

end OMA.S_mo_281854
