import Mathlib

/-!
# Regularity of a principal localization after adic completion

MathOverflow question by MAT, https://mathoverflow.net/questions/503638

The completion is taken at the maximal ideal of the Noetherian local ring `R`.
Excellence is expressed by the local G-ring criterion, J-2, and universal catenarity.
The local G-ring criterion tests each formal fiber after every finite extension of
its residue field. The composed residue map equips that field extension with its
`R`-algebra structure. For any finite type `R`-algebra, J-2 asks that its regular
locus be open, and universal catenarity compares the lengths of finite saturated
chains between the same primes. Such intervals in Noetherian prime spectra have
finite saturated chains. The local G-ring criterion is described in the Stacks
Project at https://stacks.math.columbia.edu/tag/07PT.

The implication is quantified over each `d` in `R`. `Localization.Away` inverts
the powers of `d`, and the localization of the completion uses the image of the
same element under the completion map.
-/

namespace OMA.S_mo_503638

open scoped TensorProduct

universe u

private abbrev LocalCompletion (R : Type u) [CommRing R] [IsLocalRing R] :=
  AdicCompletion (IsLocalRing.maximalIdeal R) R

private def regularFormalFibers (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  ∀ (p : PrimeSpectrum R) (K : Type u) [Field K]
    [Algebra p.asIdeal.ResidueField K] [FiniteDimensional p.asIdeal.ResidueField K],
    letI : Algebra R K :=
      ((algebraMap p.asIdeal.ResidueField K).comp (algebraMap R p.asIdeal.ResidueField)).toAlgebra
    IsRegularRing (LocalCompletion R ⊗[R] K)

private def hasSaturatedChain {P : Type u} [PartialOrder P] (p q : P) (n : ℕ) : Prop :=
  ∃ chain : Fin (n + 1) → P, chain 0 = p ∧ chain (Fin.last n) = q ∧
    ∀ i : Fin n, chain i.castSucc ⋖ chain i.succ

def ExcellentLocalRing (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ regularFormalFibers R ∧
    ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra.FiniteType R A],
      IsOpen {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} ∧
      ∀ (p q : PrimeSpectrum A) (m n : ℕ),
        hasSaturatedChain p q m → hasSaturatedChain p q n → m = n

theorem main :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R],
      ExcellentLocalRing R → ∀ d : R,
        IsRegularRing (Localization.Away d) →
        IsRegularRing (Localization.Away (algebraMap R (LocalCompletion R) d)) := by
  sorry

end OMA.S_mo_503638
