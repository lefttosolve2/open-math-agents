import Mathlib
/-! # Noetherian affine schemes for which localization computes sections
https://mathoverflow.net/questions/331379 -/
namespace OMA.S_mo_331379
open AlgebraicGeometry TopologicalSpace

def nonvanishing {R : Type*} [CommRing R] (U : Opens (PrimeSpectrum R)) : Submonoid R where
  carrier := {r | ∀ p ∈ U, r ∉ p.asIdeal}
  one_mem' := fun p _ => p.isPrime.one_notMem
  mul_mem' := fun ha hb p hp h => (p.isPrime.mem_or_mem h).elim (ha p hp) (hb p hp)

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R],
    (∀ I : Ideal R, ∃ f : R, I.radical = (Ideal.span {f}).radical) →
    ∀ U : Opens (PrimeSpectrum R),
    letI : Algebra R ((Spec.structureSheaf R).1.obj (.op U)) := (StructureSheaf.toOpen R U).hom.toAlgebra
    IsLocalization (nonvanishing U) ((Spec.structureSheaf R).1.obj (.op U)) := by sorry
end OMA.S_mo_331379
