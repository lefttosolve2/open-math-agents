import Mathlib
/-! # Support of Tor over affinoid algebras
https://mathoverflow.net/questions/96688 -/
namespace OMA.S_mo_96688
/-- Nonzero first Tor with the residue field, computed by dimension shifting along a finite free cover. -/
def bad (R : Type) [CommRing R] [IsLocalRing R] (N : Type) [AddCommGroup N] [Module R N] : Prop :=
  ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] N), Function.Surjective f ∧
    ¬ Function.Injective ((LinearMap.ker f).subtype.lTensor (IsLocalRing.ResidueField R))

theorem main : ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (M : Type) [AddCommGroup M] [Module A M] [Module.FinitePresentation A M],
  ∃ I : Ideal A, ∀ (p : Ideal A) [p.IsMaximal],
    bad (Localization.AtPrime p) (LocalizedModule p.primeCompl M) ↔ I ≤ p := by sorry
end OMA.S_mo_96688
