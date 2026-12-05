import Mathlib

/-!
Source: https://mathoverflow.net/questions/235577

Is the class of weakly finite modules over a local ring a Serre subcategory?
The four closure and finiteness requirements are those of Bagheri, Definition 2.1,
over a commutative Noetherian local ring. Regular elements are in the maximal ideal
and act injectively on the given module. The largest class is the union of all
classes satisfying the requirements.
-/

namespace OMA.S_mo_235577

universe u v

variable (R : Type u) [CommRing R] [IsLocalRing R]

def times (M : ModuleCat.{v} R) (r : R) : Submodule R M :=
  LinearMap.range (r • LinearMap.id : M →ₗ[R] M)

def regularQuot (M : ModuleCat.{v} R) (r : R) : ModuleCat.{v} R :=
  ModuleCat.of R (M ⧸ times R M r)

def torsionQuot (M : ModuleCat.{v} R) : ModuleCat.{v} R :=
  ModuleCat.of R (M ⧸ Ideal.primaryComponent M (IsLocalRing.maximalIdeal R))

def admissible (S : Set (ModuleCat.{v} R)) : Prop :=
  ∀ M ∈ S,
    Module.Finite R (IsLocalRing.ResidueField R →ₗ[R] M) ∧
    (∀ r ∈ IsLocalRing.maximalIdeal R, Nontrivial M →
      Function.Injective (fun x : M => r • x) →
      regularQuot R M r ∈ S ∧ Nontrivial (regularQuot R M r) ∧
      Module.supportDim R M = Module.supportDim R (regularQuot R M r) + 1) ∧
    (associatedPrimes R M).Finite ∧ torsionQuot R M ∈ S

def weak (M : ModuleCat.{v} R) : Prop :=
  ∃ S, admissible R S ∧ M ∈ S

theorem main : ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (L M N : ModuleCat.{u} A) (i : L →ₗ[A] M) (p : M →ₗ[A] N),
    Function.Injective i → Function.Surjective p → Function.Exact i p →
    (weak A M ↔ weak A L ∧ weak A N) := by sorry

end OMA.S_mo_235577
