import Mathlib

/-!
Source: https://mathoverflow.net/questions/289052
Credit: @kent234535
-/

namespace OMA.S_mo_289052

def rightSmul {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (f : M →ₗ[A] A) (a : A) : M →ₗ[A] A where
  toFun m := f m * a
  map_add' x y := by rw [map_add, add_mul]
  map_smul' r x := by simp [mul_assoc]

def IsRightALinear {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (Φ : (M →ₗ[A] A) →+ A) : Prop :=
  ∀ (f : M →ₗ[A] A) (a : A), Φ (rightSmul f a) = Φ f * a

def IsReflexive (A M : Type) [Ring A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ Φ : (M →ₗ[A] A) →+ A, IsRightALinear Φ →
    ∃! m : M, ∀ f : M →ₗ[A] A, Φ f = f m

theorem main :
    ∀ (R A : Type) [CommRing R] [IsArtinianRing R] [Ring A] [Algebra R A] [Module.Finite R A],
      (∀ (M : Type) [AddCommGroup M] [Module A M],
        IsSimpleModule A M → IsReflexive A M) →
      Module.Injective A A := by
  sorry

end OMA.S_mo_289052
