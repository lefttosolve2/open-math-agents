import Mathlib

namespace OMA.S_mo_169152

universe u

variable {X A B C : Type u} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]

/-- The concrete pullback consists of the pairs with equal images in C. -/
def fiberProduct (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C) :
    NonUnitalStarSubalgebra ℂ (A × B) :=
  NonUnitalStarAlgHom.equalizer (R := ℂ)
    (α.comp (NonUnitalStarAlgHom.fst ℂ A B)) (β.comp (NonUnitalStarAlgHom.snd ℂ A B))

def comparison (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (δ : X →⋆ₙₐ[ℂ] A) (γ : X →⋆ₙₐ[ℂ] B) (comm : ∀ x, α (δ x) = β (γ x)) :
    X →⋆ₙₐ[ℂ] fiberProduct α β :=
  NonUnitalStarAlgHom.codRestrict (δ.prod γ) (fiberProduct α β) comm

/-- Every compatible pair of morphisms from a C⋆-algebra has a unique lift to X. -/
def hasPullbackProperty (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (δ : X →⋆ₙₐ[ℂ] A) (γ : X →⋆ₙₐ[ℂ] B) : Prop :=
  ∀ (Y : Type u) [NonUnitalCStarAlgebra Y] (f : Y →⋆ₙₐ[ℂ] A) (g : Y →⋆ₙₐ[ℂ] B),
    (∀ y, α (f y) = β (g y)) →
      ∃! h : Y →⋆ₙₐ[ℂ] X, ∀ y, δ (h y) = f y ∧ γ (h y) = g y

theorem main :
    ∀ (X A B C : Type u) [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra A]
      [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
      (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C) (δ : X →⋆ₙₐ[ℂ] A) (γ : X →⋆ₙₐ[ℂ] B)
      (comm : ∀ x, α (δ x) = β (γ x)),
      hasPullbackProperty α β δ γ →
      (∃ χ : fiberProduct α β →⋆ₙₐ[ℂ] X,
        Function.LeftInverse χ (comparison α β δ γ comm) ∧
        Function.RightInverse χ (comparison α β δ γ comm)) ∧
      ({x : X | γ x = 0} ∩ {x : X | δ x = 0} = {0}) ∧
      (β ⁻¹' Set.range α = Set.range γ) ∧
      (δ '' {x : X | γ x = 0} = {a : A | α a = 0}) := by sorry

end OMA.S_mo_169152
