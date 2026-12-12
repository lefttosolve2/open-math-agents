import Mathlib

/-!
# Regular epimorphisms of coalgebras

Source: https://mathoverflow.net/questions/265462 (Dimitri Chikhladze, CC BY-SA)
Credit: @czm111111

The first test works over any commutative ring. Each individual kernel
element may use a different test coalgebra and a different pair of maps.

For the quotient in the question we give two tests that avoid computing
a kernel pair. One uses characters into ℚ/ℤ over any commutative ring.
In finite dimensions it suffices to stack two matrices and compare ranks.
Over fields we also connect this quotient to regularity for cocommutative
coalgebras. Compare A. Chirvasitu, arXiv:2302.12870, §2, for the related
codominion description over fields.
-/

noncomputable section

namespace OMA.S_mo_265462

open CategoryTheory Coalgebra
open scoped TensorProduct

universe u v

section
variable {R : Type u} [CommRing R] {D C : CoalgCat.{v} R}

abbrev lin (f : D ⟶ C) : D →ₗ[R] C := f.toCoalgHom.toLinearMap

def Witness (f : D ⟶ C) (x : D) : Prop :=
  ∃ (W : CoalgCat.{v} R) (p q : W ⟶ D) (w : W),
    p ≫ f = q ≫ f ∧ lin p w - lin q w = x

/-- The cotensor product is the kernel of the difference of the two coactions. -/
def balance (f : D ⟶ C) : D ⊗[R] D →ₗ[R] D ⊗[R] (C ⊗[R] D) :=
  (TensorProduct.assoc R D C D).toLinearMap ∘ₗ
    (((lin f).lTensor D ∘ₗ comul).rTensor D) -
  (((lin f).rTensor D ∘ₗ comul).lTensor D)

def boundary (D : CoalgCat.{v} R) : D ⊗[R] D →ₗ[R] D :=
  (TensorProduct.lid R D).toLinearMap ∘ₗ (counit (R := R)).rTensor D -
  (TensorProduct.rid R D).toLinearMap ∘ₗ (counit (R := R)).lTensor D

def relations (f : D ⟶ C) : Submodule R D :=
  LinearMap.range (boundary D ∘ₗ (LinearMap.ker (balance f)).subtype)

/-- The isomorphism is required to be induced by f on the indicated quotient. -/
def Canonical (f : D ⟶ C) : Prop :=
  ∃ _h : (relations f).IsCoideal, ∃ e : (D ⧸ relations f) ≃ₗc[R] C,
    ∀ x : D, e ((relations f).mkQ x) = lin f x

/-- Solve the transpose equation on the whole tensor space. -/
def CharacterTest (f : D ⟶ C) : Prop :=
  ∀ χ : CharacterModule D,
    (∃ θ : CharacterModule (D ⊗[R] (C ⊗[R] D)),
      CharacterModule.dual (boundary D) χ = CharacterModule.dual (balance f) θ) →
    ∃! ψ : CharacterModule C, CharacterModule.dual (lin f) ψ = χ

end

theorem main :
    (∀ {R : Type u} [CommRing R] {D C : CoalgCat.{v} R} (f : D ⟶ C),
      IsRegularEpi f ↔ Function.Surjective (lin f) ∧
        ∀ x : D, lin f x = 0 → Witness f x) ∧
    (∀ {R : Type u} [CommRing R] {D C : CoalgCat.{v} R} (f : D ⟶ C),
      Canonical f ↔ CharacterTest f) ∧
    (∀ {K : Type u} [Field K] {D C : CoalgCat.{v} K} [IsCocomm K D] [IsCocomm K C]
      (f : D ⟶ C), IsRegularEpi f ↔ Canonical f) ∧
    (∀ {K : Type u} [Field K] {D C : CoalgCat.{v} K}
      [FiniteDimensional K D] [FiniteDimensional K C] (f : D ⟶ C),
      Canonical f ↔ Function.Surjective (lin f) ∧
        Module.finrank K D + Module.finrank K (LinearMap.range (balance f)) =
        Module.finrank K C +
          Module.finrank K (LinearMap.range ((balance f).prod (boundary D)))) := by
  sorry

end OMA.S_mo_265462

end
