import Mathlib

/-!
# Category of commutative and cocommutative Hopf monoids in an exact monoidal category

Source: https://mathoverflow.net/questions/285204

Formalizes the binary question asked in MathOverflow 285204: given an exact monoidal category
`(C, ⊗)` such that the category `H(C)` of commutative and cocommutative Hopf monoids in `C` is
abelian, must `H(C)` always have enough projectives or enough injectives?

We state the universal claim over abelian symmetric monoidal categories `(C, ⊗)` whose left and
right tensor functors are exact (preserving finite limits and finite colimits): every abelian
category is exact in both Quillen's and Barr's senses, so restricting the universal quantifier to
exact-tensor abelian symmetric monoidal categories yields a strictly weaker universal statement
(making any refutation strictly stronger).
-/

namespace OMA.S_mo_285204

universe v u

open CategoryTheory MonoidalCategory

/-- A commutative and cocommutative Hopf monoid object in a braided monoidal category `C`. -/
structure CommCocommHopf (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [BraidedCategory.{v} C] where
  /-- The underlying object in `C`. -/
  X : C
  [hopf : HopfObj X]
  [comm : IsCommMonObj X]
  [cocomm : IsCommComonObj X]

instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
    (A : CommCocommHopf C) : HopfObj A.X := A.hopf

instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
    (A : CommCocommHopf C) : IsCommMonObj A.X := A.comm

instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
    (A : CommCocommHopf C) : IsCommComonObj A.X := A.cocomm

namespace CommCocommHopf

/-- Forget commutativity and cocommutativity to obtain a `Hopf C` object. -/
def toHopf {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C]
    (A : CommCocommHopf C) : Hopf C := ⟨A.X⟩

/-- `CommCocommHopf C` is the full subcategory of `Hopf C` on commutative and cocommutative
Hopf monoids. -/
instance {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [BraidedCategory.{v} C] :
    Category.{v} (CommCocommHopf C) :=
  inferInstanceAs <| Category (InducedCategory (Hopf C) CommCocommHopf.toHopf)

end CommCocommHopf

/-- The question of MathOverflow 285204: if `(C, ⊗)` is an abelian symmetric monoidal category
with exact tensor product and the category `CommCocommHopf C` of commutative and cocommutative
Hopf monoids in `C` is abelian, must `CommCocommHopf C` have enough projectives or enough
injectives? -/
theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Abelian C] [MonoidalCategory.{0} C] [SymmetricCategory C]
      [∀ X : C, Limits.PreservesFiniteLimits (tensorLeft X)]
      [∀ X : C, Limits.PreservesFiniteColimits (tensorLeft X)]
      [∀ X : C, Limits.PreservesFiniteLimits (tensorRight X)]
      [∀ X : C, Limits.PreservesFiniteColimits (tensorRight X)]
      [Abelian (CommCocommHopf C)],
      EnoughProjectives (CommCocommHopf C) ∨ EnoughInjectives (CommCocommHopf C) := by
  sorry

end OMA.S_mo_285204
