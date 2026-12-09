import Mathlib.CategoryTheory.Functor.Const
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Strictifying cartesian closed categories?

Source: https://mathoverflow.net/questions/362771 (ClosedCoherence, 2020-06-11; CC BY-SA 4.0).

Given a cartesian closed category `C`, the question asks whether `C` is equivalent to a cartesian
closed category `D` whose finite-product monoidal structure is strict — with strict equalities of
functors `1 × X = X = X × 1` and `(X × Y) × Z = X × (Y × Z)` — and whose internal hom satisfies
the four strict equalities of functors
* `[1, X] = X`,
* `[X × Y, Z] = [X, [Y, Z]]`,
* `[X, 1] = 1`,
* `[X, Y × Z] = [X, Y] × [X, Z]`,
and (bonus question) whether the type of objects of `D`, equipped with `(1, ×, [-, -])`, can
moreover be taken to be a free algebra in the universal-algebra variety on `(1, ×, [-, -])`
defined by the monoid axioms and the four exponential axioms above.

We formalize both the main question and the bonus question together in the affirmative, using
Mathlib's standard cartesian closed category classes `CartesianMonoidalCategory` and
`MonoidalClosed` (and requiring the unitors, associator, and canonical exponential coherence
morphisms of `D` to be identity/`eqToHom` morphisms as well as requiring strict equalities of all
seven functors).
-/

namespace OMA.S_mo_362771

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

universe v u w

/-- The internal hom bifunctor `(X, Y) ↦ [X, Y]` on a monoidal closed category `D`. -/
def expBifunctor (D : Type u) [Category.{v} D] [MonoidalCategory.{v} D] [MonoidalClosed D] :
    Dᵒᵖ × D ⥤ D :=
  Functor.uncurry.obj (MonoidalClosed.internalHom (C := D))

/-- The functor `(X, Y, Z) ↦ [X × Y, Z]` on `Dᵒᵖ × Dᵒᵖ × D`. -/
def expProdFunctor (D : Type u) [Category.{v} D] [MonoidalCategory.{v} D] [MonoidalClosed D] :
    Dᵒᵖ × Dᵒᵖ × D ⥤ D :=
  let pair : Dᵒᵖ × Dᵒᵖ × D ⥤ Dᵒᵖ × D :=
    { obj := fun P => (op (unop P.1 ⊗ unop P.2.1), P.2.2)
      map := fun f => ((f.1.unop ⊗ₘ f.2.1.unop).op, f.2.2)
      map_id := fun P => Prod.ext
        (congrArg Quiver.Hom.op (MonoidalCategory.id_tensorHom_id (unop P.1) (unop P.2.1))) rfl
      map_comp := fun f g => Prod.ext
        (congrArg Quiver.Hom.op
          (MonoidalCategory.tensorHom_comp_tensorHom g.1.unop g.2.1.unop f.1.unop f.2.1.unop).symm)
        rfl }
  pair ⋙ expBifunctor D

/-- The functor `(X, Y, Z) ↦ [X, [Y, Z]]` on `Dᵒᵖ × Dᵒᵖ × D`. -/
def curryExpFunctor (D : Type u) [Category.{v} D] [MonoidalCategory.{v} D] [MonoidalClosed D] :
    Dᵒᵖ × Dᵒᵖ × D ⥤ D :=
  (𝟭 Dᵒᵖ).prod (expBifunctor D) ⋙ expBifunctor D

/-- The functor `(X, Y, Z) ↦ [X, Y × Z]` on `Dᵒᵖ × D × D`. -/
def expIntoProdFunctor (D : Type u) [Category.{v} D] [MonoidalCategory.{v} D] [MonoidalClosed D] :
    Dᵒᵖ × D × D ⥤ D :=
  (𝟭 Dᵒᵖ).prod (tensor D) ⋙ expBifunctor D

/-- The functor `(X, Y, Z) ↦ [X, Y] × [X, Z]` on `Dᵒᵖ × D × D`. -/
def prodOfExpFunctor (D : Type u) [Category.{v} D] [MonoidalCategory.{v} D] [MonoidalClosed D] :
    Dᵒᵖ × D × D ⥤ D :=
  let dup : Dᵒᵖ × D × D ⥤ (Dᵒᵖ × D) × (Dᵒᵖ × D) :=
    { obj := fun P => ((P.1, P.2.1), (P.1, P.2.2))
      map := fun f => ((f.1, f.2.1), (f.1, f.2.2)) }
  dup ⋙ (expBifunctor D).prod (expBifunctor D) ⋙ tensor D

/-- Canonical right-currying morphism `[X × Y, Z] ⟶ [X, [Y, Z]]` in a cartesian closed category,
adjoint to `(([X × Y, Z] × X) × Y) ⟶ [X × Y, Z] × (X × Y) ⟶ Z`. -/
def expCurryHom {D : Type u} [Category.{v} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
    (X Y Z : D) : (ihom (X ⊗ Y)).obj Z ⟶ (ihom X).obj ((ihom Y).obj Z) :=
  letI : BraidedCategory D := .ofCartesianMonoidalCategory
  let rcurry {U V W : D} (k : U ⊗ V ⟶ W) : U ⟶ (ihom V).obj W :=
    MonoidalClosed.curry ((β_ V U).hom ≫ k)
  let rev (V W : D) : (ihom V).obj W ⊗ V ⟶ W :=
    (β_ ((ihom V).obj W) V).hom ≫ (ihom.ev V).app W
  rcurry (rcurry ((α_ ((ihom (X ⊗ Y)).obj Z) X Y).hom ≫ rev (X ⊗ Y) Z))

/-- A cartesian closed category `D` is strictly cartesian closed if its finite-product monoidal
structure and internal hom satisfy all three strict monoid functor equalities and all four strict
exponential functor equalities, with the canonical unitors, associator, and exponential coherence
morphisms all equal to `eqToHom`. -/
def IsStrictCartesianClosed (D : Type u) [Category.{v} D]
    [CartesianMonoidalCategory D] [MonoidalClosed D] : Prop :=
  (tensorLeft (𝟙_ D) = 𝟭 D) ∧
  (tensorRight (𝟙_ D) = 𝟭 D) ∧
  (leftAssocTensor D = rightAssocTensor D) ∧
  (ihom (𝟙_ D) = 𝟭 D) ∧
  (expProdFunctor D = curryExpFunctor D) ∧
  (MonoidalClosed.internalHom.flip.obj (𝟙_ D) = (Functor.const Dᵒᵖ).obj (𝟙_ D)) ∧
  (expIntoProdFunctor D = prodOfExpFunctor D) ∧
  (∀ X : D, ∃ h : 𝟙_ D ⊗ X = X, (λ_ X).hom = eqToHom h) ∧
  (∀ X : D, ∃ h : X ⊗ 𝟙_ D = X, (ρ_ X).hom = eqToHom h) ∧
  (∀ X Y Z : D, ∃ h : (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z), (α_ X Y Z).hom = eqToHom h) ∧
  (∀ X : D, ∃ h : (ihom (𝟙_ D)).obj X = X, (MonoidalClosed.unitIsoSelf (X := X)).hom = eqToHom h) ∧
  (∀ X Y Z : D, ∃ h : (ihom (X ⊗ Y)).obj Z = (ihom X).obj ((ihom Y).obj Z),
    expCurryHom X Y Z = eqToHom h) ∧
  (∀ X : D, ∃ h : (ihom X).obj (𝟙_ D) = 𝟙_ D, toUnit ((ihom X).obj (𝟙_ D)) = eqToHom h) ∧
  (∀ X Y Z : D, ∃ h : (ihom X).obj (Y ⊗ Z) = (ihom X).obj Y ⊗ (ihom X).obj Z,
    lift ((ihom X).map (fst Y Z)) ((ihom X).map (snd Y Z)) = eqToHom h)

/-- An algebra in the universal-algebra variety on a constant `one` and binary operations `prod`
and `exp`, satisfying the monoid axioms and the four exponential axioms. -/
structure StrictCCCAlgebra (A : Type*) where
  one : A
  prod : A → A → A
  exp : A → A → A
  one_prod : ∀ x, prod one x = x
  prod_one : ∀ x, prod x one = x
  prod_assoc : ∀ x y z, prod (prod x y) z = prod x (prod y z)
  one_exp : ∀ x, exp one x = x
  prod_exp : ∀ x y z, exp (prod x y) z = exp x (exp y z)
  exp_one : ∀ x, exp x one = one
  exp_prod : ∀ x y z, exp x (prod y z) = prod (exp x y) (exp x z)

/-- A homomorphism of algebras in the variety `StrictCCCAlgebra`. -/
structure StrictCCCAlgebraHom {A B : Type*}
    (MA : StrictCCCAlgebra A) (MB : StrictCCCAlgebra B) where
  toFun : A → B
  map_one : toFun MA.one = MB.one
  map_prod : ∀ x y, toFun (MA.prod x y) = MB.prod (toFun x) (toFun y)
  map_exp : ∀ x y, toFun (MA.exp x y) = MB.exp (toFun x) (toFun y)

/-- The algebra of objects `(D, 1, ×, [-, -])` of a strictly cartesian closed category `D`. -/
def objectAlgebra (D : Type u) [Category.{v} D] [CartesianMonoidalCategory D] [MonoidalClosed D]
    (hD : IsStrictCartesianClosed D) : StrictCCCAlgebra D where
  one := 𝟙_ D
  prod X Y := X ⊗ Y
  exp X Y := (ihom X).obj Y
  one_prod X := congrArg (fun F : D ⥤ D => F.obj X) hD.1
  prod_one X := congrArg (fun F : D ⥤ D => F.obj X) hD.2.1
  prod_assoc X Y Z := congrArg (fun F : D × D × D ⥤ D => F.obj (X, Y, Z)) hD.2.2.1
  one_exp X := congrArg (fun F : D ⥤ D => F.obj X) hD.2.2.2.1
  prod_exp X Y Z :=
    congrArg (fun F : Dᵒᵖ × Dᵒᵖ × D ⥤ D => F.obj (op X, op Y, Z)) hD.2.2.2.2.1
  exp_one X := congrArg (fun F : Dᵒᵖ ⥤ D => F.obj (op X)) hD.2.2.2.2.2.1
  exp_prod X Y Z :=
    congrArg (fun F : Dᵒᵖ × D × D ⥤ D => F.obj (op X, Y, Z)) hD.2.2.2.2.2.2.1

/-- An algebra `MA` on `A : Type u` is free in the variety `StrictCCCAlgebra` (with respect to
target algebras in `Type w`) on a generating type `I : Type u` via `η : I → A` if every function
`I → B` into any `StrictCCCAlgebra B` extends uniquely to a `StrictCCCAlgebraHom`. -/
def IsFreeStrictCCCAlgebraOn {A I : Type u} (MA : StrictCCCAlgebra A) (η : I → A) : Prop :=
  ∀ {B : Type w} (MB : StrictCCCAlgebra B) (f : I → B),
    ∃! φ : StrictCCCAlgebraHom MA MB, ∀ i : I, φ.toFun (η i) = f i

/-- Every cartesian closed category `C` is equivalent to a strictly cartesian closed category `D`
whose algebra of objects `(D, 1, ×, [-, -])` is moreover a free algebra in the variety defined by
the monoid and exponential identities. -/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C],
      ∃ (D : Type u) (_ : Category.{v} D) (_ : CartesianMonoidalCategory D) (_ : MonoidalClosed D)
        (hD : IsStrictCartesianClosed D) (I : Type u) (η : I → D),
        Nonempty (C ≌ D) ∧ IsFreeStrictCCCAlgebraOn.{u, w} (objectAlgebra D hD) η := by
  sorry

end OMA.S_mo_362771
