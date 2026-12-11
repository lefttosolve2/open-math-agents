import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Zeroth homotopy functor on simplicial objects in a model category

Source: https://mathoverflow.net/questions/282976

Let `C` be a pointed complete and cocomplete Quillen model category, and endow the category
`SimplicialObject C` of simplicial objects in `C` with the projective model structure (where weak
equivalences and fibrations are defined levelwise, so that the constant simplicial object inclusion
`SimplicialObject.const C : C ⥤ SimplicialObject C` preserves fibrations and trivial fibrations and
its left adjoint `π₀(X) = coeq(d₁, d₀ : X₁ ⇉ X₀)` is left Quillen).

Formalizes Question 1 (case 2): for fibrant simplicial objects `X, Y : SimplicialObject C`, does
`π₀(X) = coeq(d₁, d₀ : X₁ ⇉ X₀)` preserve weak equivalences `f : X ⟶ Y`?
-/

namespace OMA.S_mo_282976

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite

universe u

/-- For a simplicial object `X` in a category with coequalizers, `π₀(X)` is the coequalizer of the
two face maps `d₁, d₀ : X₁ ⇉ X₀`. -/
noncomputable def piZeroObj {C : Type (u + 1)} [Category.{u} C] [HasCoequalizers C]
    (X : SimplicialObject C) : C :=
  coequalizer (X.δ (1 : Fin 2)) (X.δ (0 : Fin 2))

/-- The morphism `π₀(f) : π₀(X) ⟶ π₀(Y)` induced on `coeq(d₁, d₀)` by a morphism `f : X ⟶ Y` of
simplicial objects. -/
noncomputable def piZeroMap {C : Type (u + 1)} [Category.{u} C] [HasCoequalizers C]
    {X Y : SimplicialObject C} (f : X ⟶ Y) : piZeroObj X ⟶ piZeroObj Y :=
  coequalizer.desc
    (f.app (op (SimplexCategory.mk 0)) ≫ coequalizer.π (Y.δ (1 : Fin 2)) (Y.δ (0 : Fin 2)))
    ((Category.assoc (X.δ (1 : Fin 2)) (f.app (op (SimplexCategory.mk 0))) _).symm.trans
      (((congrArg (· ≫ coequalizer.π (Y.δ (1 : Fin 2)) (Y.δ (0 : Fin 2)))
        (SimplicialObject.δ_naturality f (1 : Fin 2))).trans
        ((Category.assoc (f.app (op (SimplexCategory.mk 1))) (Y.δ (1 : Fin 2)) _).trans
          ((congrArg (f.app (op (SimplexCategory.mk 1)) ≫ ·)
            (coequalizer.condition (Y.δ (1 : Fin 2)) (Y.δ (0 : Fin 2)))).trans
            ((Category.assoc (f.app (op (SimplexCategory.mk 1))) (Y.δ (0 : Fin 2)) _).symm.trans
              (congrArg (· ≫ coequalizer.π (Y.δ (1 : Fin 2)) (Y.δ (0 : Fin 2)))
                (SimplicialObject.δ_naturality f (0 : Fin 2)).symm))))).trans
        (Category.assoc (X.δ (0 : Fin 2)) (f.app (op (SimplexCategory.mk 0))) _)))

/-- A model category structure on `SimplicialObject C` is the projective model structure induced
from `ModelCategory C` when its weak equivalences and fibrations are the levelwise weak
equivalences and levelwise fibrations. -/
def IsProjectiveSimplicialModel (C : Type (u + 1)) [Category.{u} C] [ModelCategory C]
    [ModelCategory (SimplicialObject C)] : Prop :=
  (∀ {X Y : SimplicialObject C} (f : X ⟶ Y),
      WeakEquivalence f ↔ ∀ n : SimplexCategoryᵒᵖ, WeakEquivalence (f.app n)) ∧
    ∀ {X Y : SimplicialObject C} (f : X ⟶ Y),
      Fibration f ↔ ∀ n : SimplexCategoryᵒᵖ, Fibration (f.app n)

/-- Does `π₀(X) = coeq(d₁, d₀ : X₁ ⇉ X₀)` preserve weak equivalences between fibrant simplicial
objects in `SimplicialObject C` (with the projective model structure) for every pointed complete
and cocomplete model category `C`? -/
theorem main :
    ∀ (C : Type (u + 1)) [Category.{u} C] [HasZeroObject C] [HasLimits C] [HasColimits C]
      [ModelCategory C] [ModelCategory (SimplicialObject C)],
      IsProjectiveSimplicialModel C →
      ∀ {X Y : SimplicialObject C} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y),
        WeakEquivalence f → WeakEquivalence (piZeroMap f) := by
  sorry

end OMA.S_mo_282976
