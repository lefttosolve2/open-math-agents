import Mathlib

/-!
# A closed mate for the right-adjoint projection map

MathOverflow question 132646 asks for an adjunction explanation
of the projection formula in the setting of two-variable adjunctions.
https://mathoverflow.net/questions/132646

For F ⊣ G ⊣ H, with F strong monoidal, the canonical projection
G(A) ⊗ B ⟶ G(A ⊗ F(B)) is an isomorphism of functors in A exactly
when its conjugate internal-hom comparison [F(B), H(-)] ⟶ H([B, -])
is an isomorphism. The two chosen right internal-hom adjunctions are
the closedness assumptions at B and F(B).
-/

namespace OMA.S_mo_132646

open CategoryTheory CategoryTheory.Functor MonoidalCategory

universe u v u' v'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [MonoidalCategory C] [MonoidalCategory D]

def projection {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal]
    (adj : F ⊣ G) (B : C) :
    G ⋙ tensorRight B ⟶ tensorRight (F.obj B) ⋙ G :=
  (mateEquiv adj adj
    (TwoSquare.mk (tensorRight B) F F (tensorRight (F.obj B))
      (Monoidal.commTensorRight F B).inv)).natTrans

theorem main :
    ∀ {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
      [MonoidalCategory C] [MonoidalCategory D]
      {F : C ⥤ D} {G : D ⥤ C} {H : C ⥤ D} [F.Monoidal]
      (adj : F ⊣ G) (next : G ⊣ H) (B : C)
      {S : C ⥤ C} {T : D ⥤ D} (closedB : tensorRight B ⊣ S)
      (closedFB : tensorRight (F.obj B) ⊣ T),
    (∀ A : D, (adj.homEquiv _ _).symm ((projection adj B).app A) =
      (Monoidal.μIso F (G.obj A) B).inv ≫ (adj.counit.app A ▷ F.obj B)) ∧
    (IsIso (projection adj B) ↔
      IsIso (conjugateEquiv (closedFB.comp next) (next.comp closedB) (projection adj B))) := by
  sorry

end OMA.S_mo_132646
