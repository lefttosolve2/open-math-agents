import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.OfAdjunction

/-!
# A total left derived functor without a point-set left derived functor

Source: https://mathoverflow.net/questions/426660

This states the question's request for a concrete functor between homotopical
categories. The notions of total and point-set left derived functor are those
of Definitions 2.3–2.5 in Michael Shulman's *Homotopy limits and colimits and
enriched homotopy theory* (https://arxiv.org/abs/math/0610194).
-/

namespace OMA.S_mo_426660

open CategoryTheory

/-- A class of weak equivalences includes identities and satisfies two-out-of-six. -/
def IsHomotopical {C : Type} [SmallCategory C] (W : MorphismProperty C) : Prop :=
  (∀ X : C, W (𝟙 X)) ∧
    ∀ ⦃X Y Z T : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T),
      W (f ≫ g) → W (g ≫ h) → W f ∧ W g ∧ W h ∧ W (f ≫ g ≫ h)

/-- A homotopical replacement with an actual comparison inducing a right Kan extension. -/
def HasPointSetLeftDerived {C D C' D' : Type}
    [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
    (W : MorphismProperty C) (V : MorphismProperty D)
    (F : C ⥤ D) (γ : C ⥤ C') (δ : D ⥤ D') : Prop :=
  ∃ (G : C ⥤ D) (a : G ⟶ F),
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → V (G.map f)) ∧
    ∃ (R : C' ⥤ D') (e : γ ⋙ R ≅ G ⋙ δ),
      R.IsRightKanExtension (e.hom ≫ Functor.whiskerRight a δ)

theorem main :
    ∃ (C D C' D' : Type)
      (_ : SmallCategory C) (_ : SmallCategory D)
      (_ : SmallCategory C') (_ : SmallCategory D')
      (W : MorphismProperty C) (V : MorphismProperty D)
      (F : C ⥤ D) (γ : C ⥤ C') (δ : D ⥤ D'),
      IsHomotopical W ∧ IsHomotopical V ∧ γ.IsLocalization W ∧ δ.IsLocalization V ∧
        (∃ (R : C' ⥤ D') (a : γ ⋙ R ⟶ F ⋙ δ), R.IsRightKanExtension a) ∧
        ¬ HasPointSetLeftDerived W V F γ δ := by
  sorry

end OMA.S_mo_426660
