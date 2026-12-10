import OMAStatements.S_mo_424472
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace OMA.P_mo_424472

open CategoryTheory
open scoped MonoidalCategory
open OMA.S_mo_424472

universe u₁ v₁ u₂ v₂ u₃ v₃ u

-- ============================================================================
-- Section 1: 2-Category Structure of Foobar Monoidal Functors
-- ============================================================================

private def foobarId
    (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] :
    FoobarMonoidal (𝟭 C) where
  ε := 𝟙 (𝟙_ C)
  δ X Y := 𝟙 (X ⊗ Y)
  δ_natural_left f X' := by simp
  δ_natural_right X' f := by simp
  left_unitality X := by simp
  right_unitality X := by simp
  coassociativity X Y Z := by simp

private def foobarComp
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    {F : C ⥤ D} {G : D ⥤ E}
    (SF : FoobarMonoidal F) (SG : FoobarMonoidal G) :
    FoobarMonoidal (F ⋙ G) where
  ε := SG.ε ≫ G.map SF.ε
  δ X Y := G.map (SF.δ X Y) ≫ SG.δ (F.obj X) (F.obj Y)
  δ_natural_left f X' := by
    dsimp
    calc
      (G.map (SF.δ _ X') ≫ SG.δ (F.obj _) (F.obj X')) ≫ (G.map (F.map f) ▷ G.obj (F.obj X'))
        = G.map (SF.δ _ X') ≫ (SG.δ (F.obj _) (F.obj X') ≫ (G.map (F.map f) ▷ G.obj (F.obj X'))) := by
            rw [Category.assoc]
      _ = G.map (SF.δ _ X') ≫ (G.map (F.map f ▷ F.obj X') ≫ SG.δ (F.obj _) (F.obj X')) := by
            rw [SG.δ_natural_left]
      _ = G.map (SF.δ _ X' ≫ (F.map f ▷ F.obj X')) ≫ SG.δ (F.obj _) (F.obj X') := by
            rw [← Category.assoc, ← G.map_comp]
      _ = G.map (F.map (f ▷ X') ≫ SF.δ _ X') ≫ SG.δ (F.obj _) (F.obj X') := by
            rw [SF.δ_natural_left]
      _ = G.map (F.map (f ▷ X')) ≫ G.map (SF.δ _ X') ≫ SG.δ (F.obj _) (F.obj X') := by
            rw [G.map_comp, Category.assoc]
  δ_natural_right X' f := by
    dsimp
    calc
      (G.map (SF.δ X' _) ≫ SG.δ (F.obj X') (F.obj _)) ≫ (G.obj (F.obj X') ◁ G.map (F.map f))
        = G.map (SF.δ X' _) ≫ (SG.δ (F.obj X') (F.obj _) ≫ (G.obj (F.obj X') ◁ G.map (F.map f))) := by
            rw [Category.assoc]
      _ = G.map (SF.δ X' _) ≫ (G.map (F.obj X' ◁ F.map f) ≫ SG.δ (F.obj X') (F.obj _)) := by
            rw [SG.δ_natural_right]
      _ = G.map (SF.δ X' _ ≫ (F.obj X' ◁ F.map f)) ≫ SG.δ (F.obj X') (F.obj _) := by
            rw [← Category.assoc, ← G.map_comp]
      _ = G.map (F.map (X' ◁ f) ≫ SF.δ X' _) ≫ SG.δ (F.obj X') (F.obj _) := by
            rw [SF.δ_natural_right]
      _ = G.map (F.map (X' ◁ f)) ≫ G.map (SF.δ X' _) ≫ SG.δ (F.obj X') (F.obj _) := by
            rw [G.map_comp, Category.assoc]
  left_unitality X := by
    dsimp
    calc
      G.map (F.map (λ_ X).inv) ≫ G.map (SF.δ (𝟙_ C) X) ≫ SG.δ (F.obj (𝟙_ C)) (F.obj X)
        = G.map (F.map (λ_ X).inv ≫ SF.δ (𝟙_ C) X) ≫ SG.δ (F.obj (𝟙_ C)) (F.obj X) := by
            rw [← Category.assoc, ← G.map_comp]
      _ = G.map ((λ_ (F.obj X)).inv ≫ (SF.ε ▷ F.obj X)) ≫ SG.δ (F.obj (𝟙_ C)) (F.obj X) := by
            rw [SF.left_unitality]
      _ = G.map (λ_ (F.obj X)).inv ≫ G.map (SF.ε ▷ F.obj X) ≫ SG.δ (F.obj (𝟙_ C)) (F.obj X) := by
            rw [G.map_comp, Category.assoc]
      _ = G.map (λ_ (F.obj X)).inv ≫ SG.δ (𝟙_ D) (F.obj X) ≫ (G.map SF.ε ▷ G.obj (F.obj X)) := by
            rw [← SG.δ_natural_left]
      _ = (G.map (λ_ (F.obj X)).inv ≫ SG.δ (𝟙_ D) (F.obj X)) ≫ (G.map SF.ε ▷ G.obj (F.obj X)) := by
            rw [Category.assoc]
      _ = ((λ_ (G.obj (F.obj X))).inv ≫ (SG.ε ▷ G.obj (F.obj X))) ≫ (G.map SF.ε ▷ G.obj (F.obj X)) := by
            rw [SG.left_unitality]
      _ = (λ_ (G.obj (F.obj X))).inv ≫ ((SG.ε ≫ G.map SF.ε) ▷ G.obj (F.obj X)) := by
            rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight]
  right_unitality X := by
    dsimp
    calc
      G.map (F.map (ρ_ X).inv) ≫ G.map (SF.δ X (𝟙_ C)) ≫ SG.δ (F.obj X) (F.obj (𝟙_ C))
        = G.map (F.map (ρ_ X).inv ≫ SF.δ X (𝟙_ C)) ≫ SG.δ (F.obj X) (F.obj (𝟙_ C)) := by
            rw [← Category.assoc, ← G.map_comp]
      _ = G.map ((ρ_ (F.obj X)).inv ≫ (F.obj X ◁ SF.ε)) ≫ SG.δ (F.obj X) (F.obj (𝟙_ C)) := by
            rw [SF.right_unitality]
      _ = G.map (ρ_ (F.obj X)).inv ≫ G.map (F.obj X ◁ SF.ε) ≫ SG.δ (F.obj X) (F.obj (𝟙_ C)) := by
            rw [G.map_comp, Category.assoc]
      _ = G.map (ρ_ (F.obj X)).inv ≫ SG.δ (F.obj X) (𝟙_ D) ≫ (G.obj (F.obj X) ◁ G.map SF.ε) := by
            rw [← SG.δ_natural_right]
      _ = (G.map (ρ_ (F.obj X)).inv ≫ SG.δ (F.obj X) (𝟙_ D)) ≫ (G.obj (F.obj X) ◁ G.map SF.ε) := by
            rw [Category.assoc]
      _ = ((ρ_ (G.obj (F.obj X))).inv ≫ (G.obj (F.obj X) ◁ SG.ε)) ≫ (G.obj (F.obj X) ◁ G.map SF.ε) := by
            rw [SG.right_unitality]
      _ = (ρ_ (G.obj (F.obj X))).inv ≫ (G.obj (F.obj X) ◁ (SG.ε ≫ G.map SF.ε)) := by
            rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  coassociativity X Y Z := by
    dsimp
    calc
      (G.map (SF.δ (X ⊗ Y) Z) ≫ SG.δ (F.obj (X ⊗ Y)) (F.obj Z)) ≫
          ((G.map (SF.δ X Y) ≫ SG.δ (F.obj X) (F.obj Y)) ▷ G.obj (F.obj Z)) ≫
          (α_ (G.obj (F.obj X)) (G.obj (F.obj Y)) (G.obj (F.obj Z))).hom
        = G.map (SF.δ (X ⊗ Y) Z) ≫
            (SG.δ (F.obj (X ⊗ Y)) (F.obj Z) ≫ (G.map (SF.δ X Y) ▷ G.obj (F.obj Z))) ≫
            (SG.δ (F.obj X) (F.obj Y) ▷ G.obj (F.obj Z)) ≫
            (α_ (G.obj (F.obj X)) (G.obj (F.obj Y)) (G.obj (F.obj Z))).hom := by
              rw [MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc]
      _ = G.map (SF.δ (X ⊗ Y) Z) ≫
            (G.map (SF.δ X Y ▷ F.obj Z) ≫ SG.δ (F.obj X ⊗ F.obj Y) (F.obj Z)) ≫
            (SG.δ (F.obj X) (F.obj Y) ▷ G.obj (F.obj Z)) ≫
            (α_ (G.obj (F.obj X)) (G.obj (F.obj Y)) (G.obj (F.obj Z))).hom := by
              rw [SG.δ_natural_left]
      _ = G.map (SF.δ (X ⊗ Y) Z ≫ (SF.δ X Y ▷ F.obj Z)) ≫
            SG.δ (F.obj X ⊗ F.obj Y) (F.obj Z) ≫
            (SG.δ (F.obj X) (F.obj Y) ▷ G.obj (F.obj Z)) ≫
            (α_ (G.obj (F.obj X)) (G.obj (F.obj Y)) (G.obj (F.obj Z))).hom := by
              rw [G.map_comp, Category.assoc, Category.assoc]
      _ = G.map (SF.δ (X ⊗ Y) Z ≫ (SF.δ X Y ▷ F.obj Z)) ≫
            G.map (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
            SG.δ (F.obj X) (F.obj Y ⊗ F.obj Z) ≫
            (G.obj (F.obj X) ◁ SG.δ (F.obj Y) (F.obj Z)) := by
              rw [SG.coassociativity]
      _ = G.map (SF.δ (X ⊗ Y) Z ≫ (SF.δ X Y ▷ F.obj Z) ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom) ≫
            SG.δ (F.obj X) (F.obj Y ⊗ F.obj Z) ≫
            (G.obj (F.obj X) ◁ SG.δ (F.obj Y) (F.obj Z)) := by
              rw [← Category.assoc, ← G.map_comp, Category.assoc]
      _ = G.map (F.map (α_ X Y Z).hom ≫ SF.δ X (Y ⊗ Z) ≫ (F.obj X ◁ SF.δ Y Z)) ≫
            SG.δ (F.obj X) (F.obj Y ⊗ F.obj Z) ≫
            (G.obj (F.obj X) ◁ SG.δ (F.obj Y) (F.obj Z)) := by
              rw [SF.coassociativity]
      _ = G.map (F.map (α_ X Y Z).hom) ≫ G.map (SF.δ X (Y ⊗ Z)) ≫
            (G.map (F.obj X ◁ SF.δ Y Z) ≫ SG.δ (F.obj X) (F.obj Y ⊗ F.obj Z)) ≫
            (G.obj (F.obj X) ◁ SG.δ (F.obj Y) (F.obj Z)) := by
              rw [G.map_comp, G.map_comp, Category.assoc, Category.assoc, Category.assoc]
      _ = G.map (F.map (α_ X Y Z).hom) ≫ G.map (SF.δ X (Y ⊗ Z)) ≫
            (SG.δ (F.obj X) (F.obj (Y ⊗ Z)) ≫ (G.obj (F.obj X) ◁ G.map (SF.δ Y Z))) ≫
            (G.obj (F.obj X) ◁ SG.δ (F.obj Y) (F.obj Z)) := by
              rw [← SG.δ_natural_right]
      _ = G.map (F.map (α_ X Y Z).hom) ≫
            (G.map (SF.δ X (Y ⊗ Z)) ≫ SG.δ (F.obj X) (F.obj (Y ⊗ Z))) ≫
            (G.obj (F.obj X) ◁ (G.map (SF.δ Y Z) ≫ SG.δ (F.obj Y) (F.obj Z))) := by
              rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]

private lemma foobarNatTrans_id
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {F : C ⥤ D} (SF : FoobarMonoidal F) :
    IsFoobarNatTrans SF SF (𝟙 F) := by
  refine ⟨by simp, fun X Y => by simp⟩

private lemma foobarNatTrans_vcomp
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {F₁ F₂ F₃ : C ⥤ D}
    {SF₁ : FoobarMonoidal F₁} {SF₂ : FoobarMonoidal F₂} {SF₃ : FoobarMonoidal F₃}
    {θ : F₁ ⟶ F₂} {η : F₂ ⟶ F₃}
    (hθ : IsFoobarNatTrans SF₁ SF₂ θ) (hη : IsFoobarNatTrans SF₂ SF₃ η) :
    IsFoobarNatTrans SF₁ SF₃ (θ ≫ η) := by
  refine ⟨?_, fun X Y => ?_⟩
  · simp only [NatTrans.comp_app, ← Category.assoc, hθ.1, hη.1]
  · simp only [NatTrans.comp_app]
    calc
      SF₁.δ X Y ≫ ((θ.app X ≫ η.app X) ⊗ₘ (θ.app Y ≫ η.app Y))
        = (SF₁.δ X Y ≫ (θ.app X ⊗ₘ θ.app Y)) ≫ (η.app X ⊗ₘ η.app Y) := by
            rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
      _ = (θ.app (X ⊗ Y) ≫ SF₂.δ X Y) ≫ (η.app X ⊗ₘ η.app Y) := by
            rw [hθ.2]
      _ = θ.app (X ⊗ Y) ≫ SF₂.δ X Y ≫ (η.app X ⊗ₘ η.app Y) := by
            rw [Category.assoc]
      _ = θ.app (X ⊗ Y) ≫ η.app (X ⊗ Y) ≫ SF₃.δ X Y := by
            rw [hη.2]
      _ = (θ.app (X ⊗ Y) ≫ η.app (X ⊗ Y)) ≫ SF₃.δ X Y := by
            rw [Category.assoc]

private lemma foobarNatTrans_hcomp
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
    {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ E}
    {SF₁ : FoobarMonoidal F₁} {SF₂ : FoobarMonoidal F₂}
    {SG₁ : FoobarMonoidal G₁} {SG₂ : FoobarMonoidal G₂}
    {SGF₁ : FoobarMonoidal (F₁ ⋙ G₁)} {SGF₂ : FoobarMonoidal (F₂ ⋙ G₂)}
    (hε₁ : SGF₁.ε = SG₁.ε ≫ G₁.map SF₁.ε)
    (hδ₁ : ∀ X Y, SGF₁.δ X Y = G₁.map (SF₁.δ X Y) ≫ SG₁.δ (F₁.obj X) (F₁.obj Y))
    (hε₂ : SGF₂.ε = SG₂.ε ≫ G₂.map SF₂.ε)
    (hδ₂ : ∀ X Y, SGF₂.δ X Y = G₂.map (SF₂.δ X Y) ≫ SG₂.δ (F₂.obj X) (F₂.obj Y))
    {θ : F₁ ⟶ F₂} {η : G₁ ⟶ G₂}
    (hθ : IsFoobarNatTrans SF₁ SF₂ θ) (hη : IsFoobarNatTrans SG₁ SG₂ η) :
    IsFoobarNatTrans SGF₁ SGF₂ (θ ◫ η) := by
  refine ⟨?_, fun X Y => ?_⟩
  · rw [hε₁, hε₂, NatTrans.hcomp_app]
    calc
      (SG₁.ε ≫ G₁.map SF₁.ε) ≫ η.app (F₁.obj (𝟙_ C)) ≫ G₂.map (θ.app (𝟙_ C))
        = SG₁.ε ≫ (G₁.map SF₁.ε ≫ η.app (F₁.obj (𝟙_ C))) ≫ G₂.map (θ.app (𝟙_ C)) := by
            rw [Category.assoc, Category.assoc]
      _ = SG₁.ε ≫ (η.app (𝟙_ D) ≫ G₂.map SF₁.ε) ≫ G₂.map (θ.app (𝟙_ C)) := by
            rw [η.naturality]
      _ = (SG₁.ε ≫ η.app (𝟙_ D)) ≫ G₂.map (SF₁.ε ≫ θ.app (𝟙_ C)) := by
            rw [Category.assoc, ← Category.assoc SG₁.ε, G₂.map_comp]
      _ = SG₂.ε ≫ G₂.map SF₂.ε := by
            rw [hη.1, hθ.1]
  · rw [hδ₁, hδ₂]
    simp only [NatTrans.hcomp_app]
    have hslide :
        SG₂.δ (F₁.obj X) (F₁.obj Y) ≫ (G₂.map (θ.app X) ⊗ₘ G₂.map (θ.app Y)) =
          G₂.map (θ.app X ⊗ₘ θ.app Y) ≫ SG₂.δ (F₂.obj X) (F₂.obj Y) := by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, G₂.map_comp]
      calc
        SG₂.δ (F₁.obj X) (F₁.obj Y) ≫ (G₂.map (θ.app X) ▷ G₂.obj (F₁.obj Y)) ≫
            (G₂.obj (F₂.obj X) ◁ G₂.map (θ.app Y))
          = (SG₂.δ (F₁.obj X) (F₁.obj Y) ≫ (G₂.map (θ.app X) ▷ G₂.obj (F₁.obj Y))) ≫
              (G₂.obj (F₂.obj X) ◁ G₂.map (θ.app Y)) := by rw [Category.assoc]
        _ = (G₂.map (θ.app X ▷ F₁.obj Y) ≫ SG₂.δ (F₂.obj X) (F₁.obj Y)) ≫
              (G₂.obj (F₂.obj X) ◁ G₂.map (θ.app Y)) := by rw [SG₂.δ_natural_left]
        _ = G₂.map (θ.app X ▷ F₁.obj Y) ≫ SG₂.δ (F₂.obj X) (F₁.obj Y) ≫
              (G₂.obj (F₂.obj X) ◁ G₂.map (θ.app Y)) := by rw [Category.assoc]
        _ = G₂.map (θ.app X ▷ F₁.obj Y) ≫ G₂.map (F₂.obj X ◁ θ.app Y) ≫
              SG₂.δ (F₂.obj X) (F₂.obj Y) := by rw [SG₂.δ_natural_right]
        _ = (G₂.map (θ.app X ▷ F₁.obj Y) ≫ G₂.map (F₂.obj X ◁ θ.app Y)) ≫
              SG₂.δ (F₂.obj X) (F₂.obj Y) := by rw [Category.assoc]
    calc
      (G₁.map (SF₁.δ X Y) ≫ SG₁.δ (F₁.obj X) (F₁.obj Y)) ≫
          ((η.app (F₁.obj X) ≫ G₂.map (θ.app X)) ⊗ₘ (η.app (F₁.obj Y) ≫ G₂.map (θ.app Y)))
        = G₁.map (SF₁.δ X Y) ≫ (SG₁.δ (F₁.obj X) (F₁.obj Y) ≫ (η.app (F₁.obj X) ⊗ₘ η.app (F₁.obj Y))) ≫
            (G₂.map (θ.app X) ⊗ₘ G₂.map (θ.app Y)) := by
              rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, Category.assoc]
      _ = G₁.map (SF₁.δ X Y) ≫ (η.app (F₁.obj X ⊗ F₁.obj Y) ≫ SG₂.δ (F₁.obj X) (F₁.obj Y)) ≫
            (G₂.map (θ.app X) ⊗ₘ G₂.map (θ.app Y)) := by
              rw [hη.2]
      _ = (G₁.map (SF₁.δ X Y) ≫ η.app (F₁.obj X ⊗ F₁.obj Y)) ≫
            (SG₂.δ (F₁.obj X) (F₁.obj Y) ≫ (G₂.map (θ.app X) ⊗ₘ G₂.map (θ.app Y))) := by
              rw [Category.assoc, Category.assoc]
      _ = (η.app (F₁.obj (X ⊗ Y)) ≫ G₂.map (SF₁.δ X Y)) ≫
            (G₂.map (θ.app X ⊗ₘ θ.app Y) ≫ SG₂.δ (F₂.obj X) (F₂.obj Y)) := by
              rw [η.naturality, hslide]
      _ = η.app (F₁.obj (X ⊗ Y)) ≫ G₂.map (SF₁.δ X Y ≫ (θ.app X ⊗ₘ θ.app Y)) ≫
            SG₂.δ (F₂.obj X) (F₂.obj Y) := by
              rw [G₂.map_comp, Category.assoc, Category.assoc]
      _ = η.app (F₁.obj (X ⊗ Y)) ≫ G₂.map (θ.app (X ⊗ Y) ≫ SF₂.δ X Y) ≫
            SG₂.δ (F₂.obj X) (F₂.obj Y) := by
              rw [hθ.2]
      _ = (η.app (F₁.obj (X ⊗ Y)) ≫ G₂.map (θ.app (X ⊗ Y))) ≫
            G₂.map (SF₂.δ X Y) ≫ SG₂.δ (F₂.obj X) (F₂.obj Y) := by
              rw [G₂.map_comp, Category.assoc, Category.assoc]

-- ============================================================================
-- Section 2: Universal Unit Symmetry & Normal Oplax Equivalence
-- ============================================================================

private lemma unit_symmetry_law
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {F : C ⥤ D} (S : FoobarMonoidal F) :
    (λ_ (F.obj (𝟙_ C))).inv ≫ (S.ε ▷ F.obj (𝟙_ C)) =
      (ρ_ (F.obj (𝟙_ C))).inv ≫ (F.obj (𝟙_ C) ◁ S.ε) := by
  have hlr : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv := by
    have h : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := MonoidalCategory.unitors_equal
    rw [← cancel_mono (λ_ (𝟙_ C)).hom, Iso.inv_hom_id, h, Iso.inv_hom_id]
  rw [← S.left_unitality (𝟙_ C), hlr, S.right_unitality (𝟙_ C)]

private lemma foobar_to_oplax
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {F : C ⥤ D} (S : FoobarMonoidal F) [IsIso S.ε] :
    ∃ O : F.OplaxMonoidal, O.η = inv S.ε ∧ ∀ X Y, O.δ X Y = S.δ X Y := by
  refine ⟨{
    η := inv S.ε
    δ := S.δ
    δ_natural_left := S.δ_natural_left
    δ_natural_right := S.δ_natural_right
    oplax_associativity := S.coassociativity
    oplax_left_unitality := fun X => by
      symm
      calc
        F.map (λ_ X).inv ≫ S.δ (𝟙_ C) X ≫ (inv S.ε ▷ F.obj X)
          = (F.map (λ_ X).inv ≫ S.δ (𝟙_ C) X) ≫ (inv S.ε ▷ F.obj X) := by
              rw [Category.assoc]
        _ = ((λ_ (F.obj X)).inv ≫ (S.ε ▷ F.obj X)) ≫ (inv S.ε ▷ F.obj X) := by
              rw [S.left_unitality]
        _ = (λ_ (F.obj X)).inv ≫ ((S.ε ≫ inv S.ε) ▷ F.obj X) := by
              rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight]
        _ = (λ_ (F.obj X)).inv := by
              rw [IsIso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
    oplax_right_unitality := fun X => by
      symm
      calc
        F.map (ρ_ X).inv ≫ S.δ X (𝟙_ C) ≫ (F.obj X ◁ inv S.ε)
          = (F.map (ρ_ X).inv ≫ S.δ X (𝟙_ C)) ≫ (F.obj X ◁ inv S.ε) := by
              rw [Category.assoc]
        _ = ((ρ_ (F.obj X)).inv ≫ (F.obj X ◁ S.ε)) ≫ (F.obj X ◁ inv S.ε) := by
              rw [S.right_unitality]
        _ = (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ (S.ε ≫ inv S.ε)) := by
              rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        _ = (ρ_ (F.obj X)).inv := by
              rw [IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  }, rfl, fun _ _ => rfl⟩

private noncomputable def oplaxToFoobar
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    {F : C ⥤ D} (O : F.OplaxMonoidal) [IsIso O.η] :
    FoobarMonoidal F where
  ε := inv O.η
  δ := O.δ
  δ_natural_left := O.δ_natural_left
  δ_natural_right := O.δ_natural_right
  coassociativity := O.oplax_associativity
  left_unitality X := by
    have h := O.oplax_left_unitality X
    calc
      F.map (λ_ X).inv ≫ O.δ (𝟙_ C) X
        = (F.map (λ_ X).inv ≫ O.δ (𝟙_ C) X) ≫ ((O.η ≫ inv O.η) ▷ F.obj X) := by
            rw [IsIso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.comp_id]
      _ = (F.map (λ_ X).inv ≫ O.δ (𝟙_ C) X ≫ (O.η ▷ F.obj X)) ≫ (inv O.η ▷ F.obj X) := by
            rw [MonoidalCategory.comp_whiskerRight, Category.assoc, Category.assoc, Category.assoc]
      _ = (λ_ (F.obj X)).inv ≫ (inv O.η ▷ F.obj X) := by
            rw [← h]
  right_unitality X := by
    have h := O.oplax_right_unitality X
    calc
      F.map (ρ_ X).inv ≫ O.δ X (𝟙_ C)
        = (F.map (ρ_ X).inv ≫ O.δ X (𝟙_ C)) ≫ (F.obj X ◁ (O.η ≫ inv O.η)) := by
            rw [IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
      _ = (F.map (ρ_ X).inv ≫ O.δ X (𝟙_ C) ≫ (F.obj X ◁ O.η)) ≫ (F.obj X ◁ inv O.η) := by
            rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc]
      _ = (ρ_ (F.obj X)).inv ≫ (F.obj X ◁ inv O.η) := by
            rw [← h]

-- ============================================================================
-- Section 3: Cartesian Collapse in Type u
-- ============================================================================

private lemma cartesian_collapse_type
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (F : C ⥤ Type u) (S : FoobarMonoidal F) :
    IsIso S.ε := by
  have hsym := unit_symmetry_law S
  have huniq : ∀ a : F.obj (𝟙_ C), S.ε PUnit.unit = a := by
    intro a
    have ha := congrArg (fun f => f a) hsym
    change (S.ε PUnit.unit, a) = (a, S.ε PUnit.unit) at ha
    exact (Prod.mk.inj ha).1
  refine ⟨⟨TypeCat.ofHom (fun _ => PUnit.unit), ?_, ?_⟩⟩
  · ext
  · ext a
    exact huniq a

-- ============================================================================
-- Section 4: Linear Dichotomy in ModuleCat k over any Field k
-- ============================================================================

private def zeroFoobarModule
    {k : Type u} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat k) :
    FoobarMonoidal F where
  ε := 0
  δ _ _ := 0
  δ_natural_left _ _ := by simp
  δ_natural_right _ _ := by simp
  left_unitality _ := by simp
  right_unitality _ := by simp
  coassociativity _ _ _ := by simp

private lemma linear_dichotomy_moduleCat
    {k : Type u} [Field k]
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat k) (S : FoobarMonoidal F) :
    (S.ε = 0 ∧ ∀ X : C, S.δ (𝟙_ C) X = 0 ∧ S.δ X (𝟙_ C) = 0) ∨ IsIso S.ε := by
  let V : ModuleCat k := F.obj (𝟙_ C)
  let e : V := S.ε.hom (1 : k)
  by_cases he : e = 0
  · left
    have hε0 : S.ε = 0 := by
      ext
      exact he
    refine ⟨hε0, fun X => ⟨?_, ?_⟩⟩
    · have hl := S.left_unitality X
      rw [hε0] at hl
      have hr0 : (0 : 𝟙_ (ModuleCat k) ⟶ F.obj (𝟙_ C)) ▷ F.obj X = 0 := by simp
      rw [hr0, Limits.comp_zero] at hl
      calc
        S.δ (𝟙_ C) X = F.map (λ_ X).hom ≫ F.map (λ_ X).inv ≫ S.δ (𝟙_ C) X := by
          rw [← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]
        _ = F.map (λ_ X).hom ≫ 0 := by rw [hl]
        _ = 0 := Limits.comp_zero
    · have hr := S.right_unitality X
      rw [hε0] at hr
      have hl0 : F.obj X ◁ (0 : 𝟙_ (ModuleCat k) ⟶ F.obj (𝟙_ C)) = 0 := by simp
      rw [hl0, Limits.comp_zero] at hr
      calc
        S.δ X (𝟙_ C) = F.map (ρ_ X).hom ≫ F.map (ρ_ X).inv ≫ S.δ X (𝟙_ C) := by
          rw [← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]
        _ = F.map (ρ_ X).hom ≫ 0 := by rw [hr]
        _ = 0 := Limits.comp_zero
  · right
    have hε_inj : Function.Injective S.ε.hom := by
      intro r₁ r₂ h
      have hsub : S.ε.hom (r₁ - r₂) = 0 := by rw [map_sub, h, sub_self]
      have hsmul : (r₁ - r₂) • e = 0 := by
        have : r₁ - r₂ = (r₁ - r₂) • (1 : k) := by simp
        rw [this, map_smul] at hsub
        exact hsub
      rcases smul_eq_zero.mp hsmul with h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 he
    have hker : LinearMap.ker S.ε.hom = ⊥ := LinearMap.ker_eq_bot.mpr hε_inj
    obtain ⟨φ, hφ⟩ := S.ε.hom.exists_leftInverse_of_injective hker
    have hφe : φ e = 1 := by
      have := LinearMap.congr_fun hφ (1 : k)
      simpa [e] using this
    have hsym := unit_symmetry_law S
    have hspan : ∀ v : V, S.ε.hom (φ v) = v := by
      intro v
      have hv : e ⊗ₜ[k] v = v ⊗ₜ[k] e := by
        have h1 := congrArg (fun f => f.hom v) hsym
        simpa [V, e, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
          ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
          ModuleCat.MonoidalCategory.whiskerRight_apply,
          ModuleCat.MonoidalCategory.whiskerLeft_apply] using h1
      let B : V →ₗ[k] V →ₗ[k] V := (LinearMap.lsmul k V).comp φ
      have hB : TensorProduct.lift B (e ⊗ₜ[k] v) = TensorProduct.lift B (v ⊗ₜ[k] e) :=
        congrArg (TensorProduct.lift B) hv
      simp only [TensorProduct.lift.tmul, B, LinearMap.comp_apply, LinearMap.lsmul_apply,
        hφe, one_smul] at hB
      have hε_apply : S.ε.hom (φ v) = φ v • e := by
        have : φ v = φ v • (1 : k) := by simp
        rw [this, map_smul]
        simp [e]
      rw [hε_apply, ← hB]
    refine ⟨⟨ModuleCat.ofHom φ, ?_, ?_⟩⟩
    · ext
      exact hφe
    · ext v
      exact hspan v

-- ============================================================================
-- Section 5: Strict Separation Witness on (ℕ, ≤, +, 0)
-- ============================================================================

private def shiftOneFoobar : FoobarMonoidal shiftOne where
  ε := ⟨Nat.zero_le 1⟩
  δ m n := ⟨by
    change m.val + n.val + 1 ≤ (m.val + 1) + (n.val + 1)
    omega⟩
  δ_natural_left _ _ := rfl
  δ_natural_right _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  coassociativity _ _ _ := rfl

private lemma shiftOne_not_iso_eps : ¬ IsIso shiftOneFoobar.ε := by
  intro h
  have hle : (1 : Nat) ≤ 0 := (inv shiftOneFoobar.ε).down
  omega

private lemma shiftOne_no_lax : IsEmpty shiftOne.LaxMonoidal := by
  refine ⟨fun L => ?_⟩
  have hle : (2 : Nat) ≤ 1 := (L.μ ⟨0⟩ ⟨0⟩).down
  omega

private lemma shiftOne_no_oplax : IsEmpty shiftOne.OplaxMonoidal := by
  refine ⟨fun O => ?_⟩
  have hle : (1 : Nat) ≤ 0 := O.η.down
  omega

end OMA.P_mo_424472

theorem OMA.solution : type_of% @OMA.S_mo_424472.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C _ _
    exact ⟨OMA.P_mo_424472.foobarId C, rfl, fun _ _ => rfl⟩
  · intro C _ _ D _ _ E _ _ F G SF SG
    exact ⟨OMA.P_mo_424472.foobarComp SF SG, rfl, fun _ _ => rfl⟩
  · intro C _ _ D _ _ E _ _ F₁ F₂ F₃ G₁ G₂ SF₁ SF₂ SF₃ SG₁ SG₂ SGF₁ SGF₂ hε₁ hδ₁ hε₂ hδ₂
    exact ⟨OMA.P_mo_424472.foobarNatTrans_id SF₁,
      fun _ _ hθ hη => OMA.P_mo_424472.foobarNatTrans_vcomp hθ hη,
      fun _ _ hθ hη => OMA.P_mo_424472.foobarNatTrans_hcomp hε₁ hδ₁ hε₂ hδ₂ hθ hη⟩
  · intro C _ _ D _ _ F S
    exact OMA.P_mo_424472.unit_symmetry_law S
  · intro C _ _ D _ _ F
    exact ⟨fun S _ => OMA.P_mo_424472.foobar_to_oplax S,
      fun O _ => ⟨OMA.P_mo_424472.oplaxToFoobar O, rfl, fun _ _ => rfl⟩⟩
  · intro C _ _ F S
    exact OMA.P_mo_424472.cartesian_collapse_type F S
  · intro k _ C _ _ F
    exact ⟨fun S => OMA.P_mo_424472.linear_dichotomy_moduleCat F S,
      ⟨OMA.P_mo_424472.zeroFoobarModule F, rfl, fun _ _ => rfl⟩⟩
  · exact ⟨⟨OMA.P_mo_424472.shiftOneFoobar, OMA.P_mo_424472.shiftOne_not_iso_eps⟩,
      OMA.P_mo_424472.shiftOne_no_lax,
      OMA.P_mo_424472.shiftOne_no_oplax⟩
