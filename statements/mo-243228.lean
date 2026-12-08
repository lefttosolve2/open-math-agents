import Mathlib

/-!
# Is the natural isomorphism |FX•| ≅ F|X•| lax symmetric monoidal?

Source: https://mathoverflow.net/questions/243228
Credit: @bufoproover

Let V₁ and V₂ be cocomplete symmetric monoidal categories, each equipped
with a cosimplicial object Aᵢ. The simplex category has objects [n] for
all n ≥ 0 and all order-preserving maps between them. Simplicial objects
are contravariant on this category, and cosimplicial objects are covariant.
Cocompleteness means existence of colimits of all diagrams small in the
common morphism universe.

The realization Rᵢ of a simplicial object X is the coend of Xₙ ⊗ Aᵢⁿ.
Choose the coends with their cowedge maps. On a simplicial morphism f,
the induced map is specified on the n-th cowedge map by fₙ ⊗ id.
Give simplicial objects the pointwise symmetric monoidal structure and
suppose each Rᵢ is given a lax symmetric monoidal structure.

Let F : V₁ ⥤ V₂ be a lax symmetric monoidal left adjoint with a chosen
cosimplicial isomorphism e : A₁ ⋙ F ≅ A₂. Postcomposition by F on
simplicial objects has the pointwise lax monoidal structure: its unit
and tensor maps have components given by the unit and tensor maps of F.

The comparison τ : |F−| ⟶ F|−| is specified on the n-th coend map by
first applying id ⊗ eₙ⁻¹, then the tensor map of F, then F of the
n-th coend map. The question concerns this natural transformation;
invertibility is not imposed as a separate hypothesis.

Must τ commute with the unit and tensor structure maps of the two
composites? The expected answer is no: under the stated hypotheses,
the two diagrams need not both commute.
-/

namespace OMA.S_mo_243228

open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory MonoidalCategory

abbrev weightedDiagram {C : Type*} [Category* C] [MonoidalCategory C]
    (A : CosimplicialObject C) (X : SimplicialObject C) :
    SimplexCategoryᵒᵖ ⥤ (SimplexCategory ⥤ C) := by
  first
  | exact Functor.curryObj (X.prod A ⋙ MonoidalCategory.tensor C)
  | exact curryObj (X.prod A ⋙ MonoidalCategory.tensor C)
  | exact curry.obj (X.prod A ⋙ MonoidalCategory.tensor C)

abbrev RealizationLegs {C : Type*} [Category* C] [MonoidalCategory C]
    (A : CosimplicialObject C) (R : SimplicialObject C ⥤ C) :=
  ∀ (X : SimplicialObject C) (n : SimplexCategory),
    X.obj (op n) ⊗ A.obj n ⟶ R.obj X

def IsWeightedRealization {C : Type*} [Category* C] [MonoidalCategory C]
    (A : CosimplicialObject C) (R : SimplicialObject C ⥤ C)
    (ι : RealizationLegs A R) : Prop :=
  (∀ X : SimplicialObject C, ∃ h, Nonempty (IsColimit
    (Cowedge.mk (F := weightedDiagram A X) (R.obj X) (ι X) h))) ∧
  ∀ {X Y : SimplicialObject C} (f : X ⟶ Y) (n : SimplexCategory),
    ι X n ≫ R.map f = (f.app (op n) ▷ A.obj n) ≫ ι Y n

abbrev simplicialMap {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    SimplicialObject C ⥤ SimplicialObject D :=
  (Functor.whiskeringRight SimplexCategoryᵒᵖ C D).obj F

def HasPointwiseLaxStructure {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.LaxMonoidal] [(simplicialMap F).LaxMonoidal] : Prop :=
  (∀ n : SimplexCategoryᵒᵖ,
    (Functor.LaxMonoidal.ε (simplicialMap F)).app n = Functor.LaxMonoidal.ε F) ∧
  (∀ (X Y : SimplicialObject C) (n : SimplexCategoryᵒᵖ),
    (Functor.LaxMonoidal.μ (simplicialMap F) X Y).app n =
      Functor.LaxMonoidal.μ F (X.obj n) (Y.obj n))

def IsComparison {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal]
    {A₁ : CosimplicialObject C} {A₂ : CosimplicialObject D}
    {R₁ : SimplicialObject C ⥤ C} {R₂ : SimplicialObject D ⥤ D}
    (e : A₁ ⋙ F ≅ A₂) (ι₁ : RealizationLegs A₁ R₁)
    (ι₂ : RealizationLegs A₂ R₂)
    (τ : simplicialMap F ⋙ R₂ ⟶ R₁ ⋙ F) : Prop :=
  ∀ (X : SimplicialObject C) (n : SimplexCategory),
    ι₂ ((simplicialMap F).obj X) n ≫ τ.app X =
      (F.obj (X.obj (op n)) ◁ e.inv.app n) ≫
        Functor.LaxMonoidal.μ F (X.obj (op n)) (A₁.obj n) ≫
        F.map (ι₁ X n)

def AllComparisonsMonoidal.{u} : Prop :=
  ∀ (C D : Type (u + 1)) [Category.{u} C] [Category.{u} D]
    [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D]
    [HasColimitsOfSize.{u, u} C] [HasColimitsOfSize.{u, u} D]
    (A₁ : CosimplicialObject C) (A₂ : CosimplicialObject D)
    (F : C ⥤ D) [F.LaxMonoidal] [F.LaxBraided] [F.IsLeftAdjoint]
    [(simplicialMap F).LaxMonoidal]
    (e : A₁ ⋙ F ≅ A₂)
    (R₁ : SimplicialObject C ⥤ C) (R₂ : SimplicialObject D ⥤ D)
    (ι₁ : RealizationLegs A₁ R₁) (ι₂ : RealizationLegs A₂ R₂)
    [R₁.LaxMonoidal] [R₁.LaxBraided] [R₂.LaxMonoidal] [R₂.LaxBraided]
    (τ : simplicialMap F ⋙ R₂ ⟶ R₁ ⋙ F),
    HasPointwiseLaxStructure F →
    IsWeightedRealization A₁ R₁ ι₁ →
    IsWeightedRealization A₂ R₂ ι₂ →
    IsComparison F (R₁ := R₁) (R₂ := R₂) e ι₁ ι₂ τ →
    NatTrans.IsMonoidal τ

theorem main : ¬ AllComparisonsMonoidal := by
  sorry

end OMA.S_mo_243228
