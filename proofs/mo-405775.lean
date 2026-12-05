import OMAStatements.S_mo_405775

open OMA.S_mo_405775

namespace OMA.P_mo_405775

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open scoped MonoidalCategory

universe u v u' v'

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]
    (C : Type u') [Category.{v'} C] [EnrichedOrdinaryCategory V C]

theorem key {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V (f ≫ g) = eHomEquiv V g ≫ eHomWhiskerRight V f Z := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc, tensorHom_def',
    Category.assoc]

/-- the corepresentation -/
noncomputable def corep (P : Cᵒᵖ ⥤ V) (L : C)
    (i : (eHomFunctor V C).flip.obj L ≅ P) :
    (P ⋙ coyoneda.obj (op (𝟙_ V))).CorepresentableBy (op L) where
  homEquiv {Y} := (opEquiv (op L) Y).trans ((eHomEquiv V).trans
    { toFun := fun x => (x ≫ i.hom.app Y : 𝟙_ V ⟶ P.obj Y)
      invFun := fun x => (x ≫ i.inv.app Y : 𝟙_ V ⟶ ((eHomFunctor V C).flip.obj L).obj Y)
      left_inv := fun x => (Category.assoc _ _ _).trans
        ((congrArg (fun t => x ≫ t) (i.hom_inv_id_app Y)).trans (Category.comp_id x))
      right_inv := fun x => (Category.assoc _ _ _).trans
        ((congrArg (fun t => CategoryStruct.comp (Z := P.obj Y) x t) (i.inv_hom_id_app Y)).trans (Category.comp_id _)) })
  homEquiv_comp {Y Y'} g f := by
    have h : eHomWhiskerRight V g.unop L ≫ i.hom.app Y' = i.hom.app Y ≫ P.map g :=
      i.hom.naturality g
    change eHomEquiv V (g.unop ≫ f.unop) ≫ i.hom.app Y' =
      (eHomEquiv V f.unop ≫ i.hom.app Y) ≫ P.map g
    have k := key V C g.unop f.unop
    refine (congrArg (fun t => t ≫ i.hom.app Y') k).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (fun t => eHomEquiv V f.unop ≫ t) h

end OMA.P_mo_405775

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i
  exact ⟨terminalOpOfInitial
    (Functor.Elements.isInitialOfCorepresentableBy (OMA.P_mo_405775.corep V C P L i))⟩
