import OMAStatements.S_mo_405775
import Mathlib

universe u v u' v'
namespace OMA.X_mo_405775
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
theorem key {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C] {X L : C} (f : X ⟶ L) :
    eHomEquiv V (𝟙 L) ≫ eHomWhiskerRight V f L = eHomEquiv V f := by
  conv_rhs => rw [← Category.comp_id f, eHomEquiv_comp]
  rw [eHomWhiskerRight, leftUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]

theorem comp_eq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C] (P : Cᵒᵖ ⥤ V) (L : C)
    (i : (eHomFunctor V C).flip.obj L ≅ P) (Z : Cᵒᵖ) (g : Z.unop ⟶ L) :
    (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map g.op = eHomEquiv V g ≫ i.hom.app Z := by
  have h1 : eHomWhiskerRight V g L ≫ i.hom.app Z = i.hom.app (op L) ≫ P.map g.op :=
    i.hom.naturality g.op
  calc (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map g.op
      = eHomEquiv V (𝟙 L) ≫ (i.hom.app (op L) ≫ P.map g.op) := Category.assoc _ _ _
    _ = eHomEquiv V (𝟙 L) ≫ (eHomWhiskerRight V g L ≫ i.hom.app Z) :=
        congrArg (fun x => eHomEquiv V (𝟙 L) ≫ x) h1.symm
    _ = (eHomEquiv V (𝟙 L) ≫ eHomWhiskerRight V g L) ≫ i.hom.app Z := (Category.assoc _ _ _).symm
    _ = eHomEquiv V g ≫ i.hom.app Z := congrArg (fun x => x ≫ i.hom.app Z) (key g)

theorem exist_aux {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C] (P : Cᵒᵖ ⥤ V) (L : C)
    (i : (eHomFunctor V C).flip.obj L ≅ P) (Z : Cᵒᵖ) (y : 𝟙_ V ⟶ P.obj Z) :
    (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map ((eHomEquiv V).symm (y ≫ i.inv.app Z)).op = y := by
  rw [comp_eq, Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun x => y ≫ x) (i.inv_hom_id_app Z)).trans (Category.comp_id _))

theorem uniq_aux {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C] (P : Cᵒᵖ ⥤ V) (L : C)
    (i : (eHomFunctor V C).flip.obj L ≅ P) (Z : Cᵒᵖ) (y : 𝟙_ V ⟶ P.obj Z) (g : op L ⟶ Z)
    (h : (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map g = y) :
    g = ((eHomEquiv V).symm (y ≫ i.inv.app Z)).op := by
  apply Quiver.Hom.unop_inj
  rw [Quiver.Hom.unop_op, Equiv.eq_symm_apply]
  have h2 := comp_eq P L i Z g.unop
  rw [Quiver.Hom.op_unop, h] at h2
  rw [h2]
  exact ((Category.assoc _ _ _).trans ((congrArg (fun x => eHomEquiv V g.unop ≫ x)
    (i.hom_inv_id_app Z)).trans (Category.comp_id _))).symm

end OMA.X_mo_405775

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite OMA.X_mo_405775 in
theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i F
  refine ⟨IsTerminal.ofUniqueHom (fun Y => Quiver.Hom.op ⟨((eHomEquiv V).symm
    (Y.unop.2 ≫ i.inv.app Y.unop.1)).op, exist_aux P L i _ _⟩) ?_⟩
  intro Y m
  apply Quiver.Hom.unop_inj
  apply Subtype.ext
  exact uniq_aux P L i _ _ _ m.unop.2
