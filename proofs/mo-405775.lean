import OMAStatements.S_mo_405775
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite

universe u v u' v'

lemma OMA.aux_key {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C] {X L : C} (g : X ⟶ L) :
    eHomEquiv V (𝟙 L) ≫ eHomWhiskerRight V g L = eHomEquiv V g := by
  have h := eHomEquiv_comp V g (𝟙 L)
  rw [Category.comp_id] at h
  rw [h, eHomEquiv_id]
  dsimp [eHomWhiskerRight]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonoidalCategory.tensorHom_def, Category.assoc]

lemma OMA.aux_nat {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    (P : Cᵒᵖ ⥤ V) (L : C) (i : (eHomFunctor V C).flip.obj L ≅ P)
    (X : Cᵒᵖ) (f : op L ⟶ X) :
    (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map f = eHomEquiv V f.unop ≫ i.hom.app X :=
  calc (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map f
      = eHomEquiv V (𝟙 L) ≫ (i.hom.app (op L) ≫ P.map f) := Category.assoc _ _ _
    _ = eHomEquiv V (𝟙 L) ≫ (eHomWhiskerRight V f.unop L ≫ i.hom.app X) :=
        congrArg (fun t => eHomEquiv V (𝟙 L) ≫ t) (i.hom.naturality f).symm
    _ = (eHomEquiv V (𝟙 L) ≫ eHomWhiskerRight V f.unop L) ≫ i.hom.app X :=
        (Category.assoc _ _ _).symm
    _ = eHomEquiv V f.unop ≫ i.hom.app X :=
        congrArg (fun t => t ≫ i.hom.app X) (OMA.aux_key f.unop)

lemma OMA.aux_exist {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    (P : Cᵒᵖ ⥤ V) (L : C) (i : (eHomFunctor V C).flip.obj L ≅ P)
    (X : Cᵒᵖ) (w : 𝟙_ V ⟶ P.obj X) :
    (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫
      P.map ((eHomEquiv V).symm (w ≫ i.inv.app X)).op = w :=
  (OMA.aux_nat P L i X _).trans <|
  calc eHomEquiv V ((eHomEquiv V).symm (w ≫ i.inv.app X)) ≫ i.hom.app X
      = (w ≫ i.inv.app X) ≫ i.hom.app X :=
        congrArg (fun t => t ≫ i.hom.app X) ((eHomEquiv V).apply_symm_apply _)
    _ = w ≫ (i.inv.app X ≫ i.hom.app X) := Category.assoc _ _ _
    _ = w ≫ 𝟙 _ := congrArg (fun t => w ≫ t) (i.inv_hom_id_app X)
    _ = w := Category.comp_id _

lemma OMA.aux_uniq {V : Type u} [Category.{v} V] [MonoidalCategory V]
    {C : Type u'} [Category.{v'} C] [EnrichedOrdinaryCategory V C]
    (P : Cᵒᵖ ⥤ V) (L : C) (i : (eHomFunctor V C).flip.obj L ≅ P)
    (X : Cᵒᵖ) (w : 𝟙_ V ⟶ P.obj X) (f : op L ⟶ X)
    (h : (eHomEquiv V (𝟙 L) ≫ i.hom.app (op L)) ≫ P.map f = w) :
    f.unop = (eHomEquiv V).symm (w ≫ i.inv.app X) := by
  have h' : eHomEquiv V f.unop ≫ i.hom.app X = w := (OMA.aux_nat P L i X f).symm.trans h
  refine (Equiv.eq_symm_apply _).mpr ?_
  have e1 : (eHomEquiv V f.unop ≫ i.hom.app X) ≫ i.inv.app X = eHomEquiv V f.unop :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun t => eHomEquiv V f.unop ≫ t) (i.hom_inv_id_app X)).trans
        (Category.comp_id _))
  exact e1.symm.trans (congrArg (fun t => t ≫ i.inv.app X) h')

theorem OMA.solution : type_of% @OMA.S_mo_405775.main := by
  intro V _ _ C _ _ P L i F
  refine ⟨IsTerminal.ofUniqueHom (fun Y => ?_) (fun Y m => ?_)⟩
  · exact Quiver.Hom.op (CategoryOfElements.homMk _ _
      ((eHomEquiv V).symm (Y.unop.2 ≫ i.inv.app Y.unop.1)).op
      (OMA.aux_exist P L i Y.unop.1 Y.unop.2))
  · apply Quiver.Hom.unop_inj
    apply CategoryOfElements.ext
    apply Quiver.Hom.unop_inj
    exact OMA.aux_uniq P L i Y.unop.1 Y.unop.2 m.unop.val m.unop.property
