import OMAStatements.S_mo_406909
import Mathlib
namespace OMA.Aux_mo_406909
open CategoryTheory CategoryTheory.Limits Opposite

universe u v w w'

def negB : Boolᵒᵖ ⥤ Bool where
  obj c := !(unop c)
  map {X Y} f := homOfLE (by
    have h : unop Y ≤ unop X := leOfHom f.unop
    revert h; generalize unop X = a; generalize unop Y = b; decide +revert)

abbrev CC := ULiftHom.{v} (ULift.{u} Bool)

def ee : Bool ≌ CC.{u,v} := ULiftHomULiftCategory.equiv Bool

def FF : CC.{u,v}ᵒᵖ ⥤ CC.{u,v} ⥤ CC.{u,v} :=
  (ee.{u,v}).inverse.op ⋙ negB ⋙ (ee.{u,v}).functor ⋙ Functor.const CC.{u,v}

instance (J : Type w) [Category.{w'} J] : HasLimitsOfShape J CC.{u,v} :=
  Adjunction.hasLimitsOfShape_of_equivalence (ee.{u,v}).inverse

instance : HasEnd FF.{u,v} := by unfold HasEnd; infer_instance

theorem bad (b : Bool) (i : (!b) ≅ b) : False := by
  have h1 : (!b) ≤ b := leOfHom i.hom
  have h2 : b ≤ !b := leOfHom i.inv
  revert h1 h2; generalize b = e; decide +revert

theorem key (i : ((FF.{u,v}).obj (op (end_ FF.{u,v}))).obj (end_ FF.{u,v}) ≅ end_ FF.{u,v}) : False :=
  bad _ (ee.{u,v}.unitIso.app _ ≪≫ ee.{u,v}.inverse.mapIso i)

end OMA.Aux_mo_406909

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406909.main) := by
  intro h
  obtain ⟨i⟩ := @h OMA.Aux_mo_406909.CC _ OMA.Aux_mo_406909.FF _
  exact OMA.Aux_mo_406909.key i
