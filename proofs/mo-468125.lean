import OMAStatements.S_mo_468125
open OMA.S_mo_468125
open CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

lemma faithful_of_faithful_whiskering_mo_468125
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D)
    (h : ∀ (X : Type u₃) [Category.{v₃} X],
      ((Functor.whiskeringRight X C D).obj F).Faithful) :
    F.Faithful := by
  let X := PUnit.{u₃ + 1}
  letI : Category.{v₃} X :=
    { Hom := fun _ _ => PUnit.{v₃ + 1}
      id := fun _ => PUnit.unit
      comp := fun _ _ => PUnit.unit
      id_comp := fun _ => Subsingleton.elim _ _
      comp_id := fun _ => Subsingleton.elim _ _
      assoc := fun _ _ _ => Subsingleton.elim _ _ }
  letI := h X
  constructor
  intro A B f g e
  have he : ((Functor.whiskeringRight X C D).obj F).map ((Functor.const X).map f) =
      ((Functor.whiskeringRight X C D).obj F).map ((Functor.const X).map g) := by
    ext x
    exact e
  have hfg := ((Functor.whiskeringRight X C D).obj F).map_injective he
  exact NatTrans.congr_app hfg PUnit.unit

theorem OMA.solution : type_of% @OMA.S_mo_468125.main := by
  intro C D _ _ F
  constructor
  · intro h X _
    letI := h
    constructor
    intro G H α β e
    ext x
    exact F.map_injective (NatTrans.congr_app e x)
  · exact faithful_of_faithful_whiskering_mo_468125 F
