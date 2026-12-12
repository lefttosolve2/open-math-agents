import OMAStatements.S_mo_157728

open OMA.S_mo_157728

open CategoryTheory

namespace OMA.P_mo_157728

lemma edge_mono : Mono (Join.edge (PEmpty : Type) (PEmpty : Type)) := by
  constructor
  intro Z g h _
  cases Z with
  | left z =>
    change ULift (z ⟶ PEmpty) at g h
    cases g with
    | up g =>
    cases h with
    | up h =>
    have : g = h := by
      ext x
      exact (g x).elim
    subst this
    rfl
  | right z => exact (Join.false_of_right_to_left g).elim

lemma edge_epi : Epi (Join.edge (PEmpty : Type) (PEmpty : Type)) := by
  constructor
  intro Z g h _
  cases Z with
  | left z => exact (Join.false_of_right_to_left g).elim
  | right z =>
    change ULift (PEmpty ⟶ z) at g h
    cases g with
    | up g =>
    cases h with
    | up h =>
    have : g = h := by
      ext x
      exact x.elim
    subst this
    rfl

end OMA.P_mo_157728

theorem OMA.solution : type_of% @OMA.S_mo_157728.main := by
  intro hc
  have hm := OMA.P_mo_157728.edge_mono
  have he := OMA.P_mo_157728.edge_epi
  have hr : IsRegularMonoCategory (Join Type Type) :=
    HasSubobjectClassifier.isRegularMonoCategory
  have hi : IsIso (Join.edge (PEmpty : Type) (PEmpty : Type)) :=
    isIso_of_regularMono_of_epi _ (regularMonoOfMono _)
  exact Join.false_of_right_to_left (inv (Join.edge (PEmpty : Type) (PEmpty : Type)))
