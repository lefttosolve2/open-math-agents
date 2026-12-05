import OMAStatements.S_mo_31732
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_31732.main := by
  intro M H _ _ A B h hcov
  refine ⟨?_, ?_, ?_⟩
  · haveI : (OMA.S_mo_31732.projection A).Faithful :=
      ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
    haveI : (OMA.S_mo_31732.projection A).Full :=
      ⟨fun {x y} g => ⟨⟨Discrete.eq_of_hom g⟩, Subsingleton.elim _ _⟩⟩
    haveI : (OMA.S_mo_31732.projection A).EssSurj :=
      ⟨fun d => by
        obtain ⟨e, he, hp⟩ := hcov d.as
        exact ⟨⟨⟨e, he⟩, ⟨d.as, hp⟩⟩, ⟨Discrete.eqToIso rfl⟩⟩⟩
    exact {}
  · haveI : (OMA.S_mo_31732.enlarge h).Faithful :=
      ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
    haveI : (OMA.S_mo_31732.enlarge h).Full :=
      ⟨fun {x y} g => ⟨⟨g.down⟩, Subsingleton.elim _ _⟩⟩
    haveI : (OMA.S_mo_31732.enlarge h).EssSurj :=
      ⟨fun y => by
        obtain ⟨e, he, hp⟩ := hcov (OMA.S_mo_31732.point y)
        refine ⟨⟨⟨e, he⟩, ⟨OMA.S_mo_31732.point y, hp⟩⟩, ⟨?_⟩⟩
        exact
          { hom := ⟨rfl⟩
            inv := ⟨rfl⟩
            hom_inv_id := Subsingleton.elim _ _
            inv_hom_id := Subsingleton.elim _ _ }⟩
    exact {}
  · have hcont : Continuous (OMA.S_mo_31732.point (A := A)) :=
      continuous_sigma fun e => continuous_subtype_val
    have hopen : IsOpenMap (OMA.S_mo_31732.point (A := A)) :=
      isOpenMap_sigma.2 fun e => (e.val.open_source).isOpenMap_subtype_val
    have hsurj : Function.Surjective (OMA.S_mo_31732.point (A := A)) := by
      intro p
      obtain ⟨e, he, hp⟩ := hcov p
      exact ⟨⟨⟨e, he⟩, ⟨p, hp⟩⟩, rfl⟩
    exact hopen.isQuotientMap hcont hsurj
