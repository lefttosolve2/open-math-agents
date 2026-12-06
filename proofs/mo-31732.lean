import OMAStatements.S_mo_31732
import Mathlib

open CategoryTheory OMA.S_mo_31732

theorem OMA.solution : type_of% @OMA.S_mo_31732.main := by
  intro M H _ _ A B h hcov
  refine ⟨?_, ?_, ?_⟩
  · have hfaith : (projection A).Faithful := ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
    have hfull : (projection A).Full := ⟨fun {x y} f => ⟨⟨Discrete.eq_of_hom f⟩, Subsingleton.elim _ _⟩⟩
    have hess : (projection A).EssSurj := ⟨fun m => by
      obtain ⟨e, he, hm⟩ := hcov m.as
      exact ⟨⟨⟨e, he⟩, ⟨m.as, hm⟩⟩, ⟨Discrete.eqToIso rfl⟩⟩⟩
    exact { }
  · have hfaith : (enlarge h).Faithful := ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
    have hfull : (enlarge h).Full := ⟨fun {x y} f => ⟨⟨f.down⟩, Subsingleton.elim _ _⟩⟩
    have hess : (enlarge h).EssSurj := ⟨fun y => by
      obtain ⟨e, he, hm⟩ := hcov (point y)
      exact ⟨⟨⟨e, he⟩, ⟨point y, hm⟩⟩, ⟨⟨⟨rfl⟩, ⟨rfl⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩⟩
    exact { }
  · apply IsOpenMap.isQuotientMap
    · rw [isOpenMap_sigma]
      intro e
      exact e.val.open_source.isOpenMap_subtype_val
    · apply continuous_sigma
      intro e
      exact continuous_subtype_val
    · intro m
      obtain ⟨e, he, hm⟩ := hcov m
      exact ⟨⟨⟨e, he⟩, ⟨m, hm⟩⟩, rfl⟩
