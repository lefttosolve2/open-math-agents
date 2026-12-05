import OMAStatements.S_mo_31732
import Mathlib

/-!
All hom-sets of the category of pointed charts are subsingletons, so both functors are faithful,
and fullness reduces to transporting the equality of points. Essential surjectivity uses the
covering hypothesis. The map `point` is continuous, open and surjective, hence a quotient map.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_31732.main := by
  intro M H _ _ A B h hcov
  refine ⟨⟨⟨fun _ => Subsingleton.elim _ _⟩, ⟨fun f => ⟨⟨Discrete.eq_of_hom f⟩, Subsingleton.elim _ _⟩⟩,
    ⟨fun d => ?_⟩⟩, ⟨⟨fun _ => Subsingleton.elim _ _⟩, ⟨fun f => ⟨⟨f.down⟩, Subsingleton.elim _ _⟩⟩,
    ⟨fun y => ?_⟩⟩, ?_⟩
  · obtain ⟨p⟩ := d
    obtain ⟨e, heA, hp⟩ := hcov p
    exact ⟨⟨⟨e, heA⟩, ⟨p, hp⟩⟩, ⟨Iso.refl _⟩⟩
  · obtain ⟨e, heA, hp⟩ := hcov (OMA.S_mo_31732.point y)
    exact ⟨⟨⟨e, heA⟩, ⟨_, hp⟩⟩,
      ⟨⟨⟨rfl⟩, ⟨rfl⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  · refine IsOpenMap.isQuotientMap ?_ ?_ ?_
    · exact isOpenMap_sigma.mpr fun e => e.val.open_source.isOpenEmbedding_subtypeVal.isOpenMap
    · exact continuous_sigma fun _ => continuous_subtype_val
    · intro p
      obtain ⟨e, heA, hp⟩ := hcov p
      exact ⟨⟨⟨e, heA⟩, ⟨p, hp⟩⟩, rfl⟩
