import OMAStatements.S_mo_441614

-- Credit: @Oceanswave

/-!
The category `Type w` has all small equalizers, hence is idempotent complete;
therefore every presheaf category `Cᵒᵖ ⥤ Type w` is idempotent complete, and
the Karoubi envelope `Karoubi C` is idempotent complete by construction.
-/

open CategoryTheory CategoryTheory.Idempotents

section

local instance instIsIdempotentCompleteType.{w} : IsIdempotentComplete (Type w) :=
  (isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent (Type w)).mpr fun _ _ _ =>
    inferInstance

theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C _
  exact ⟨inferInstance, inferInstance⟩

end
