import OMAStatements.S_mo_441614
import Mathlib

open CategoryTheory CategoryTheory.Idempotents in
theorem OMA.solution : type_of% @OMA.S_mo_441614.main := by
  intro C _
  refine ⟨?_, inferInstance⟩
  exact @functor_category_isIdempotentComplete _ _ _ _
    ((isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
      (fun _ _ _ => inferInstance))
