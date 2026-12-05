import OMAStatements.S_mo_394998
import Mathlib

/-!
Fullness and faithfulness of the Yoneda embedding are Mathlib instances.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394998.main := by
  intro C _
  exact ⟨inferInstance, inferInstance⟩
