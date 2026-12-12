import OMAStatements.S_mo_426829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  refine ⟨fun S T => Set.image_subset_iff, fun T S => ⟨?_, ?_⟩⟩
  · intro h b hb a ha
    subst ha
    exact h hb
  · intro h a ha
    exact h ha a rfl
