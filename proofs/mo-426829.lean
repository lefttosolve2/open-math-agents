import OMAStatements.S_mo_426829
import Mathlib

/-!
Part 1 is `Set.image_subset_iff`. Part 2: both sides say that every a with f a ∈ T lies in S.
-/

theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  refine ⟨fun S T => Set.image_subset_iff, fun T S => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact fun b hb a hab => h (show f a ∈ T from hab ▸ hb)
  · exact fun a ha => h ha a rfl
