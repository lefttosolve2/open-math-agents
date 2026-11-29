import OMAStatements.S_mo_426829
import Mathlib

open OMA.S_mo_426829 in
theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  refine ⟨fun S T => Set.image_subset_iff, fun T S => ?_⟩
  constructor
  · intro h b hb
    show ∀ a, f a = b → a ∈ S
    intro a hab
    exact h (by show f a ∈ T; rw [hab]; exact hb)
  · intro h a ha
    have h1 : ∀ a', f a' = f a → a' ∈ S := h ha
    exact h1 a rfl
