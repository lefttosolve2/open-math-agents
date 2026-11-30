import OMAStatements.S_mo_371875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371875.main := by
  intro X a b c hab hac
  calc a ∘ b ∘ c = (a ∘ b) ∘ c := rfl
    _ = (b ∘ a) ∘ c := by rw [hab]
    _ = b ∘ (a ∘ c) := rfl
    _ = b ∘ (c ∘ a) := by rw [hac]
    _ = b ∘ c ∘ a := rfl
