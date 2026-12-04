import OMAStatements.S_mo_212259
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨fun x y h => ?_, ?_⟩
  · have h2 : x - y ≠ 0 := sub_ne_zero.mpr h
    field_simp
    ring
  · have h3 : ∀ t : ℝ, t + (1 - t) = 1 := fun t => by ring
    simp [h3]
