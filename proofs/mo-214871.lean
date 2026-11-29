import OMAStatements.S_mo_214871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  refine ⟨fun x₁ x₂ y₁ y₂ hx hy => ?_, fun m hm => ?_⟩
  · by_contra h
    push Not at h
    nlinarith [h.1, h.2]
  · rintro (h | h) <;> norm_num at h <;> linarith
