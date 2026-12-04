import OMAStatements.S_mo_253112
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_253112.main := by
  intro a b c d
  have h1 := le_abs_self (b + c)
  have h2 := neg_abs_le (b + c)
  refine ⟨fun s t hs ht => ?_, ?_⟩
  · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
      simp only [OMA.S_mo_253112.energy] <;> linarith
  · by_cases h : 0 ≤ b + c
    · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, ?_⟩
      simp only [OMA.S_mo_253112.energy]
      rw [abs_of_nonneg h]
      ring
    · refine ⟨1, -1, Or.inl rfl, Or.inr rfl, ?_⟩
      simp only [OMA.S_mo_253112.energy]
      rw [abs_of_neg (not_le.mp h)]
      ring
