import OMAStatements.S_mo_350703
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  simp only [mul_one, mul_zero, add_zero, zero_add, one_mul, zero_mul] at h1 h2 h3
  by_cases ha : a = 0
  · right
    subst ha
    have hbc : b * c = 1 := by linear_combination h3 - h2
    have hb : b ≠ 0 := by
      rintro rfl
      simp at hbc
    exact ⟨rfl, (mul_eq_zero.mp h2).resolve_left hb, hbc⟩
  · left
    have hc : c = 0 := (mul_eq_zero.mp h1).resolve_left ha
    subst hc
    have had : a * d = 1 := by linear_combination h3 - h2
    have hd : d ≠ 0 := by
      rintro rfl
      simp at had
    exact ⟨(mul_eq_zero.mp h2).resolve_right hd, rfl, had⟩
