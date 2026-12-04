import OMAStatements.S_mo_350703
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have hac : a * c = 0 := by
    have hx := h 1 0
    norm_num at hx ⊢
    exact hx
  have hbd : b * d = 0 := by
    have hx := h 0 1
    norm_num at hx ⊢
    exact hx
  have hs : (a + b) * (c + d) = 1 := by
    have hx := h 1 1
    norm_num at hx ⊢
    exact hx
  rcases mul_eq_zero.mp hac with ha | hc
  · rcases mul_eq_zero.mp hbd with hb | hd
    · subst a
      subst b
      norm_num at hs
    · right
      refine ⟨ha, hd, ?_⟩
      grind
  · rcases mul_eq_zero.mp hbd with hb | hd
    · left
      refine ⟨hb, hc, ?_⟩
      grind
    · subst c
      subst d
      norm_num at hs
