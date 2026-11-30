import OMAStatements.S_mo_352596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352596.main  := by
  intro a b
  constructor
  · intro h
    have hx := h (Real.pi / 2)
    have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [hpi] at hx
    simp [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi] at hx
    rcases hx with hb | ha
    · right
      linarith
    · left
      exact ha
  · rintro (rfl | rfl)
    · intro x
      ring
    · intro x
      ring
