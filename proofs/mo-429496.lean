import OMAStatements.S_mo_429496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 := h 0
    simp only [abs_zero, zero_sub, abs_neg, abs_one, zero_add] at h0
    constructor
    · by_contra hlt
      push_neg at hlt
      rw [abs_of_neg hlt, abs_of_neg (by linarith)] at h0
      linarith
    · by_contra hgt
      push_neg at hgt
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h0
      linarith
  · rintro ⟨hx0, hx1⟩ z
    rw [abs_of_nonneg hx0, abs_of_nonpos (by linarith)]
    rcases le_total z 0 with hz0 | hz0
    · rw [abs_of_nonpos hz0, abs_of_nonpos (by linarith)]; linarith
    · rcases le_total z 1 with hz1 | hz1
      · rw [abs_of_nonneg hz0, abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg hz0, abs_of_nonneg (by linarith)]; linarith
