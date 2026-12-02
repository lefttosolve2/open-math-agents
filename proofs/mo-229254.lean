import OMAStatements.S_mo_229254
import Mathlib

open OMA.S_mo_229254 in
theorem OMA.solution : type_of% @OMA.S_mo_229254.main := by
  constructor
  · intro a1 a2 a3 a4 p q r h
    have e1 := h 1
    have e2 := h (-1)
    have e3 := h 2
    have e4 := h (-2)
    have h1 : a1 = -p - r - 5 := by
      linear_combination (1 / 6 : ℂ) * e1 + (1 / 6 : ℂ) * e2 - (1 / 24 : ℂ) * e3 - (1 / 24 : ℂ) * e4
    have h2 : a2 = p * r + q - 9 := by
      linear_combination (-1 / 6 : ℂ) * e1 + (1 / 6 : ℂ) * e2 + (1 / 12 : ℂ) * e3 - (1 / 12 : ℂ) * e4
    have h3 : a3 = -p - q * r - 9 := by
      linear_combination (-2 / 3 : ℂ) * e1 - (2 / 3 : ℂ) * e2 + (1 / 24 : ℂ) * e3 + (1 / 24 : ℂ) * e4
    have h4 : a4 = q - r - 5 := by
      linear_combination (2 / 3 : ℂ) * e1 - (2 / 3 : ℂ) * e2 - (1 / 12 : ℂ) * e3 + (1 / 12 : ℂ) * e4
    subst h1 h2 h3 h4
    unfold P5
    ring
  · intro a1 a2 a3 a4 a5 p q r s h
    have e1 := h 1
    have e2 := h (-1)
    have e3 := h 2
    have e4 := h (-2)
    have e5 := h 3
    have h1 : a1 = -p - r - 6 := by
      linear_combination (-1 / 12 : ℂ) * e1 - (1 / 24 : ℂ) * e2 + (1 / 24 : ℂ) * e3
        + (1 / 120 : ℂ) * e4 - (1 / 120 : ℂ) * e5
    have h2 : a2 = p * r + q + s - 15 := by
      linear_combination (-1 / 6 : ℂ) * e1 - (1 / 6 : ℂ) * e2 + (1 / 24 : ℂ) * e3
        + (1 / 24 : ℂ) * e4
    have h3 : a3 = -p * s - q * r - 18 := by
      linear_combination (7 / 12 : ℂ) * e1 + (1 / 24 : ℂ) * e2 - (7 / 24 : ℂ) * e3
        + (1 / 24 : ℂ) * e4 + (1 / 24 : ℂ) * e5
    have h4 : a4 = q * s - p - r - 15 := by
      linear_combination (2 / 3 : ℂ) * e1 + (2 / 3 : ℂ) * e2 - (1 / 24 : ℂ) * e3
        - (1 / 24 : ℂ) * e4
    have h5 : a5 = q + s - 6 := by
      linear_combination (-1 : ℂ) * e1 + (1 / 2 : ℂ) * e2 + (1 / 4 : ℂ) * e3
        - (1 / 20 : ℂ) * e4 - (1 / 30 : ℂ) * e5
    subst h1 h2 h3 h4 h5
    unfold P6
    ring
