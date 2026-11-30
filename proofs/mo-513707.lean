import OMAStatements.S_mo_513707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = 0 := by linear_combination (norm := module) h₆ - (2 : ℤ) • h₇
  have ha : a = 0 := by linear_combination (norm := module) h₆ - (2 : ℤ) • h₇ - h₁
  have hc : c = 0 := by
    linear_combination (norm := module) h₇ + h₁ - h₆ + (2 : ℤ) • h₇ + (2 : ℤ) • (h₆ - (2 : ℤ) • h₇)
  refine ⟨ha, hb, hc, ?_⟩
  linear_combination (norm := module) h₂ + (3 : ℤ) • (h₆ - (2 : ℤ) • h₇) - (h₇ + h₁ - h₆ + (2 : ℤ) • h₇ + (2 : ℤ) • (h₆ - (2 : ℤ) • h₇))
