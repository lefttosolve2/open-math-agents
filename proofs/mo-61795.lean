import OMAStatements.S_mo_61795
import Mathlib

open OMA.S_mo_61795

theorem OMA.solution : type_of% @OMA.S_mo_61795.main := by
  intro f hf x₁ x₂ y₁ y₂ hs hp
  have h : (x₁ - y₁) * (x₁ - y₂) = 0 := by linear_combination x₁ * hs - hp
  rcases mul_eq_zero.mp h with h1 | h1
  · have e1 : x₁ = y₁ := by linarith
    have e2 : x₂ = y₂ := by linarith
    rw [e1, e2]
  · have e1 : x₁ = y₂ := by linarith
    have e2 : x₂ = y₁ := by linarith
    rw [e1, e2, hf]
