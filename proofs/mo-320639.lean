import OMAStatements.S_mo_320639
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro x₁ x₂ x₃ y h1 h2 h3
    have e1 : x₁ ^ 2 = x₂ ^ 2 := by linarith
    have e2 : x₁ ^ 2 = x₃ ^ 2 := by linarith
    have a1 : x₁ = x₂ ∨ x₁ = -x₂ := sq_eq_sq_iff_eq_or_eq_neg.mp e1
    have a2 : x₁ = x₃ ∨ x₁ = -x₃ := sq_eq_sq_iff_eq_or_eq_neg.mp e2
    rcases a1 with h | h
    · exact Or.inl h
    rcases a2 with h' | h'
    · exact Or.inr (Or.inl h')
    · right; right; linarith
  · intro x hx y hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
