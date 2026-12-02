import OMAStatements.S_mo_320639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro x₁ x₂ x₃ y h₁ h₂ h₃
    have hsign (a b : ℝ) (ha : a ^ 2 + y ^ 2 = 1) (hb : b ^ 2 + y ^ 2 = 1) :
        a = b ∨ a = -b := by
      have h : (a - b) * (a + b) = 0 := by nlinarith
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases hsign x₁ x₂ h₁ h₂ with h | h
    · exact Or.inl h
    rcases hsign x₁ x₃ h₁ h₃ with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (by linarith))
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
