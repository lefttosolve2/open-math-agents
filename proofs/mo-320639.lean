import OMAStatements.S_mo_320639
import Mathlib

open OMA.S_mo_320639

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  refine ⟨fun x₁ x₂ x₃ y h1 h2 h3 => ?_, fun x hx y hy => ?_⟩
  · have e12 : (x₁ - x₂) * (x₁ + x₂) = 0 := by linear_combination h1 - h2
    have e13 : (x₁ - x₃) * (x₁ + x₃) = 0 := by linear_combination h1 - h3
    rcases mul_eq_zero.mp e12 with h | h
    · left; linarith
    · rcases mul_eq_zero.mp e13 with h' | h'
      · right; left; linarith
      · right; right; linarith
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
