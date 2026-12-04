import OMAStatements.S_mo_204784
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  constructor
  · exact le_add_of_nonneg_left (Complex.normSq_nonneg (q₁ - z))
  · constructor
    · intro h
      have hz : Complex.normSq (q₁ - z) = 0 := by linarith
      have he : q₁ - z = 0 := (Complex.normSq_eq_zero).mp hz
      grind
    · intro h
      subst z
      simp
