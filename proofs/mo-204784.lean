import OMAStatements.S_mo_204784
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  refine ⟨by linarith [Complex.normSq_nonneg (q₁ - z)], ?_⟩
  constructor
  · intro h
    have : Complex.normSq (q₁ - z) = 0 := by linarith
    rw [Complex.normSq_eq_zero, sub_eq_zero] at this
    exact this.symm
  · rintro rfl
    simp
