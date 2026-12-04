import OMAStatements.S_mo_204784
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  refine ⟨by linarith [Complex.normSq_nonneg (q₁ - z)], ?_⟩
  constructor
  · intro h
    have h0 : Complex.normSq (q₁ - z) = 0 := by linarith
    rw [Complex.normSq_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  · rintro rfl
    simp
