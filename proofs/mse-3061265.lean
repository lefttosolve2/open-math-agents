import OMAStatements.S_mse_3061265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3061265.main := by
  intro G _ _ f
  by_cases h : ∀ g, f g = 1
  · right
    simp [h]
  · left
    push_neg at h
    obtain ⟨h0, hh0⟩ := h
    have hs : ∑ g, (f g : ℂ) = (f h0 : ℂ) * ∑ g, (f g : ℂ) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft h0)]
      simp [map_mul]
    have hne : (f h0 : ℂ) ≠ 1 := by
      intro e
      exact hh0 (Units.ext e)
    have hz : ((f h0 : ℂ) - 1) * ∑ g, (f g : ℂ) = 0 := by
      linear_combination (-1 : ℂ) * hs
    rcases mul_eq_zero.mp hz with e | e
    · exact absurd (sub_eq_zero.mp e) hne
    · exact e
