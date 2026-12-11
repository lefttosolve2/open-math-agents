import OMAStatements.S_mse_1725476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1725476.main := by
  intro a₁ a₂ a₃ x h1 h2
  refine ⟨?_, ⟨fun h => ?_, fun h => ?_⟩⟩
  · linarith [le_abs_self (x - a₁), neg_abs_le (x - a₃), abs_nonneg (x - a₂)]
  · have h3 : |x - a₂| ≤ 0 := by linarith [le_abs_self (x - a₁), neg_abs_le (x - a₃)]
    have h4 := abs_nonpos_iff.mp h3
    linarith
  · rw [h, sub_self, abs_zero, abs_of_pos (by linarith : (0 : ℝ) < a₂ - a₁), abs_of_neg (by linarith : a₂ - a₃ < 0)]
    ring
