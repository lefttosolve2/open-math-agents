import OMAStatements.S_mse_423745
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_423745.main := by
  intro G _
  constructor
  · intro h a b n
    exact Commute.mul_zpow (h a b) n
  · intro h a b
    have h2 := h a b 2
    simp only [zpow_two, mul_assoc] at h2
    have h3 := mul_left_cancel h2
    rw [← mul_assoc, ← mul_assoc] at h3
    exact (mul_right_cancel h3).symm
