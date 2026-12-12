import OMAStatements.S_mse_1905422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1905422.main := by
  intro x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have hneg : 1 / x < 0 := div_neg_of_pos_of_neg one_pos h
    constructor
    · intro _
      left
      exact h
    · intro _
      linarith
  · constructor
    · intro h1
      right
      rw [div_lt_iff₀ h] at h1
      linarith
    · intro h1
      rcases h1 with h1 | h1
      · linarith
      · rw [div_lt_iff₀ h]
        linarith
