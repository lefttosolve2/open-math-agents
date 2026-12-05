import OMAStatements.S_mse_4167330
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4167330.main := by
  intro a b c d h
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · have hD : 0 < a - b + c - d := by linarith
    have hb : b ≤ (a * c - b * d) / (a - b + c - d) := by
      rw [le_div_iff₀ hD]
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
    have ha : (a * c - b * d) / (a - b + c - d) ≤ a := by
      rw [div_le_iff₀ hD]
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h4)]
    exact ⟨le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) hb,
      le_trans ha (le_trans (le_max_left _ _) (le_max_left _ _))⟩
  · have hD : a - b + c - d < 0 := by linarith
    have hb : (a * c - b * d) / (a - b + c - d) ≤ b := by
      rw [div_le_iff_of_neg hD]
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]
    have ha : a ≤ (a * c - b * d) / (a - b + c - d) := by
      rw [le_div_iff_of_neg hD]
      nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h4)]
    exact ⟨le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) ha,
      le_trans hb (le_trans (le_max_right _ _) (le_max_left _ _))⟩
