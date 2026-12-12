import OMAStatements.S_mse_1830031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1830031.main := by
  intro a b c h
  obtain ⟨h0a, h0b⟩ := abs_le.mp (h 0 le_rfl zero_le_one)
  obtain ⟨h1a, h1b⟩ := abs_le.mp (h (1 / 2) (by norm_num) (by norm_num))
  obtain ⟨h2a, h2b⟩ := abs_le.mp (h 1 zero_le_one le_rfl)
  have ha : |a| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |b| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc : |c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith
