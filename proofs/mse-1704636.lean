import OMAStatements.S_mse_1704636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1704636.main := by
  intro a b c h
  obtain ⟨h0a, h0b⟩ := abs_le.mp (h 0 (le_refl 0) (by norm_num))
  obtain ⟨h1a, h1b⟩ := abs_le.mp (h (1 / 2) (by norm_num) (by norm_num))
  obtain ⟨h2a, h2b⟩ := abs_le.mp (h 1 (by norm_num) (le_refl 1))
  have ha : |a| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hb : |b| ≤ 8 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc : |c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith
