import OMAStatements.S_mse_1456575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1456575.main := by
  intro a b ha h
  obtain ⟨e0a, e0b⟩ := abs_le.1 (h 0 ⟨le_refl _, zero_le_one⟩)
  obtain ⟨e1a, e1b⟩ := abs_le.1 (h 1 ⟨zero_le_one, le_refl _⟩)
  obtain ⟨eha, ehb⟩ := abs_le.1 (h (1 / 2) ⟨by norm_num, by norm_num⟩)
  norm_num at e0a e0b e1a e1b eha ehb
  constructor <;> linarith
