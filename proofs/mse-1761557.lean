import OMAStatements.S_mse_1761557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1761557.main := by
  intro a b c d ha hb hc hd h
  rw [div_le_div_iff₀ hb hd] at h
  constructor
  · rw [div_le_div_iff₀ hb (by positivity)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hd]
    nlinarith
