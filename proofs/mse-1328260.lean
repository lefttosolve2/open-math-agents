import OMAStatements.S_mse_1328260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1328260.main := by
  intro x y hx hy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hpos : 0 < 1 + x * y := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith
