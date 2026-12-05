import OMAStatements.S_mse_2527520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2527520.main := by
  intro f hf K hK0 hK1 hL
  have h0 := hf 0
  have hKpos : 0 < 1 - K := by linarith
  have hKne : 1 - K ≠ 0 := hKpos.ne'
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = f 0 / (1 - K) + 1 := ⟨_, rfl⟩
  have hy1 : (1 - K) * y = f 0 + (1 - K) := by rw [hy]; field_simp
  have hypos : 0 < y := by
    rw [hy]
    have : 0 < f 0 / (1 - K) := div_pos h0 hKpos
    linarith
  have h1 := hL y 0
  have h2 := hf y
  rw [sub_zero, abs_of_pos hypos] at h1
  have h3 := le_abs_self (f y - f 0)
  nlinarith
