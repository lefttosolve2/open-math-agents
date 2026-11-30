import OMAStatements.S_mse_4265002
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  have hq : q * t - 2 * (q - 1) * n ^ 2 = i := by
    have e1 : 2 * n ^ 2 = i * s := h₁.symm
    calc q * t - 2 * (q - 1) * n ^ 2 = q * t - (q - 1) * (2 * n ^ 2) := by ring
      _ = q * (i * q ^ k) - (q - 1) * (i * s) := by rw [e1, h₂]
      _ = i * (q ^ (k + 1) - (q - 1) * s) := by ring
      _ = i := by rw [h₃]; ring
  refine ⟨hq.symm, ?_⟩
  rw [eq_div_iff (by simpa using hi)]
  rw [← h₂]
  have : i ^ 2 * s = i * (2 * n ^ 2) := by rw [← h₁]; ring
  rw [this]; ring
