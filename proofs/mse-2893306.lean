import OMAStatements.S_mse_2893306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2893306.main := by
  intro A G hcomm htrans σ hσ hne a hfix
  apply hne
  ext b
  obtain ⟨τ, hτ, rfl⟩ := htrans a b
  have h := hcomm σ hσ τ hτ
  have h2 : (σ * τ) a = (τ * σ) a := by rw [h]
  simp only [Equiv.Perm.mul_apply] at h2
  rw [h2, hfix, Equiv.Perm.one_apply]
