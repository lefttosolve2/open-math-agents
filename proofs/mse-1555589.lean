import OMAStatements.S_mse_1555589
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1555589.main := by
  intro G _ h
  exact ⟨MulAut.conj h⁻¹, fun g => by simp [MulAut.conj_apply]⟩
