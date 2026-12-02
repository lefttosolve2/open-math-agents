import OMAStatements.S_mse_733888
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_733888.main := by
  intro h
  have h1 := Cardinal.cantor (Cardinal.mk ℝ)
  have h2 : Cardinal.mk (ℝ → Bool) = 2 ^ Cardinal.mk ℝ := by simp [Cardinal.mk_arrow]
  rw [h2] at h
  rw [h] at h1
  exact lt_irrefl _ h1
