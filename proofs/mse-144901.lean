import OMAStatements.S_mse_144901
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_144901.main := by
  intro n
  have h : (2 - Complex.I) = (starRingEnd ℂ) (2 + Complex.I) := by
    apply Complex.ext <;> simp
  have h2 : (2 - Complex.I) ^ n = (starRingEnd ℂ) ((2 + Complex.I) ^ n) := by
    rw [map_pow, h]
  rw [h2, Complex.add_conj]
  simp
