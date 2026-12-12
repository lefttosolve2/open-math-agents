import OMAStatements.S_mo_220040
import Mathlib

open OMA.S_mo_220040

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have hle : Module.finrank ℝ (Fin 15 → ℝ) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    LinearMap.finrank_le_finrank_of_surjective (f := f) hf
  have h15 : Module.finrank ℝ (Fin 15 → ℝ) = 15 := by
    simp
  have h2 : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  rw [h15, h2] at hle
  omega
