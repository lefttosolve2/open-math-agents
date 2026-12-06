import OMAStatements.S_mo_220040
import Mathlib

/-!
# Proof of MO 220040: Dimension obstruction for a linear map ℝ² → ℝ¹⁵

A surjective linear map `(Fin 2 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ)` would force
`15 = finrank ℝ (range f) ≤ finrank ℝ (Fin 2 → ℝ) = 2`, contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have hle : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    f.finrank_range_le
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hle
  omega
