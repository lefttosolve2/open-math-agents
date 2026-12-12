import OMAStatements.S_mse_514407
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_514407.main := by
  intro x y hx hy
  rw [Int.le_floor]
  push_cast
  have h1 : (0 : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hx.le
  have h2 : (0 : ℝ) ≤ (⌊y⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr hy.le
  exact mul_le_mul (Int.floor_le x) (Int.floor_le y) h2 hx.le
