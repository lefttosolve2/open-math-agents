import OMAStatements.S_mse_433293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_433293.main := by
  intro x
  apply le_antisymm
  · apply Int.le_floor.mpr
    have h1 := Int.floor_le (((⌊x / 2⌋ : ℤ) : ℝ) / 2)
    have h2 := Int.floor_le (x / 2)
    linarith
  · apply Int.le_floor.mpr
    have h3 : 2 * ⌊x / 4⌋ ≤ ⌊x / 2⌋ := by
      apply Int.le_floor.mpr
      have := Int.floor_le (x / 4)
      push_cast
      linarith
    have h4 : ((2 * ⌊x / 4⌋ : ℤ) : ℝ) ≤ ((⌊x / 2⌋ : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
