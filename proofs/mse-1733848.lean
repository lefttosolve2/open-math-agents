import OMAStatements.S_mse_1733848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1733848.main := by
  intro x n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hn']
    have h1 : ((⌊x / n⌋ * (n : ℤ) : ℤ) : ℝ) ≤ x := by
      push_cast
      have := Int.floor_le (x / n)
      rwa [le_div_iff₀ hn'] at this
    have h2 : ⌊x / n⌋ * (n : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr h1
    exact_mod_cast h2
  · calc (⌊x⌋ : ℝ) / n ≤ x / n := div_le_div_of_nonneg_right (Int.floor_le x) hn'.le
      _ < ⌊x / n⌋ + 1 := Int.lt_floor_add_one _
