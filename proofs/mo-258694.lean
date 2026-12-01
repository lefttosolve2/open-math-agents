import OMAStatements.S_mo_258694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, h1, h2⟩
  have key : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    have h40 : ((126 : ℝ) ^ (0.525 : ℝ)) ^ (40 : ℕ) = (126 : ℝ) ^ (21 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 126)]
      norm_num
    have hlt : ((126 : ℝ) ^ (0.525 : ℝ)) ^ (40 : ℕ) < (13 : ℝ) ^ (40 : ℕ) := by
      rw [h40]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 40 (by norm_num) hlt
  have hp113 : (113 : ℝ) < p := by linarith
  have hp1 : 113 < p := by exact_mod_cast hp113
  have hp2 : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
