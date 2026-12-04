import OMAStatements.S_mo_258694
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, h1, h2⟩
  have e1 : (126 : ℝ) ^ (0.525 : ℝ) = ((126 : ℝ) ^ (21 : ℕ)) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have e2 : ((13 : ℝ) ^ (40 : ℕ)) ^ ((1 : ℝ) / 40) = 13 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hb : (126 : ℝ) ^ (0.525 : ℝ) < 13 := by
    rw [e1, ← e2]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  have hp1 : (113 : ℝ) < p := by linarith
  have hp2 : 114 ≤ p := by
    have : (113 : ℝ) < (p : ℝ) := hp1
    exact_mod_cast this
  have hp3 : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
