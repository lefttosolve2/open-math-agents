import OMAStatements.S_mse_1428795
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1428795.main := by
  rintro p hp ⟨a, b, ha, hb, h⟩
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have h' : (a : ℝ) ^ 2 = (p : ℝ) * (b : ℝ) ^ 2 := by exact_mod_cast h
  apply hp.irrational_sqrt
  refine Set.mem_range.mpr ⟨|a| / |b|, ?_⟩
  have hq : (((|a| / |b| : ℚ)) : ℝ) = |(a : ℝ)| / |(b : ℝ)| := by simp
  rw [hq, ← Real.sqrt_sq (show (0 : ℝ) ≤ |(a : ℝ)| / |(b : ℝ)| by positivity), div_pow,
    sq_abs, sq_abs, h', mul_div_assoc, div_self (pow_ne_zero 2 hb'), mul_one]
