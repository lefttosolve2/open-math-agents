import OMAStatements.S_mse_2280587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2280587.main := by
  intro a b ha hb
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hZ : ((a : ℤ) ^ 2 - a * b - b ^ 2 < 0) ↔ ((a : ℝ) ^ 2 - a * b - b ^ 2 < 0) := by
    constructor <;> intro h <;> exact_mod_cast h
  have hbs : ((b : ℝ) * Real.sqrt 5) ^ 2 = 5 * (b : ℝ) ^ 2 := by rw [mul_pow, hs5]; ring
  have hb2 : (b : ℝ) * 2 < b * Real.sqrt 5 := mul_lt_mul_of_pos_left hs2 hb'
  rw [hZ, div_lt_iff₀ hb']
  constructor
  · intro h
    have h1 : 0 < (b : ℝ) * Real.sqrt 5 - (2 * a - b) := by nlinarith
    have h2 : 0 < (b : ℝ) * Real.sqrt 5 + (2 * a - b) := by nlinarith
    nlinarith [mul_pos h1 h2]
  · intro h
    by_contra hc
    push_neg at hc
    have h1 : 0 ≤ (2 * (a : ℝ) - b) - b * Real.sqrt 5 := by nlinarith
    have h2 : 0 ≤ (2 * (a : ℝ) - b) + b * Real.sqrt 5 := by nlinarith
    nlinarith [mul_nonneg h1 h2]
