import OMAReductions.R_Bugeaud01_waldschmidt_R1_H1_R1
import Mathlib

open Filter in
-- Bridge: a polynomial lower bound with integer exponent k gives the real-exponent form with c = k.
theorem OMA.solution : OMA.R_Bugeaud01_waldschmidt_R1_H1_R1.H1 := by
  rintro ⟨k, N, hk, h⟩
  refine ⟨(k : ℝ), by exact_mod_cast hk, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have h1 := h n hn
  rw [Real.rpow_neg hn0.le, Real.rpow_natCast, inv_eq_one_div, div_lt_iff₀ hp]
  linarith [mul_comm ((n : ℝ) ^ k) (distToNearestInt (Real.exp n))]
