import OMAReductions.R_oeis_a065713_R1
import Mathlib

open OMA.S_oeis_a065713

theorem OMA.solution : OMA.R_oeis_a065713_R1.H1 := by
  rintro ⟨h1, h2⟩
  refine ⟨fun n hn => ?_, h2⟩
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hR : (2 : ℝ) * n < 4 ^ (a n) := by exact_mod_cast h1 n hn
  have h := Real.log_lt_log (by positivity) hR
  rw [Real.log_mul (by norm_num) hnR.ne', Real.log_pow, l4] at h
  rw [Real.logb, l4, div_add' _ _ _ (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith
