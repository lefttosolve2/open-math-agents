import OMAReductions.R_mo_510326_R1
import Mathlib

open OMA.S_mo_510326

theorem OMA.solution : OMA.R_mo_510326_R1.H1 := by
  rintro ⟨N₀, h⟩
  refine ⟨N₀, fun n hn hodd => ?_⟩
  obtain ⟨k, m, hm3, hnm, hc⟩ := h n hn hodd
  refine ⟨k, m, hm3, hnm, ?_⟩
  set w := m.primeFactorsList.length
  have hl3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hmR : (3 : ℝ) ^ (3 ^ w) ≤ m := by exact_mod_cast hc
  have hlm := Real.log_le_log (by positivity) hmR
  rw [Real.log_pow] at hlm
  push_cast at hlm
  have h3w : (0 : ℝ) < (3 : ℝ) ^ w := by positivity
  have hgt : (3 : ℝ) ^ w < Real.log m := by nlinarith
  have hew : Real.exp (w : ℝ) ≤ (3 : ℝ) ^ w := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) w
  have : Real.exp (w : ℝ) < Real.log m := lt_of_le_of_lt hew hgt
  rw [Real.lt_log_iff_exp_lt (lt_of_lt_of_le (Real.exp_pos _) this.le)]
  exact this
