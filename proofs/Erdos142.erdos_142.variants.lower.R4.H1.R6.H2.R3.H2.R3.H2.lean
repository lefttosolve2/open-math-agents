import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R3.H2.R3.H2
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3.H2 := by
  intro p x hp hle
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    rw [Real.le_log_iff_exp_le hp_pos]
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith [Real.exp_one_lt_d9]
  have hlog_pos : (0 : ℝ) < Real.log (p : ℝ) := by linarith
  have hpow : Real.log (p : ℝ) ^ (1 + (1 : ℝ)) ≤ Real.log (p : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
  have hpow2_pos : 0 < Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := Real.rpow_pos_of_pos hlog_pos _
  have h1 : x ≤ (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℝ) := by
    have hmul := (div_le_iff₀ hp_pos).mp hle
    linarith [show 1 / Real.log (p : ℝ) ^ (3 : ℝ) * (p : ℝ) = (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℝ) by ring]
  exact h1.trans (div_le_div_of_nonneg_left hp_pos.le hpow2_pos hpow)
