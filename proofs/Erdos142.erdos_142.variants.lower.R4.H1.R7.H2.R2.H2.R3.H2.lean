import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R3.H2 := by
  intro p x hp hle
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : (0 : ℕ) < p)
  have hlog : (1 : ℝ) < Real.log (p : ℝ) :=
    (Real.lt_log_iff_exp_lt hp0).2 <|
      lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hp)
  have hpos : (0 : ℝ) < Real.log (p : ℝ) := lt_trans zero_lt_one hlog
  have hpow : Real.log (p : ℝ) ^ ((1 : ℝ) + 1) ≤ Real.log (p : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hlog) (by norm_num)
  have hden : (0 : ℝ) < Real.log (p : ℝ) ^ ((1 : ℝ) + 1) := Real.rpow_pos_of_pos hpos _
  have hx : x ≤ (p : ℝ) * (1 / Real.log (p : ℝ) ^ (3 : ℝ)) := by
    rw [div_le_iff₀ hp0] at hle
    simpa [mul_comm] using hle
  calc
    x ≤ (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℝ) := by simpa [div_eq_mul_inv, one_div] using hx
    _ ≤ (p : ℝ) / Real.log (p : ℝ) ^ ((1 : ℝ) + 1) :=
      div_le_div_of_nonneg_left (le_of_lt hp0) hden hpow
