import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H1_R1.H1 := by
  intro C
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max C 1), Filter.eventually_ge_atTop 2] with p hp hp2
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog1 : (1 : ℝ) ≤ Real.log (p : ℝ) := le_trans (le_max_right C 1) hp
  have hC : C ≤ Real.log (p : ℝ) := le_trans (le_max_left C 1) hp
  have hlog0 : (0 : ℝ) < Real.log (p : ℝ) := lt_of_lt_of_le (by norm_num) hlog1
  rw [div_le_div_iff₀ (pow_pos hlog0 6) (pow_pos hlog0 5)]
  have hcore : C * Real.log (p : ℝ) ^ 5 ≤ Real.log (p : ℝ) * Real.log (p : ℝ) ^ 5 :=
    mul_le_mul_of_nonneg_right hC (pow_nonneg hlog0.le 5)
  calc
    C * (p : ℝ) * Real.log (p : ℝ) ^ 5 = (p : ℝ) * (C * Real.log (p : ℝ) ^ 5) := by ring
    _ ≤ (p : ℝ) * (Real.log (p : ℝ) * Real.log (p : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_left hcore hp0.le
    _ = (p : ℝ) * Real.log (p : ℝ) ^ 6 := by rw [← pow_succ']
