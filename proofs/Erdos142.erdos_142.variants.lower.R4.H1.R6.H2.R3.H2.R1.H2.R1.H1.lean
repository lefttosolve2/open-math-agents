import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R1_H2_R1.H1 := by
  intro C δ hδ
  have hlog : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hlog
  filter_upwards [hpow.eventually_ge_atTop (max C 1), hlog.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 2] with p hp hlog1 hp2
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hL0 : (0 : ℝ) < Real.log (p : ℝ) := lt_of_lt_of_le (by norm_num) hlog1
  have hC : C ≤ Real.log (p : ℝ) ^ δ := le_trans (le_max_left C 1) hp
  have hdenL : 0 < Real.log (p : ℝ) ^ (1 + δ) := Real.rpow_pos_of_pos hL0 _
  have hdenR : 0 < Real.log (p : ℝ) ^ (1 + 2 * δ) := Real.rpow_pos_of_pos hL0 _
  rw [div_le_div_iff₀ hdenR hdenL]
  have hsplit : Real.log (p : ℝ) ^ (1 + 2 * δ) =
      Real.log (p : ℝ) ^ (1 + δ) * Real.log (p : ℝ) ^ δ := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  calc
    C * (p : ℝ) * Real.log (p : ℝ) ^ (1 + δ) =
        (p : ℝ) * (C * Real.log (p : ℝ) ^ (1 + δ)) := by ring
    _ ≤ (p : ℝ) * (Real.log (p : ℝ) ^ δ * Real.log (p : ℝ) ^ (1 + δ)) := by
        apply mul_le_mul_of_nonneg_left _ hp0.le
        exact mul_le_mul_of_nonneg_right hC hdenL.le
    _ = (p : ℝ) * Real.log (p : ℝ) ^ (1 + 2 * δ) := by rw [mul_comm (Real.log _ ^ δ), hsplit]
