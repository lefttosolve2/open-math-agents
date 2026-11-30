import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2.H1 := by
  intro C
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max (32 * C) 1), Filter.eventually_ge_atTop 2]
    with N hN h2
  set L : ℝ := Real.log (N : ℝ)
  have hp0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL1 : (1 : ℝ) ≤ L := le_trans (le_max_right (32 * C) 1) hN
  have hC : 32 * C ≤ L := le_trans (le_max_left (32 * C) 1) hN
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (by norm_num) hL1
  have hrewrite : 32 * (C * (N : ℝ) / L ^ 5) * L ^ 4 =
      (32 * C * (N : ℝ) * L ^ 4) / L ^ 5 := by ring
  rw [hrewrite, div_le_iff₀ (pow_pos hL0 5)]
  calc
    32 * C * (N : ℝ) * L ^ 4 = (32 * C) * ((N : ℝ) * L ^ 4) := by ring
    _ ≤ L * ((N : ℝ) * L ^ 4) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg hp0.le (pow_nonneg hL0.le 4))
    _ = (N : ℝ) * (L ^ 4 * L) := by ring
    _ = (N : ℝ) * L ^ 5 := by rw [← pow_succ]
