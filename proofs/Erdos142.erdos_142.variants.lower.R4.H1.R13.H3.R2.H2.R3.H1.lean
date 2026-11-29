import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R3.H1 := by
  intro C δ hC hδ
  have hl : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ (δ / 2)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hl
  filter_upwards [hr.eventually_ge_atTop C, hl.eventually_ge_atTop 1] with p hp hL1
  have hL0 : 0 < Real.log (p : ℝ) := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have e : Real.log (p : ℝ) ^ (1 + δ) = Real.log (p : ℝ) ^ (1 + δ / 2) * Real.log (p : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hL0]; ring_nf
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ (p : ℝ) * Real.log (p : ℝ) ^ (1 + δ / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hp h1]
