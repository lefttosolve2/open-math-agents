import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1
import Mathlib

/-! The base-two series converges by inverse-square comparison, as in
@ppleskov's PR 37416. Keep log 2 in the majorant through the calculation. -/

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1.H2 := by
  intro c η hc hη
  let L := log 2
  have hL : 0 < L := log_pos (by norm_num)
  have hy : Tendsto (fun j : ℕ => log ((j : ℝ) * L)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hL)
  refine Summable.of_norm_bounded_eventually_nat (g := fun j : ℕ => ((j : ℝ)^2)⁻¹ * (L^2)⁻¹)
    ((summable_nat_pow_inv.mpr one_lt_two).mul_right _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hy.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop hη).comp hy).eventually_ge_atTop (2/c)] with j hj hpos hf
  have hx : 0 < (j : ℝ) * L := mul_pos (by exact_mod_cast hj) hL
  let y := log ((j : ℝ) * L)
  have hg : 2 ≤ y^η * c := (div_le_iff₀ hc).mp hf
  rw [norm_of_nonneg (exp_pos _).le, log_pow]
  change exp (-c * y^(1+η)) ≤ _
  calc
    _ ≤ exp (-(2*y)) := by
      rw [exp_le_exp, rpow_add hpos, rpow_one]
      nlinarith [mul_le_mul_of_nonneg_left hg hpos.le]
    _ = _ := by
      have hsq : 2*y = log (((j : ℝ)*L)^2) := by norm_num [y, log_pow]
      rw [hsq, exp_neg, exp_log (by positivity)]
      field_simp <;> ring
