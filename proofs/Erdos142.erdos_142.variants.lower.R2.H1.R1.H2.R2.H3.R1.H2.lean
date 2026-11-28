import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The log-log comparison extends the base-four inverse-square argument from
event note 162841 to every real base greater than one.
-/

namespace Erdos142ExponentialSummability

open Filter Real

lemma exp_le_inverse_square {j : ℕ} (hj : 0 < j) {t : ℝ}
    (ht : 2 * log (j : ℝ) ≤ t) : ‖exp (-t)‖ ≤ ((j : ℝ) ^ 2)⁻¹ := by
  have hl : log ((j : ℝ) ^ 2) = 2 * log (j : ℝ) := by norm_num [Real.log_pow]
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_log (show 0 < (j : ℝ) ^ 2 by positivity),
    ← exp_neg, exp_le_exp]
  linarith

lemma log_log {B c η : ℝ} (hB : 1 < B) (hc : 0 < c) (hη : 0 < η) :
    Summable (fun j : ℕ => exp (-c * log (log (B ^ j)) ^ (1 + η))) := by
  have hpow : Tendsto (fun j : ℕ => B ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hB
  have hL := tendsto_log_atTop.comp (tendsto_log_atTop.comp hpow)
  have hG := (tendsto_rpow_atTop hη).comp hL
  have hjlog : Tendsto (fun j : ℕ => log (j : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))) ?_
  filter_upwards [hG.eventually_ge_atTop (4 / c), hL.eventually_gt_atTop 0,
    hjlog.eventually_ge_atTop (-2 * log (log B)), eventually_gt_atTop (0 : ℕ)] with j hg hl hjlog hj
  let L := log (log (B ^ j))
  change 4 / c ≤ L ^ η at hg
  change 0 < L at hl
  have hconst : 0 < log B := log_pos hB
  have compare : log (j : ℝ) ≤ 2 * L := by
    dsimp [L]
    rw [Real.log_pow, log_mul (by positivity) hconst.ne']
    linarith
  have hc' : 4 ≤ c * L ^ η := by
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hg
  rw [neg_mul]
  apply exp_le_inverse_square hj
  change 2 * log (j : ℝ) ≤ c * L ^ (1 + η)
  calc
    _ ≤ 4 * L := by linarith
    _ ≤ (c * L ^ η) * L := mul_le_mul_of_nonneg_right hc' hl.le
    _ = _ := by rw [add_comm (1 : ℝ) η, rpow_add_one hl.ne', mul_assoc]

end Erdos142ExponentialSummability

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1.H2 := by

  intro c η hc hη

  exact Erdos142ExponentialSummability.log_log (B := 2) (by norm_num) hc hη
