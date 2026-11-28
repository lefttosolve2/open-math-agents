import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Compare the stretched exponential with the inverse-square series,
following the p-series approach discussed in event note 162841.
-/

namespace Erdos142ExponentialSummability

open Filter Real

lemma exp_le_inverse_square {j : ℕ} (hj : 0 < j) {t : ℝ}
    (ht : 2 * log (j : ℝ) ≤ t) : ‖exp (-t)‖ ≤ ((j : ℝ) ^ 2)⁻¹ := by
  have hl : log ((j : ℝ) ^ 2) = 2 * log (j : ℝ) := by norm_num [Real.log_pow]
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_log (show 0 < (j : ℝ) ^ 2 by positivity),
    ← exp_neg, exp_le_exp]
  linarith

lemma stretched {a c ε : ℝ} (ha : 0 < a) (hc : 0 < c) (hε : 0 < ε) :
    Summable (fun j : ℕ => exp (-c * ((j : ℝ) * a) ^ ε)) := by
  have hsmall : 0 < c * a ^ ε / 2 := by positivity
  have hlog := ((isLittleO_log_rpow_atTop hε).comp_tendsto
    tendsto_natCast_atTop_atTop).bound hsmall
  refine Summable.of_norm_bounded_eventually_nat
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))) ?_
  filter_upwards [hlog, eventually_gt_atTop (0 : ℕ)] with j hl hj
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hj'),
    abs_of_nonneg (rpow_nonneg (by positivity : 0 ≤ (j : ℝ)) _)] at hl
  rw [neg_mul]
  apply exp_le_inverse_square hj
  rw [mul_rpow (by positivity) ha.le]
  nlinarith only [hl]

end Erdos142ExponentialSummability

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R2.H2 := by

  intro C c e _ hc he

  exact (Erdos142ExponentialSummability.stretched (Real.log_pos (by norm_num)) hc he).mul_left C
