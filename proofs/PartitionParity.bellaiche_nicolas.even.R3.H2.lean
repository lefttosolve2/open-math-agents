import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R3
import Mathlib

namespace PartParityBridge

open Filter

theorem bound : (fun X : ℝ => Real.sqrt X * Real.log (Real.log X)) =O[atTop]
    fun X : ℝ => X ^ (5 / 8 : ℝ) := by
  refine Asymptotics.IsBigO.of_bound 8 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]; exact hX
  have hll0 : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlog1
  have hll : Real.log (Real.log X) ≤ Real.log X :=
    le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hlogX : Real.log X ≤ X ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) :=
    Real.log_le_rpow_div hXpos.le (by norm_num)
  have h18 : X ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) = 8 * X ^ (1 / 8 : ℝ) := by ring
  have hsplit : X ^ (5 / 8 : ℝ) = Real.sqrt X * X ^ (1 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hXpos]
    norm_num
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  rw [Real.norm_of_nonneg (mul_nonneg hs0 hll0),
    Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), hsplit]
  have : Real.log (Real.log X) ≤ 8 * X ^ (1 / 8 : ℝ) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left this hs0]

end PartParityBridge

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R3.H2 :=
  PartParityBridge.bound
