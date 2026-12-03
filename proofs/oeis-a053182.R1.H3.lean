import OMAReductions.R_oeis_a053182_R1
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split the logarithmic integral at x/(log x)^3. The first interval has
negligible length on the scale x/(log x)^2; on the second interval log t
is uniformly asymptotic to log x. -/

open Filter Asymptotics Real MeasureTheory
open scoped Topology

namespace LogSquareIntegral

private theorem integrable_weight {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun x : ℝ => 1/log x ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hx1 : 1 < x := by
    rcases Set.mem_uIcc.mp hx with h | h
    · exact ha.trans_le h.1
    · exact hb.trans_le h.1
  have hl := Real.continuousAt_log (zero_lt_one.trans hx1).ne'
  exact (continuousAt_const.div (hl.pow 2) (pow_ne_zero _ (log_pos hx1).ne')).continuousWithinAt

private theorem bounds {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (b-a)/(log b)^2 ≤ (∫ t in a..b, 1/(log t)^2) ∧
      (∫ t in a..b, 1/(log t)^2) ≤ (b-a)/(log a)^2 := by
  have hi := integrable_weight ha (ha.trans_le hab)
  have anti {r s : ℝ} (hr : 1 < r) (hrs : r ≤ s) :
      1 / log s ^ 2 ≤ 1 / log r ^ 2 :=
    one_div_le_one_div_of_le (pow_pos (log_pos hr) 2)
      (pow_le_pow_left₀ (log_pos hr).le (log_le_log (zero_lt_one.trans hr) hrs) 2)
  constructor
  · calc
      _ = ∫ _t in a..b, 1/(log b)^2 := by simp [smul_eq_mul, div_eq_mul_inv]
      _ ≤ _ := intervalIntegral.integral_mono_on hab (by simp) hi
        (fun t ht => anti (ha.trans_le ht.1) ht.2)
  · calc
      _ ≤ ∫ _t in a..b, 1/(log a)^2 := intervalIntegral.integral_mono_on hab hi (by simp)
        (fun t ht => anti ha ht.1)
      _ = _ := by simp [smul_eq_mul, div_eq_mul_inv]

theorem equivalent :
    (fun x : ℝ => ∫ t in (2 : ℝ)..x, 1/(log t)^2) ~[atTop]
      (fun x : ℝ => x/(log x)^2) := by
  let u := fun x : ℝ => x/(log x)^3
  have hu : Tendsto u atTop atTop := by
    refine ((Real.tendsto_exp_div_pow_atTop 3).comp Real.tendsto_log_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [Function.comp_def, u, exp_log hx]
  have hll : Tendsto (fun x : ℝ => log (log x) / log x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  have hratio : Tendsto (fun x => log (u x) / log x) atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1-3*(log (log x) / log x)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (hll.const_mul 3) :
        Tendsto (fun x : ℝ => 1-3*(log (log x) / log x)) atTop (𝓝 (1-3*0)))
    apply h.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx' := (zero_lt_one.trans hx).ne'
    have hl := (log_pos hx).ne'
    dsimp only [u]
    rw [log_div hx' (pow_ne_zero _ hl), log_pow]
    push_cast
    field_simp [hl] <;> ring
  have hhigh : Tendsto (fun x : ℝ => (1 / (log 2)^2) / log x +
      (log (u x) / log x)⁻¹ ^ 2) atTop (𝓝 1) := by
    have hz : Tendsto (fun x : ℝ => (1/(log 2)^2) / log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using hz.add ((hratio.inv₀ (by norm_num)).pow 2)
  have hlow : Tendsto (fun x : ℝ => 1-2/x) atTop (𝓝 1) := by
    have hz : Tendsto (fun x : ℝ => 2/x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds.sub hz :
      Tendsto (fun x : ℝ => 1-2/x) atTop (𝓝 (1-0)))
  apply isEquivalent_of_tendsto_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hl := log_pos (show 1 < x by linarith)
    have hg := div_pos hx0 (pow_pos hl 2)
    change 1-2/x ≤ (∫ t in (2:ℝ)..x, 1/log t ^ 2)/(x/log x ^ 2)
    calc
      _ = ((x-2)/log x ^ 2)/(x/log x ^ 2) := by field_simp [hx0.ne', hl.ne'] <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right ((bounds (by norm_num) hx.le).1) hg.le
  · filter_upwards [eventually_gt_atTop (2:ℝ), hu.eventually_gt_atTop 2,
        Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx hux hl
    have hx0 : 0 < x := by linarith
    have hp : 0 < log x := by linarith
    have hu0 : 0 < u x := by linarith
    have hlu := log_pos (show 1 < u x by linarith)
    have h2 := log_pos (by norm_num : (1:ℝ) < 2)
    have hux' : u x ≤ x := div_le_self hx0.le (one_le_pow₀ hl.le)
    have hi : (∫ t in (2:ℝ)..x, 1/log t^2) ≤ u x/(log 2)^2 + x/(log (u x))^2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := u x)
        (integrable_weight (by norm_num) (by linarith))
        (integrable_weight (by linarith) (by linarith))]
      exact (add_le_add (bounds (by norm_num) hux.le).2 (bounds (by linarith) hux').2).trans
        (add_le_add (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))
    change (∫ t in (2:ℝ)..x, 1/log t^2)/(x/log x ^ 2) ≤ _
    calc
      _ ≤ (u x/(log 2)^2 + x/(log (u x))^2) / (x/(log x)^2) :=
        div_le_div_of_nonneg_right hi (div_pos hx0 (pow_pos hp 2)).le
      _ = _ := by
        rw [show u x / (log 2)^2 = (x/(log x)^3)/(log 2)^2 from rfl]
        field_simp [hx0.ne', hp.ne', h2.ne', hlu.ne'] <;> ring

end LogSquareIntegral

theorem OMA.solution : OMA.R_oeis_a053182_R1.H3 := LogSquareIntegral.equivalent
