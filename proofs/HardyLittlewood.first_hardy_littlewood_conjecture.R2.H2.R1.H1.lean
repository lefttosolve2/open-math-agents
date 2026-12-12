import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

-- Shortened from @csjune, retaining the original chord lemma and dilation argument.
/-!
# Recover linear growth from a quadratic primitive

For a monotone function, the adjacent backward and forward integral averages bound
its value. The quadratic asymptotic at the dilations 1 − h and 1 + h gives errors
of size c h / 2 on either side.
-/

open Filter MeasureTheory
open scoped Topology

private theorem primitive_chord {F : ℝ → ℝ} (hF : Monotone F) {a b : ℝ} (hab : a ≤ b) :
    (b - a) * F a ≤ (∫ t in 0..b, F t) - (∫ t in 0..a, F t) ∧
    (∫ t in 0..b, F t) - (∫ t in 0..a, F t) ≤ (b - a) * F b := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (a := 0) (b := a) (μ := volume))
    (hF.intervalIntegrable (b := b))
  have hdiff : (∫ t in 0..b, F t) - (∫ t in 0..a, F t) = ∫ t in a..b, F t := by
    linarith
  rw [hdiff]
  constructor
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab (intervalIntegrable_const : IntervalIntegrable
        (fun _ : ℝ => F a) volume a b) hF.intervalIntegrable (fun t ht => hF ht.1)
  · simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab hF.intervalIntegrable (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ => F b) volume a b) (fun t ht => hF ht.2)

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1.H1 := by
  intro F c hF hc hB
  let B := fun x : ℝ => ∫ t in 0..x, F t
  change Tendsto (fun x : ℝ => B x / x ^ 2) atTop (𝓝 (c / 2)) at hB
  have scaled (u : ℝ) (hu : 0 < u) :
      Tendsto (fun x : ℝ => B (u * x) / x ^ 2) atTop (𝓝 (c / 2 * u ^ 2)) := by
    have ht := (hB.comp (tendsto_id.const_mul_atTop hu)).mul_const (u ^ 2)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change B (u * x) / (u * x) ^ 2 * u ^ 2 = B (u * x) / x ^ 2
    field_simp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let h := min (1 / 2 : ℝ) (ε / (c + 1))
  have hc1 : 0 < c + 1 := by linarith
  have hh : 0 < h := lt_min (by norm_num) (div_pos hε hc1)
  have hsmall : h ≤ (1 / 2 : ℝ) := min_le_left _ _
  have heps : c * h / 2 < ε := by
    have haux : h * (c + 1) ≤ ε := (le_div_iff₀ hc1).mp (min_le_right _ _)
    nlinarith [mul_nonneg hc hh.le]
  have hgap := mul_lt_mul_of_pos_right heps hh
  have lo := (hB.sub (scaled (1-h) (by linarith))).eventually_const_lt
    (show (c-ε)*h < c/2 - c/2*(1-h)^2 by linarith)
  have hi := ((scaled (1+h) (by linarith)).sub hB).eventually_lt_const
    (show c/2*(1+h)^2 - c/2 < (c+ε)*h by linarith)
  filter_upwards [eventually_gt_atTop (0 : ℝ), lo, hi] with x hx hl hu
  have hp := mul_pos hh hx
  have ha := (primitive_chord hF (show (1-h)*x ≤ x by linarith)).2
  have hb := (primitive_chord hF (show x ≤ (1+h)*x by linarith)).1
  change (c-ε)*h < B x / x^2 - B ((1-h)*x) / x^2 at hl
  change B ((1+h)*x) / x^2 - B x / x^2 < (c+ε)*h at hu
  rw [← sub_div, lt_div_iff₀ (sq_pos_of_pos hx)] at hl
  rw [← sub_div, div_lt_iff₀ (sq_pos_of_pos hx)] at hu
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hx, div_lt_iff₀ hx]
  constructor <;> apply lt_of_mul_lt_mul_left _ hp.le
  · linarith only [hl.trans_le ha]
  · linarith only [hb.trans_lt hu]

