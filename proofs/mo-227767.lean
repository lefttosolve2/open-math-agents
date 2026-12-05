import OMAStatements.S_mo_227767
import Mathlib

/-!
Take `x = 1/2` and `r = (1/c + 1)/4`, so that `0 < r < 1/2` and `c * (2 * r) > 1`. The ball of
radius `r` around `1/2` in the unit interval contains the interval `(1/2 - r, 1/2 + r)`, of length
`2 * r`, while every ball has measure at most `1` (probability measure). Hence `c * (2 * r) ≤ 1`,
a contradiction.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, hball⟩
  have hc0 : 0 < c := by linarith
  have hic : 1 / c < 1 := (div_lt_one hc0).mpr hc
  have hic0 : 0 < 1 / c := by positivity
  have hcc : c * (1 / c) = 1 := mul_one_div_cancel (ne_of_gt hc0)
  have hdiam : Metric.diam (Icc (0 : ℝ) 1) = 1 := by
    rw [Real.diam_Icc zero_le_one, sub_zero]
  set r : ℝ := (1 / c + 1) / 4 with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hr1 : r < 1 / 2 := by rw [hrdef]; linarith
  have hmem : (1 / 2 : ℝ) ∈ unitInterval := ⟨by norm_num, by norm_num⟩
  set x : unitInterval := ⟨1 / 2, hmem⟩ with hxdef
  have h := hball x r hr0 (by rw [hdiam]; exact hr1)
  have hsub : Ioo (1 / 2 - r) (1 / 2 + r) ⊆ Subtype.val '' Metric.ball x r := by
    intro y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hy1 : y ≤ 1 := by linarith [hy.2]
    refine ⟨⟨y, hy0, hy1⟩, ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> simp only [x] <;> linarith [hy.1, hy.2]
  have hlow : ENNReal.ofReal (2 * r) ≤ volume (Metric.ball x r) := by
    rw [unitInterval.volume_apply]
    calc ENNReal.ofReal (2 * r) = volume (Ioo (1 / 2 - r) (1 / 2 + r)) := by
          rw [Real.volume_Ioo]; congr 1; ring
      _ ≤ volume (Subtype.val '' Metric.ball x r) := measure_mono hsub
  have hlowR : 2 * r ≤ (volume (Metric.ball x r)).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top _ _) hlow
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have hupR : (volume (Metric.ball x (2 * r))).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := (volume : Measure unitInterval)) (s := Metric.ball x (2 * r)))
    rwa [ENNReal.toReal_one] at this
  have key : c * (2 * r) = (c * (1 / c) + c) / 2 := by rw [hrdef]; ring
  have : c * (2 * r) ≤ 1 := by
    calc c * (2 * r) ≤ c * (volume (Metric.ball x r)).toReal :=
          mul_le_mul_of_nonneg_left hlowR hc0.le
      _ ≤ _ := h
      _ ≤ 1 := hupR
  rw [key, hcc] at this
  linarith
