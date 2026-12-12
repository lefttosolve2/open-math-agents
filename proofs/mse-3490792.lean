import OMAStatements.S_mse_3490792
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3490792.main := by
  intro f hf hlim
  have hg : Filter.Tendsto (fun x => f x + 1 / f x - 2) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have := hlim.sub_const 2
    rw [sub_self] at this
    exact this
  have hs : Filter.Tendsto (fun x => Real.sqrt (2 * (f x + 1 / f x - 2))) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have h2 := hg.const_mul 2
    rw [mul_zero] at h2
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    exact h3
  have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) {0}ᶜ, f x + 1 / f x - 2 < 1 / 2 :=
    hg.eventually (gt_mem_nhds (by norm_num))
  have hbound : ∀ᶠ x in nhdsWithin (0 : ℝ) {0}ᶜ, ‖f x - 1‖ ≤ Real.sqrt (2 * (f x + 1 / f x - 2)) := by
    filter_upwards [hev] with x hx
    have hfx := hf x
    have hne : f x ≠ 0 := hfx.ne'
    have key : (f x - 1) ^ 2 = f x * (f x + 1 / f x - 2) := by
      first | (field_simp; ring) | field_simp
    have hg0 : 0 ≤ f x + 1 / f x - 2 := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_neg_of_pos_of_neg hfx hc, sq_nonneg (f x - 1)]
    have hf2 : f x < 2 := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_lt_mul_of_pos_left hx hfx, mul_nonneg (sub_nonneg.mpr hc) (by linarith : (0 : ℝ) ≤ 2 * f x - 1)]
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right hf2.le hg0]
  have hd : Filter.Tendsto (fun x => f x - 1) (nhdsWithin 0 {0}ᶜ) (nhds 0) := squeeze_zero_norm' hbound hs
  have hlim1 : Filter.Tendsto f (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h4 := hd.add_const 1
    rw [zero_add] at h4
    refine h4.congr (fun x => ?_)
    ring
  refine ⟨hlim1, ?_⟩
  have e2 : ∀ᶠ x in nhdsWithin (0 : ℝ) {0}ᶜ, f x < 2 := hlim1.eventually (gt_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at e2
  obtain ⟨δ, hδ, hδ'⟩ := e2
  refine ⟨δ, hδ, 2, fun x hx0 hxδ => ?_⟩
  have hx : x ≠ 0 := abs_pos.mp hx0
  have hdist : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact hxδ
  have hlt : f x < 2 := hδ' hdist hx
  rw [abs_of_pos (hf x)]
  exact hlt.le
