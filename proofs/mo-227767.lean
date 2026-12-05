import OMAStatements.S_mo_227767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, h⟩
  have hdiam : Metric.diam (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.diam_Icc (by norm_num)]; norm_num
  rw [hdiam] at h
  have hc0 : 0 < c := by linarith
  have hinv : 1 / c < 1 := by rw [div_lt_one hc0]; exact hc
  have hinv0 : 0 < 1 / c := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (1 + 1 / c) / 4 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r < 1 / 2 := by rw [hr]; linarith
  obtain ⟨x, hx⟩ : ∃ x : unitInterval, (x : ℝ) = 1 / 2 :=
    ⟨⟨1 / 2, by constructor <;> norm_num⟩, rfl⟩
  have key := h x r hr0 hr1
  have hupper : (MeasureTheory.volume (Metric.ball x (2 * r))).toReal ≤ 1 := by
    have h1 := MeasureTheory.prob_le_one
      (μ := (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
      (s := Metric.ball x (2 * r))
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
    simpa using h2
  have himg : Subtype.val '' (Metric.ball x r) = Set.Ioo (1 / 2 - r) (1 / 2 + r) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt, hx] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨y, ⟨by linarith, by linarith⟩⟩, ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt, hx]
      exact ⟨by linarith, by linarith⟩
  have hlower : (MeasureTheory.volume (Metric.ball x r)).toReal = 2 * r := by
    rw [unitInterval.volume_apply, himg, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hlower] at key
  have hcr : c * (2 * r) = (c + 1) / 2 := by
    rw [hr]; field_simp; norm_num
  linarith
