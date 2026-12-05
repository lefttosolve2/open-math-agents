import OMAStatements.S_mo_235791
import Mathlib
open MeasureTheory Set Metric
open scoped ENNReal
open OMA.S_mo_235791
theorem OMA.solution : type_of% @OMA.S_mo_235791.main := by
  intro n T b f hb hf hfc
  obtain ⟨hbm, C, hC⟩ := hb
  have hloc (x : X n) (r : ℝ) (hr : 0 < r) :
      MemLp b 2 (volume.restrict (ball x r)) := by
    have hfin : volume (ball x r) < ∞ := measure_ball_lt_top
    let : IsFiniteMeasure (volume.restrict (ball x r)) := ⟨by simpa using hfin⟩
    let c := ballMean b x r
    have hosc : MemLp (fun y ↦ b y - c) 2 (volume.restrict (ball x r)) := by
      refine ⟨hbm.restrict.sub aestronglyMeasurable_const, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      simpa only [ENNReal.toReal_ofNat, c] using
        (lt_of_le_of_lt (hC x r hr) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)).ne
    have hsum := hosc.add (memLp_const (p := (2 : ℝ≥0∞)) (μ := volume.restrict (ball x r)) c)
    simpa [Pi.add_def] using hsum
  have hcont : Continuous f := hf.continuous
  have hf2 : MemLp f 2 volume := hcont.memLp_of_hasCompactSupport hfc
  have hfTop : MemLp f ∞ volume := hcont.memLp_of_hasCompactSupport hfc
  obtain ⟨r, hr, hkr⟩ : ∃ r : ℝ, 0 < r ∧ tsupport f ⊆ ball (0 : X n) r := by
    obtain ⟨s, hs⟩ := (Metric.isBounded_iff_subset_ball (0 : X n)).mp hfc.isBounded
    exact ⟨max s 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hs.trans (ball_subset_ball (le_max_left _ _))⟩
  have hprod : MemLp (fun x ↦ b x * f x) 2 (volume.restrict (ball (0 : X n) r)) :=
    (hfTop.restrict _).mul' (hloc 0 r hr)
  have hprod2 : MemLp (fun x ↦ b x * f x) 2 volume := by
    have hi := (memLp_indicator_iff_restrict (p := (2 : ℝ≥0∞)) measurableSet_ball).2 hprod
    convert hi using 1
    ext x
    by_cases hx : x ∈ ball (0 : X n) r
    · simp [hx]
    · have hfx : f x = 0 := by
        by_contra hn
        exact hx (hkr (subset_tsupport _ hn))
      simp [hx, hfx]
  refine ⟨hf2, hprod2, ?_⟩
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  let : IsFiniteMeasure (volume.restrict (ball x 1)) := ⟨by simpa using (measure_ball_lt_top (μ := (volume : Measure (X n))) (x := x) (r := (1 : ℝ)))⟩
  apply Integrable.sub
  · apply memLp_one_iff_integrable.mp
    exact ((Lp.memLp (T (hf2.toLp f))).restrict _).mul' (hloc x 1 zero_lt_one)
  · exact ((Lp.memLp (T (hprod2.toLp _))).restrict _).integrable (by norm_num)
