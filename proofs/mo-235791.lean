import OMAStatements.S_mo_235791
import Mathlib

open MeasureTheory Set Metric in
theorem OMA.solution : type_of% @OMA.S_mo_235791.main := by
  intro n T b f hb hfs hfc
  obtain ⟨hbm, C, hC⟩ := hb
  have hfcont : Continuous f := hfs.continuous
  have hf : MemLp f 2 volume := hfcont.memLp_of_hasCompactSupport hfc
  have hbB : ∀ (x : OMA.S_mo_235791.X n) (r : ℝ), 0 < r →
      MemLp b 2 (volume.restrict (ball x r)) := by
    intro x r hr
    have hfin : IsFiniteMeasure (volume.restrict (ball x r)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have h1 : MemLp (fun y => b y - OMA.S_mo_235791.ballMean b x r) 2
        (volume.restrict (ball x r)) := by
      refine ⟨hbm.restrict.sub aestronglyMeasurable_const, ?_⟩
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num) (by norm_num)]
      have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by simp
      rw [h2]
      refine lt_of_le_of_lt (hC x r hr) ?_
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
    have h3 : MemLp (fun _ : OMA.S_mo_235791.X n => OMA.S_mo_235791.ballMean b x r) 2
        (volume.restrict (ball x r)) := memLp_const _
    have h4 := h1.add h3
    have h5 : (fun y => b y - OMA.S_mo_235791.ballMean b x r) +
        (fun _ : OMA.S_mo_235791.X n => OMA.S_mo_235791.ballMean b x r) = b := by
      funext y
      simp
    rwa [h5] at h4
  obtain ⟨M, hM⟩ := hfcont.bounded_above_of_compact_support hfc
  obtain ⟨R, hR0, hR⟩ := hfc.isCompact.isBounded.subset_ball_lt 0 (0 : OMA.S_mo_235791.X n)
  have hbf : MemLp (fun x => b x * f x) 2 volume := by
    have h1 : MemLp (fun x => b x * f x) 2
        (volume.restrict (ball (0 : OMA.S_mo_235791.X n) R)) := by
      refine (hbB 0 R hR0).of_le_mul (c := M) ?_ ?_
      · exact (hbm.mul hfcont.aestronglyMeasurable).restrict
      · refine Filter.Eventually.of_forall fun x => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)
    have h2 := (memLp_indicator_iff_restrict (measurableSet_ball)).2 h1
    have h3 : (ball (0 : OMA.S_mo_235791.X n) R).indicator (fun x => b x * f x)
        = fun x => b x * f x := by
      funext x
      by_cases hx : x ∈ ball (0 : OMA.S_mo_235791.X n) R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hR h))
        rw [h0, mul_zero]
    rwa [h3] at h2
  refine ⟨hf, hbf, ?_⟩
  have hA : LocallyIntegrable (fun x => b x * (T (hf.toLp f)) x) volume := by
    intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    exact (hbB x 1 one_pos).integrable_mul
      ((Lp.memLp (T (hf.toLp f))).restrict (ball x 1))
  have hB : LocallyIntegrable (fun x => (T (hbf.toLp (fun y => b y * f y))) x) volume :=
    (Lp.memLp _).locallyIntegrable one_le_two
  exact hA.sub hB
