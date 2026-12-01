import OMAStatements.S_mo_441448
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology Set Metric

private lemma open_ratio (ν μ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (x a : ℝ) (hx : x ∈ μ.support)
    (h : Tendsto (fun r => ν.real (closedBall x r) / μ.real (closedBall x r)) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun r => ν.real (ball x r) / μ.real (ball x r)) (𝓝[>] 0) (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h (closedBall_mem_nhds a (half_pos hε)))
  apply mem_nhdsGT_iff_exists_Ioo_subset.mpr
  refine ⟨δ, hδ, ?_⟩
  intro r hr
  obtain ⟨u, hu, hur, hut⟩ := exists_seq_strictMono_tendsto' hr.1
  have he : (⋃ n, closedBall x (u n)) = ball x r := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact closedBall_subset_ball (hur n).2 hn
    · intro hy
      have H : ∀ᶠ n in atTop, dist y x < u n := hut (Ioi_mem_nhds (mem_ball.mp hy))
      obtain ⟨n, hn⟩ := H.exists
      exact mem_iUnion.mpr ⟨n, mem_closedBall.mpr hn.le⟩
  have hm : Monotone (fun n => closedBall x (u n)) := fun i j hij => closedBall_subset_closedBall (hu.monotone hij)
  have lim (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Tendsto (fun n => ρ.real (closedBall x (u n))) atTop (𝓝 (ρ.real (ball x r))) := by
    have H := tendsto_measure_iUnion_atTop (μ := ρ) hm
    rw [he] at H
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp H
  have hp := (Measure.mem_support_iff_forall x).mp hx (ball x r) (ball_mem_nhds x hr.1)
  have hn : μ.real (ball x r) ≠ 0 := (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)).ne'
  have H := isClosed_closedBall.mem_of_tendsto ((lim ν).div (lim μ) hn) (Eventually.of_forall (fun n => hsub (show u n ∈ Ioo 0 δ from ⟨(hur n).1, (hur n).2.trans hr.2⟩)))
  exact (mem_closedBall.mp H).trans_lt (half_lt_self hε)

theorem OMA.solution : type_of% @OMA.S_mo_441448.main := by
  intro Ω _ P _ X Y hX hY C hC
  let μ := P.map X
  let f := fun x => condDistrib Y X P x C
  have hf : Measurable f := (condDistrib Y X P).measurable_coe hC
  let ν := μ.withDensity f
  have hn (s : Set ℝ) (hs : MeasurableSet s) : ν s = P (Y ⁻¹' C ∩ X ⁻¹' s) := by
    rw [show ν s = ∫⁻ x in s, f x ∂P.map X from withDensity_apply _ hs, setLIntegral_map hs hf hX, inter_comm]
    exact setLIntegral_preimage_condDistrib hX hY.aemeasurable hC hs
  letI : IsFiniteMeasure ν := ⟨by rw [hn univ MeasurableSet.univ]; exact measure_lt_top _ _⟩
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, Measure.rnDeriv_withDensity μ hf, μ.support_mem_ae] with x hx he hs
  change ν.rnDeriv μ x = f x at he
  rw [he] at hx
  have hc := (ENNReal.tendsto_toReal (show f x ≠ ⊤ from measure_ne_top _ _)).comp hx
  have h := open_ratio ν μ x (f x).toReal hs (by simpa only [Function.comp_def, ENNReal.toReal_div, Measure.real] using hc)
  change Tendsto (fun r => P.real (Y ⁻¹' C ∩ X ⁻¹' ball x r) / P.real (X ⁻¹' ball x r)) _ _
  simpa only [Measure.real, hn _ measurableSet_ball, μ, Measure.map_apply hX measurableSet_ball] using h
