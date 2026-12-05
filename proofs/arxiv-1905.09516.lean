import OMAStatements.S_arxiv_1905_09516
import Mathlib

open Filter MeasureTheory Topology OMA.S_arxiv_1905_09516

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have key : ∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
    intro U V hUV
    unfold localEntropy
    refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
    have hsub : cotrajectory φ U.val n ⊆ cotrajectory φ V.val n := by
      unfold cotrajectory
      exact Set.iInter₂_mono fun i _ => Set.preimage_mono hUV
    have hVfin : μ (cotrajectory φ V.val n) ≠ ⊤ := by
      have h0 : cotrajectory φ V.val n ⊆ V.val := by
        unfold cotrajectory
        intro g hg
        have := Set.mem_iInter₂.mp hg 0 (by simp)
        simpa using this
      exact ((measure_mono h0).trans_lt V.property.1.measure_lt_top).ne
    have hUnhds : cotrajectory φ U.val n ∈ 𝓝 (1 : G) := by
      unfold cotrajectory
      refine (biInter_finset_mem _).mpr fun i _ => ?_
      have hc : Continuous (φ^[i]) := hφ.iterate i
      have h1 : (φ^[i]) 1 = 1 := Function.iterate_fixed (map_one φ) i
      apply hc.continuousAt.preimage_mem_nhds
      rw [h1]; exact U.property.2
    have hUpos : 0 < μ.real (cotrajectory φ U.val n) := by
      have h1 : 0 < μ (cotrajectory φ U.val n) := Measure.measure_pos_of_mem_nhds μ hUnhds
      have h2 : μ (cotrajectory φ U.val n) ≠ ⊤ :=
        ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.mpr hVfin)).ne
      exact ENNReal.toReal_pos h1.ne' h2
    have hle : μ.real (cotrajectory φ U.val n) ≤ μ.real (cotrajectory φ V.val n) :=
      measureReal_mono hsub hVfin
    have hlog := Real.log_le_log hUpos hle
    have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have h3 : -Real.log (μ.real (cotrajectory φ V.val n)) / ((n:ℝ) + 1)
        ≤ -Real.log (μ.real (cotrajectory φ U.val n)) / ((n:ℝ) + 1) := by
      apply div_le_div_of_nonneg_right _ hn.le
      linarith
    have h4 := EReal.coe_le_coe_iff.mpr h3
    rw [EReal.coe_div, EReal.coe_div, EReal.coe_neg, EReal.coe_neg] at h4
    exact h4
  refine ⟨key, fun B hB => le_antisymm ?_ ?_⟩
  · refine iSup_le fun U => ?_
    obtain ⟨V, hVB, hVU⟩ := hB U
    exact (key V U hVU).trans (le_iSup (fun W : B => localEntropy μ φ W.val.val) ⟨V, hVB⟩)
  · exact iSup_le fun V => le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val
