import OMAStatements.S_arxiv_1905_09516
import Mathlib

namespace OMA.P_arxiv_1905_09516

open Filter MeasureTheory OMA.S_arxiv_1905_09516
open scoped Topology

theorem cot_nhds {G : Type*} [Group G] [TopologicalSpace G] (φ : G →* G) (hφ : Continuous φ)
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) (n : ℕ) : cotrajectory φ U n ∈ 𝓝 (1 : G) := by
  unfold cotrajectory
  rw [Filter.biInter_finset_mem]
  intro i _
  have h1 : (⇑φ)^[i] 1 = 1 := Function.iterate_fixed (map_one φ) i
  apply (hφ.iterate i).continuousAt.preimage_mem_nhds
  rw [h1]
  exact hU

theorem cot_sub {G : Type*} (φ : G → G) (U : Set G) (n : ℕ) : cotrajectory φ U n ⊆ U := by
  intro x hx
  unfold cotrajectory at hx
  rw [Set.mem_iInter₂] at hx
  exact hx 0 (by simp)

theorem cot_mono {G : Type*} (φ : G → G) (U V : Set G) (h : U ⊆ V) (n : ℕ) :
    cotrajectory φ U n ⊆ cotrajectory φ V n := by
  intro x hx
  unfold cotrajectory at hx ⊢
  rw [Set.mem_iInter₂] at hx ⊢
  exact fun i hi => h (hx i hi)

theorem anti {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (φ : G →* G) (hφ : Continuous φ)
    (U V : CompactNeighborhoods G) (hUV : U.val ⊆ V.val) :
    localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
  unfold localEntropy
  apply Filter.limsup_le_limsup
  · apply Filter.Eventually.of_forall
    intro n
    have hVfin : μ (cotrajectory φ V.val n) ≠ ⊤ :=
      (measure_mono (cot_sub φ V.val n)).trans_lt V.2.1.measure_lt_top |>.ne
    have hUfin : μ (cotrajectory φ U.val n) ≠ ⊤ :=
      (measure_mono (cot_sub φ U.val n)).trans_lt U.2.1.measure_lt_top |>.ne
    have hpos : 0 < μ.real (cotrajectory φ U.val n) := by
      apply ENNReal.toReal_pos
      · exact (μ.measure_pos_of_mem_nhds (cot_nhds φ hφ U.val U.2.2 n)).ne'
      · exact hUfin
    have hle : μ.real (cotrajectory φ U.val n) ≤ μ.real (cotrajectory φ V.val n) :=
      measureReal_mono (cot_mono φ U.val V.val hUV n) hVfin
    have hlog := Real.log_le_log hpos hle
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have key : -Real.log (μ.real (cotrajectory φ V.val n)) / (n + 1 : ℝ) ≤
        -Real.log (μ.real (cotrajectory φ U.val n)) / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    exact EReal.coe_le_coe_iff.mpr key
  all_goals isBoundedDefault

theorem solution_main : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  refine ⟨fun U V h => anti μ φ hφ U V h, ?_⟩
  intro B hB
  apply le_antisymm
  · apply iSup_le
    intro U
    obtain ⟨V, hVB, hVU⟩ := hB U
    exact (anti μ φ hφ V U hVU).trans
      (le_iSup (fun W : B => localEntropy μ φ W.val.val) ⟨V, hVB⟩)
  · apply iSup_le
    intro V
    exact le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val

end OMA.P_arxiv_1905_09516

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main :=
  OMA.P_arxiv_1905_09516.solution_main
