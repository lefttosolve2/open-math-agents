import OMAStatements.S_arxiv_1905_09516
import Mathlib

/-!
Every cotrajectory of a compact neighbourhood U of 1 is a compact-bounded neighbourhood of 1,
so its Haar measure is finite and positive. Cotrajectories are monotone in U, hence so are
their measures and the logarithms, and the limsup reverses the order. The equality of the
suprema follows from monotonicity and the basis property.
-/

open OMA.S_arxiv_1905_09516 in
open Filter MeasureTheory in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have hsubU : ∀ (U : Set G) (n : ℕ), cotrajectory (⇑φ) U n ⊆ U := by
    intro U n x hx
    exact Set.mem_iInter₂.mp hx 0 (Finset.mem_range.mpr (Nat.succ_pos n))
  have hfin : ∀ (U : CompactNeighborhoods G) (n : ℕ), μ (cotrajectory (⇑φ) U.val n) ≠ ⊤ :=
    fun U n => ((measure_mono (hsubU U.val n)).trans_lt U.property.1.measure_lt_top).ne
  have hpos : ∀ (U : CompactNeighborhoods G) (n : ℕ), 0 < μ.real (cotrajectory (⇑φ) U.val n) := by
    intro U n
    have hnhds : cotrajectory (⇑φ) U.val n ∈ 𝓝 (1 : G) := by
      refine (Filter.biInter_finset_mem _).mpr fun i _ => ?_
      have h1 : (⇑φ)^[i] 1 = 1 := iterate_map_one φ i
      exact (hφ.iterate i).continuousAt.preimage_mem_nhds (by rw [h1]; exact U.property.2)
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ hnhds).ne' (hfin U n)
  have hmono : ∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
    intro U V hUV
    unfold localEntropy
    refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)
    have hsub : cotrajectory (⇑φ) U.val n ⊆ cotrajectory (⇑φ) V.val n :=
      Set.iInter₂_mono fun _ _ => Set.preimage_mono hUV
    have hlog : Real.log (μ.real (cotrajectory (⇑φ) U.val n))
        ≤ Real.log (μ.real (cotrajectory (⇑φ) V.val n)) :=
      Real.log_le_log (hpos U n) (measureReal_mono hsub (hfin V n))
    have hd : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have key : -Real.log (μ.real (cotrajectory (⇑φ) V.val n)) / ((n : ℝ) + 1)
        ≤ -Real.log (μ.real (cotrajectory (⇑φ) U.val n)) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (neg_le_neg hlog) hd.le
    have key' := EReal.coe_le_coe_iff.mpr key
    exact key'
  refine ⟨hmono, fun B hB => le_antisymm ?_ ?_⟩
  · refine iSup_le fun U => ?_
    obtain ⟨V, hVB, hVU⟩ := hB U
    exact (hmono V U hVU).trans
      (le_iSup (fun W : B => localEntropy μ φ W.val.val) ⟨V, hVB⟩)
  · exact iSup_le fun V => le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val
