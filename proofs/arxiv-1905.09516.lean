import OMAStatements.S_arxiv_1905_09516

open OMA.S_arxiv_1905_09516 Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have hcompact (U : CompactNeighborhoods G) (n : ℕ) :
      IsCompact (cotrajectory φ U.val n) := by
    refine U.2.1.of_isClosed_subset ?_ ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        U.2.1.isClosed.preimage (hφ.iterate i)
    · intro x hx
      have hzero := Set.mem_iInter.mp (Set.mem_iInter.mp hx 0)
        (Finset.mem_range.mpr (Nat.zero_lt_succ n))
      exact hzero
  have hpos (U : CompactNeighborhoods G) (n : ℕ) :
      0 < μ.real (cotrajectory φ U.val n) := by
    have hnb : cotrajectory φ U.val n ∈ 𝓝 (1 : G) := by
      apply (biInter_finset_mem _).mpr
      intro i _
      have hiter := (hφ.iterate i).tendsto (1 : G)
      rw [Function.iterate_fixed φ.map_one] at hiter
      exact hiter U.2.2
    exact ENNReal.toReal_pos (ne_of_gt (μ.measure_pos_of_mem_nhds hnb))
      (hcompact U n).measure_lt_top.ne
  have hmono (U V : CompactNeighborhoods G) (hUV : U.val ⊆ V.val) :
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
    refine limsup_le_limsup ?_
      (isCoboundedUnder_le_of_le atTop fun _ => bot_le)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => le_top))
    refine Eventually.of_forall fun n => ?_
    have hsub : cotrajectory φ U.val n ⊆ cotrajectory φ V.val n := by
      unfold cotrajectory
      exact Set.iInter_mono fun i => Set.iInter_mono fun _ => Set.preimage_mono hUV
    have hlog := Real.log_le_log (hpos U n)
      (measureReal_mono hsub (hcompact V n).measure_lt_top.ne)
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (neg_le_neg hlog) (by positivity))
  refine ⟨hmono, fun B hB => le_antisymm ?_ ?_⟩
  · refine iSup_le fun U => ?_
    obtain ⟨V, hV, hVU⟩ := hB U
    exact (hmono V U hVU).trans (le_iSup (fun V : B => localEntropy μ φ V.val.val) ⟨V, hV⟩)
  · exact iSup_le fun V => le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val
