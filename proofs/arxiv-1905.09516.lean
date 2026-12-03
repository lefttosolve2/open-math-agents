import OMAStatements.S_arxiv_1905_09516

open Filter MeasureTheory
open scoped Topology
open OMA.S_arxiv_1905_09516

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have hanti : ∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
    intro U V hUV
    refine limsup_le_limsup ?_
    filter_upwards with n
    have hsub (A : Set G) : cotrajectory φ A n ⊆ A := by
      intro y hy
      simpa using (Set.mem_iInter₂.mp hy 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n)))
    have hfin (A : CompactNeighborhoods G) : μ (cotrajectory φ A.val n) ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (hsub A.val)) (A.property.1.measure_lt_top)).ne
    have hi (i : ℕ) : (φ^[i]) 1 = 1 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, map_one]
    have hneigh : cotrajectory φ U.val n ∈ 𝓝 (1 : G) := by
      unfold cotrajectory
      apply (Filter.biInter_finset_mem _).2
      intro i _
      have hcont := (hφ.iterate i).continuousAt (x := (1 : G))
      apply hcont.preimage_mem_nhds
      rw [hi i]
      exact U.property.2
    have hpos : 0 < μ.real (cotrajectory φ U.val n) :=
      ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds hneigh).ne' (hfin U)
    have hle : μ.real (cotrajectory φ U.val n) ≤ μ.real (cotrajectory φ V.val n) :=
      measureReal_mono (by
        intro y hy
        exact Set.mem_iInter₂.mpr fun i hi => hUV (Set.mem_iInter₂.mp hy i hi)) (hfin V)
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (Real.log_le_log hpos hle)) (by positivity))
  refine ⟨hanti, fun B hB => le_antisymm (iSup_le fun U => ?_) (iSup_le fun V => ?_)⟩
  · obtain ⟨V, hV, hVU⟩ := hB U
    exact (hanti V U hVU).trans (le_iSup (fun V : B => localEntropy μ φ V.val.val) ⟨V, hV⟩)
  · exact le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val
