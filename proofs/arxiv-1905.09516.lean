import OMAStatements.S_arxiv_1905_09516

open Filter MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have h_anti : ∀ U V : OMA.S_arxiv_1905_09516.CompactNeighborhoods G, U.val ⊆ V.val →
      OMA.S_arxiv_1905_09516.localEntropy μ φ V.val ≤
        OMA.S_arxiv_1905_09516.localEntropy μ φ U.val := by
    intro U V hUV
    apply Filter.limsup_le_limsup _ ⟨⊥, fun _ _ => bot_le⟩ ⟨⊤, Eventually.of_forall fun _ => le_top⟩
    filter_upwards with n
    apply EReal.coe_le_coe_iff.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply neg_le_neg
    apply Real.log_le_log
    · have hfix : ∀ j : ℕ, (φ^[j]) 1 = 1 := fun j => by
        induction j with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_one]
      have h_cotraj_nhds : OMA.S_arxiv_1905_09516.cotrajectory φ U.val n ∈ 𝓝 (1 : G) := by
        rw [OMA.S_arxiv_1905_09516.cotrajectory]
        refine (Filter.biInter_mem (Finset.finite_toSet _)).mpr fun i _ => ?_
        have hcont : Continuous (φ^[i]) := hφ.iterate i
        exact hcont.continuousAt.preimage_mem_nhds (by simpa [hfix i] using U.2.2)
      have h_int_pos : 0 < μ (interior (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n)) :=
        isOpen_interior.measure_pos μ ⟨1, mem_interior_iff_mem_nhds.mpr h_cotraj_nhds⟩
      have h_pos : 0 < μ (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n) :=
        lt_of_lt_of_le h_int_pos (measure_mono interior_subset)
      have h_sub_U : OMA.S_arxiv_1905_09516.cotrajectory φ U.val n ⊆ U.val := by
        intro x hx
        have hx0 := Set.mem_iInter₂.mp hx 0 (Finset.mem_range.mpr (Nat.succ_pos n))
        simpa using hx0
      have h_lt_top : μ (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n) < ⊤ :=
        lt_of_le_of_lt (measure_mono h_sub_U) U.2.1.measure_lt_top
      exact ENNReal.toReal_pos h_pos.ne' h_lt_top.ne
    · have h_sub : OMA.S_arxiv_1905_09516.cotrajectory φ U.val n ⊆
          OMA.S_arxiv_1905_09516.cotrajectory φ V.val n := by
        intro x hx
        rw [OMA.S_arxiv_1905_09516.cotrajectory] at hx ⊢
        exact Set.mem_iInter₂.mpr fun i hi => hUV (Set.mem_iInter₂.mp hx i hi)
      have h_sub_V : OMA.S_arxiv_1905_09516.cotrajectory φ V.val n ⊆ V.val := by
        intro x hx
        have hx0 := Set.mem_iInter₂.mp hx 0 (Finset.mem_range.mpr (Nat.succ_pos n))
        simpa using hx0
      have h_lt_top_V : μ (OMA.S_arxiv_1905_09516.cotrajectory φ V.val n) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono h_sub_V) V.2.1.measure_lt_top).ne
      exact measureReal_mono h_sub h_lt_top_V
  refine ⟨h_anti, fun B hB => le_antisymm ?_ ?_⟩
  · refine iSup_le fun U => ?_
    obtain ⟨V, hVB, hVU⟩ := hB U
    exact le_trans (h_anti V U hVU) (le_iSup (fun W : B => OMA.S_arxiv_1905_09516.localEntropy μ φ W.val.val) ⟨V, hVB⟩)
  · exact iSup_le fun V => le_iSup (fun U : OMA.S_arxiv_1905_09516.CompactNeighborhoods G =>
      OMA.S_arxiv_1905_09516.localEntropy μ φ U.val) V.val
