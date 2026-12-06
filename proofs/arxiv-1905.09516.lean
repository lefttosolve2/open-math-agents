import OMAStatements.S_arxiv_1905_09516

/-!
# Proof of arxiv-1905.09516

Proves Lemma 2.1 of Dikranjan, Giordano Bruno, and Russo:
for a continuous group endomorphism `φ : G →* G` of a locally compact Hausdorff
topological group with Haar measure `μ`, `localEntropy μ φ` is antitone under
inclusion on compact neighborhoods of `1`, and consequently its supremum over
all compact neighborhoods agrees with its supremum over any cofinal neighborhood basis `B`.
-/

namespace OMA.P_arxiv_1905_09516

open Filter MeasureTheory
open scoped Topology ENNReal

private lemma cotrajectory_pos_lt_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (φ : G →* G) (hφ : Continuous φ)
    (U : OMA.S_arxiv_1905_09516.CompactNeighborhoods G) (n : ℕ) :
    0 < μ (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n) ∧
      μ (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n) < ⊤ := by
  have hmem_nhd : OMA.S_arxiv_1905_09516.cotrajectory φ U.val n ∈ 𝓝 (1 : G) := by
    rw [OMA.S_arxiv_1905_09516.cotrajectory]
    refine (Filter.biInter_finset_mem (Finset.range (n + 1))).mpr fun i _ => ?_
    have hcont_i : Continuous (φ^[i]) := hφ.iterate i
    have hfix_i : (φ^[i]) (1 : G) = 1 := by
      have hfix : ∀ k : ℕ, (φ^[k]) (1 : G) = 1 := fun k => by
        induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_one]
      exact hfix i
    have hnhd_i : 𝓝 ((φ^[i]) (1 : G)) = 𝓝 (1 : G) := by rw [hfix_i]
    exact hcont_i.continuousAt.preimage_mem_nhds (by simpa [hnhd_i] using U.2.2)
  obtain ⟨W, hWU, hWopen, h1W⟩ := mem_nhds_iff.mp hmem_nhd
  have hWpos : 0 < μ W := hWopen.measure_pos μ ⟨1, h1W⟩
  have hpos : 0 < μ (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n) :=
    lt_of_lt_of_le hWpos (measure_mono hWU)
  have hsub : OMA.S_arxiv_1905_09516.cotrajectory φ U.val n ⊆ U.val := by
    intro x hx
    have hx0 := Set.mem_iInter₂.mp hx 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    simpa using hx0
  have htop : μ (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) U.2.1.measure_lt_top
  exact ⟨hpos, htop⟩

private lemma localEntropy_antitone {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (φ : G →* G) (hφ : Continuous φ)
    (U V : OMA.S_arxiv_1905_09516.CompactNeighborhoods G) (hUV : U.val ⊆ V.val) :
    OMA.S_arxiv_1905_09516.localEntropy μ φ V.val ≤
      OMA.S_arxiv_1905_09516.localEntropy μ φ U.val := by
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => ?_)
  have hU := cotrajectory_pos_lt_top μ φ hφ U n
  have hV := cotrajectory_pos_lt_top μ φ hφ V n
  have hsub : OMA.S_arxiv_1905_09516.cotrajectory φ U.val n ⊆
      OMA.S_arxiv_1905_09516.cotrajectory φ V.val n := by
    intro x hx
    rw [OMA.S_arxiv_1905_09516.cotrajectory] at hx ⊢
    exact Set.mem_iInter₂.mpr fun i hi => hUV (Set.mem_iInter₂.mp hx i hi)
  have hU_real_pos : 0 < μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n) :=
    ENNReal.toReal_pos hU.1.ne' hU.2.ne
  have hreal_le : μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n) ≤
      μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ V.val n) :=
    measureReal_mono hsub hV.2.ne
  have hlog_le : Real.log (μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n)) ≤
      Real.log (μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ V.val n)) :=
    Real.log_le_log hU_real_pos hreal_le
  have hneg : -Real.log (μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ V.val n)) / (n + 1 : ℝ) ≤
      -Real.log (μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n)) / (n + 1 : ℝ) :=
    div_le_div_of_nonneg_right (neg_le_neg hlog_le) (by positivity)
  have hereal : (((-Real.log (μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ V.val n)) / (n + 1 : ℝ) :
      ℝ) : EReal)) ≤
      ((((-Real.log (μ.real (OMA.S_arxiv_1905_09516.cotrajectory φ U.val n)) / (n + 1 : ℝ) :
      ℝ) : EReal))) :=
    EReal.coe_le_coe_iff.mpr hneg
  dsimp only
  simpa only [← EReal.coe_neg, ← EReal.coe_div] using hereal

end OMA.P_arxiv_1905_09516

open OMA.S_arxiv_1905_09516 OMA.P_arxiv_1905_09516

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have hant : ∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val :=
    fun U V hUV => localEntropy_antitone μ φ hφ U V hUV
  refine ⟨hant, ?_⟩
  intro B hB
  refine le_antisymm ?_ ?_
  · refine iSup_le fun U => ?_
    obtain ⟨V, hVB, hVU⟩ := hB U
    exact le_trans (hant V U hVU) (le_iSup (fun W : B => localEntropy μ φ W.val.val) ⟨V, hVB⟩)
  · refine iSup_le fun V => ?_
    exact le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val
