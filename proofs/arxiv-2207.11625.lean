import OMAStatements.S_arxiv_2207_11625

namespace OMA.P_arxiv_2207_11625

open OMA.S_arxiv_2207_11625 MeasureTheory Metric
open scoped ENNReal

theorem solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  intro n A s t hs hst
  have hts : 0 < t - s := sub_pos.mpr hst
  constructor
  · intro δ hδ0 hδ1
    have hδ_ne0 : δ ≠ 0 := hδ0.ne'
    have hδ_ne_top : δ ≠ ⊤ := ne_top_of_lt hδ1
    have hδpow_ne0 : δ ^ (t - s) ≠ 0 := (ENNReal.rpow_pos hδ0 hδ_ne_top).ne'
    have hδpow_ne_top : δ ^ (t - s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hts.le hδ_ne_top
    have hpt : ∀ U : Set (EuclideanSpace ℝ (Fin n)),
        (if ediam U < δ then ediam U ^ t else ∞) ≤
          δ ^ (t - s) * (if ediam U < δ then ediam U ^ s else ∞) := by
      intro U
      by_cases hU : ediam U < δ
      · rw [if_pos hU, if_pos hU]
        have hadd : ediam U ^ t = ediam U ^ (t - s) * ediam U ^ s := by
          rw [← ENNReal.rpow_add_of_nonneg (t - s) s hts.le hs, sub_add_cancel]
        rw [hadd]
        exact mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hU.le hts.le) bot_le
      · rw [if_neg hU, if_neg hU, ENNReal.mul_top hδpow_ne0]
    rw [cutoffCost, cutoffCost, OuterMeasure.boundedBy_apply, OuterMeasure.boundedBy_apply,
      ENNReal.mul_iInf_of_ne hδpow_ne0 hδpow_ne_top]
    refine le_iInf fun f => ?_
    rw [ENNReal.mul_iInf_of_ne hδpow_ne0 hδpow_ne_top]
    refine le_iInf fun hf => ?_
    refine le_trans (iInf₂_le f hf) ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [ENNReal.mul_iSup]
    exact iSup_mono fun _ => hpt (f i)
  · intro hfin
    -- Use Measure.hausdorffMeasure_apply
    have hle_all : ∀ δ : ℝ≥0∞, 0 < δ → δ ≠ ⊤ →
        Measure.hausdorffMeasure t A ≤ δ ^ (t - s) * Measure.hausdorffMeasure s A := by
      intro δ hδ0 hδ_top
      have hδpow_ne0 : δ ^ (t - s) ≠ 0 := (ENNReal.rpow_pos hδ0 hδ_top).ne'
      have hδpow_top : δ ^ (t - s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hts.le hδ_top
      rw [Measure.hausdorffMeasure_apply]
      refine iSup₂_le fun r hr => ?_
      let r' : ℝ≥0∞ := min r δ
      have hr'_pos : 0 < r' := lt_min hr hδ0
      have hr'_le_r : r' ≤ r := min_le_left r δ
      have hr'_le_δ : r' ≤ δ := min_le_right r δ
      have hmono : (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : A ⊆ ⋃ i, u i)
            (_ : ∀ i, ediam (u i) ≤ r), ∑' i, ⨆ (_ : (u i).Nonempty), ediam (u i) ^ t) ≤
          (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : A ⊆ ⋃ i, u i)
            (_ : ∀ i, ediam (u i) ≤ r'), ∑' i, ⨆ (_ : (u i).Nonempty), ediam (u i) ^ t) :=
        le_iInf fun u => le_iInf fun hcov => le_iInf fun hdiam =>
          iInf_le_of_le u (iInf_le_of_le hcov (iInf_le _ fun i => (hdiam i).trans hr'_le_r))
      refine hmono.trans ?_
      have hstep : (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : A ⊆ ⋃ i, u i)
            (_ : ∀ i, ediam (u i) ≤ r'), ∑' i, ⨆ (_ : (u i).Nonempty), ediam (u i) ^ t) ≤
          δ ^ (t - s) * (⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : A ⊆ ⋃ i, u i)
            (_ : ∀ i, ediam (u i) ≤ r'), ∑' i, ⨆ (_ : (u i).Nonempty), ediam (u i) ^ s) := by
        rw [ENNReal.mul_iInf_of_ne hδpow_ne0 hδpow_top]
        refine le_iInf fun u => ?_
        rw [ENNReal.mul_iInf_of_ne hδpow_ne0 hδpow_top]
        refine le_iInf fun hcov => ?_
        rw [ENNReal.mul_iInf_of_ne hδpow_ne0 hδpow_top]
        refine le_iInf fun hdiam => ?_
        refine le_trans (iInf_le_of_le u (iInf_le_of_le hcov (iInf_le _ hdiam))) ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [ENNReal.mul_iSup]
        refine iSup_mono fun _ => ?_
        have hadd : ediam (u i) ^ t = ediam (u i) ^ (t - s) * ediam (u i) ^ s := by
          rw [← ENNReal.rpow_add_of_nonneg (t - s) s hts.le hs, sub_add_cancel]
        rw [hadd]
        exact mul_le_mul_of_nonneg_right
          (ENNReal.rpow_le_rpow ((hdiam i).trans hr'_le_δ) hts.le) bot_le
      refine hstep.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      rw [Measure.hausdorffMeasure_apply]
      exact le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
        ⨅ (u : ℕ → Set (EuclideanSpace ℝ (Fin n))) (_ : A ⊆ ⋃ i, u i)
          (_ : ∀ i, ediam (u i) ≤ r), ∑' i, ⨆ (_ : (u i).Nonempty), ediam (u i) ^ s) r' hr'_pos
    have hzero : Measure.hausdorffMeasure t A ≤ 0 := by
      have htend_pow : Filter.Tendsto (fun δ : ℝ≥0∞ => δ ^ (t - s)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h : Filter.Tendsto (fun δ : ℝ≥0∞ => δ ^ (t - s)) (nhds 0) (nhds ((0 : ℝ≥0∞) ^ (t - s))) :=
          (ENNReal.continuous_rpow_const (y := t - s)).tendsto (0 : ℝ≥0∞)
        rw [ENNReal.zero_rpow_of_pos hts] at h
        exact h.mono_left nhdsWithin_le_nhds
      have htend_mul : Filter.Tendsto
          (fun δ : ℝ≥0∞ => δ ^ (t - s) * Measure.hausdorffMeasure s A)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have h := ENNReal.Tendsto.mul_const htend_pow (Or.inr hfin)
        rwa [zero_mul] at h
      have hev : ∀ᶠ δ : ℝ≥0∞ in nhdsWithin 0 (Set.Ioi 0),
          Measure.hausdorffMeasure t A ≤ δ ^ (t - s) * Measure.hausdorffMeasure s A := by
        have hmem : Set.Ioo (0 : ℝ≥0∞) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
          Ioo_mem_nhdsGT zero_lt_one
        filter_upwards [hmem] with δ hδ
        exact hle_all δ hδ.1 (ne_top_of_lt (hδ.2.trans ENNReal.one_lt_top))
      exact ge_of_tendsto htend_mul hev
    exact le_antisymm hzero bot_le

end OMA.P_arxiv_2207_11625

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main :=
  OMA.P_arxiv_2207_11625.solution
