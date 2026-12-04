import OMAStatements.S_arxiv_2302_10249

namespace OMA.P_arxiv_2302_10249

open OMA.S_arxiv_2302_10249 MeasureTheory
open scoped ENNReal

private lemma renyiMoment_ge_one {α : Type} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 1 < r) : 1 ≤ renyiMoment r μ ν := by
  dsimp only [renyiMoment]
  split_ifs with hac
  · -- By Hölder: 1 = ∫ (dμ/dν) dν ≤ (∫ (dμ/dν)^r dν)^(1/r) * (∫ 1 dν)^(1 - 1/r)
    have hr_pos : 0 < r := by linarith
    have hq_conj : r.HolderConjugate (r / (r - 1)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hr, ?_⟩
      have : r - 1 ≠ 0 := by linarith
      field_simp [hr_pos.ne', this]
      ring
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hq_conj
      (f := μ.rnDeriv ν) (g := fun _ => (1 : ℝ≥0∞))
      (μ.measurable_rnDeriv ν).aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ,
      Measure.lintegral_rnDeriv hac] at hhold
    have hpow := ENNReal.rpow_le_rpow hhold hr_pos.le
    rw [ENNReal.one_rpow, ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  · exact le_top

private lemma renyi_nonneg {α : Type} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 1 < r) : 0 ≤ renyi r μ ν := by
  dsimp only [renyi]
  have h1 : 1 ≤ renyiMoment r μ ν := renyiMoment_ge_one μ ν hr
  have hlog : 0 ≤ ENNReal.log (renyiMoment r μ ν) := by
    rw [← ENNReal.log_one]
    exact ENNReal.log_monotone h1
  have hpos : (0 : EReal) ≤ (((r - 1)⁻¹ : ℝ) : EReal) := by
    exact_mod_cast inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ r - 1)
  exact mul_nonneg hpos hlog

theorem solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l hq hl0 hl1
  have hql : 1 < q / l := by
    rw [one_lt_div hl0]; linarith
  have hq1l : 1 < (q - l) / (1 - l) := by
    rw [one_lt_div (by linarith)]; linarith
  have hcoeff_pos : 0 < (q - l) / (q - 1) := div_pos (by linarith) (by linarith)
  by_cases hμν : μ ≪ ν
  · by_cases hνπ : ν ≪ π
    · have hμπ : μ ≪ π := hμν.trans hνπ
      have hconj : (1 / l).HolderConjugate (1 / (1 - l)) := by
        rw [Real.holderConjugate_iff]
        refine ⟨?_, ?_⟩
        · rw [one_lt_div hl0]; exact hl1
        · simp only [one_div, inv_inv, add_sub_cancel]
      -- Main Hölder inequality on renyiMoment q μ π
      have hM : renyiMoment q μ π ≤
          (renyiMoment (q / l) μ ν) ^ l * (renyiMoment ((q - l) / (1 - l)) ν π) ^ (1 - l) := by
        dsimp only [renyiMoment]
        rw [if_pos hμπ, if_pos hμν, if_pos hνπ]
        have hae : (fun x => μ.rnDeriv π x ^ q) =ᵐ[π]
            fun x => (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ l) * ν.rnDeriv π x ^ (q - l) := by
          filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := π) hμν] with x hx
          have hx' : μ.rnDeriv π x = μ.rnDeriv ν x * ν.rnDeriv π x := hx.symm
          rw [hx', ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc,
            ← ENNReal.rpow_add_of_nonneg l (q - l) hl0.le (by linarith), add_sub_cancel]
        rw [lintegral_congr_ae hae]
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq π hconj
          (f := fun x => μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ l)
          (g := fun x => ν.rnDeriv π x ^ (q - l))
          (((μ.measurable_rnDeriv ν).pow_const q).mul ((ν.measurable_rnDeriv π).pow_const l)).aemeasurable
          ((ν.measurable_rnDeriv π).pow_const (q - l)).aemeasurable
        simp only [Pi.mul_apply, one_div_one_div] at hhold
        refine hhold.trans ?_
        refine mul_le_mul' (ENNReal.rpow_le_rpow (le_of_eq ?_) hl0.le)
          (ENNReal.rpow_le_rpow (le_of_eq ?_) (by linarith))
        · have hinner : ∀ x, (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ l) ^ (1 / l) =
              ν.rnDeriv π x * μ.rnDeriv ν x ^ (q / l) := fun x => by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hl0.ne',
              ENNReal.rpow_one, mul_one_div, mul_comm]
          rw [lintegral_congr hinner]
          have hdens := lintegral_withDensity_eq_lintegral_mul π (ν.measurable_rnDeriv π)
            ((μ.measurable_rnDeriv ν).pow_const (q / l))
          rw [Measure.withDensity_rnDeriv_eq ν π hνπ] at hdens
          exact hdens.symm
        · refine lintegral_congr fun x => ?_
          rw [← ENNReal.rpow_mul, mul_one_div]
      -- Take ENNReal.log of both sides
      have hlog : ENNReal.log (renyiMoment q μ π) ≤
          (l : EReal) * ENNReal.log (renyiMoment (q / l) μ ν) +
            ((1 - l : ℝ) : EReal) * ENNReal.log (renyiMoment ((q - l) / (1 - l)) ν π) := by
        calc ENNReal.log (renyiMoment q μ π)
            ≤ ENNReal.log ((renyiMoment (q / l) μ ν) ^ l *
                (renyiMoment ((q - l) / (1 - l)) ν π) ^ (1 - l)) := ENNReal.log_monotone hM
          _ = ENNReal.log ((renyiMoment (q / l) μ ν) ^ l) +
                ENNReal.log ((renyiMoment ((q - l) / (1 - l)) ν π) ^ (1 - l)) :=
              ENNReal.log_mul_add
          _ = (l : EReal) * ENNReal.log (renyiMoment (q / l) μ ν) +
                ((1 - l : ℝ) : EReal) * ENNReal.log (renyiMoment ((q - l) / (1 - l)) ν π) := by
              rw [ENNReal.log_rpow, ENNReal.log_rpow]
      -- Multiply by (q - 1)⁻¹ > 0
      dsimp only [renyi]
      have hq1_pos : (0 : ℝ) < (q - 1)⁻¹ := inv_pos.mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : EReal) ≤ (((q - 1)⁻¹ : ℝ) : EReal) by
        exact_mod_cast hq1_pos.le)
      refine hmul.trans ?_
      have hnn1 : 0 ≤ ENNReal.log (renyiMoment (q / l) μ ν) := by
        rw [← ENNReal.log_one]; exact ENNReal.log_monotone (renyiMoment_ge_one μ ν hql)
      have hnn2 : 0 ≤ ENNReal.log (renyiMoment ((q - l) / (1 - l)) ν π) := by
        rw [← ENNReal.log_one]; exact ENNReal.log_monotone (renyiMoment_ge_one ν π hq1l)
      rw [EReal.left_distrib_of_nonneg (mul_nonneg (by exact_mod_cast hl0.le) hnn1)
        (mul_nonneg (by exact_mod_cast (show 0 ≤ 1 - l by linarith)) hnn2)]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      have hc1 : (((q - 1)⁻¹ : ℝ) : EReal) * (l : EReal) =
          ((((q - l) / (q - 1)) : ℝ) : EReal) * ((((q / l - 1)⁻¹ : ℝ) : EReal)) := by
        rw [← EReal.coe_mul, ← EReal.coe_mul]
        congr 1
        have h1 : q - 1 ≠ 0 := by linarith
        have h2 : q - l ≠ 0 := by linarith
        field_simp [hl0.ne', h1, h2]
      have hc2 : (((q - 1)⁻¹ : ℝ) : EReal) * ((1 - l : ℝ) : EReal) =
          ((((q - l) / (1 - l) - 1)⁻¹ : ℝ) : EReal) := by
        rw [← EReal.coe_mul]
        congr 1
        have h1 : q - 1 ≠ 0 := by linarith
        have h2 : 1 - l ≠ 0 := by linarith
        field_simp [h1, h2]
        ring
      rw [hc1, hc2]
    · -- ¬ ν ≪ π, so second term is ⊤
      have htop : renyi ((q - l) / (1 - l)) ν π = ⊤ := by
        dsimp only [renyi, renyiMoment]
        rw [if_neg hνπ, ENNReal.log_top, EReal.mul_top_of_pos]
        exact_mod_cast inv_pos.mpr (by linarith : 0 < (q - l) / (1 - l) - 1)
      rw [htop]
      have hnn : 0 ≤ ((((q - l) / (q - 1)) : ℝ) : EReal) * renyi (q / l) μ ν :=
        mul_nonneg (by exact_mod_cast hcoeff_pos.le) (renyi_nonneg μ ν hql)
      have hne_bot : ((((q - l) / (q - 1)) : ℝ) : EReal) * renyi (q / l) μ ν ≠ ⊥ :=
        ne_bot_of_le_ne_bot (by simp) hnn
      rw [EReal.add_top_of_ne_bot hne_bot]
      exact le_top
  · -- ¬ μ ≪ ν, so first term is ⊤
    have htop : renyi (q / l) μ ν = ⊤ := by
      dsimp only [renyi, renyiMoment]
      rw [if_neg hμν, ENNReal.log_top, EReal.mul_top_of_pos]
      exact_mod_cast inv_pos.mpr (by linarith : 0 < q / l - 1)
    rw [htop, EReal.mul_top_of_pos (by exact_mod_cast hcoeff_pos)]
    have hnn : 0 ≤ renyi ((q - l) / (1 - l)) ν π := renyi_nonneg ν π hq1l
    have hne_bot : renyi ((q - l) / (1 - l)) ν π ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hnn
    rw [EReal.top_add_of_ne_bot hne_bot]
    exact le_top

end OMA.P_arxiv_2302_10249

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main :=
  OMA.P_arxiv_2302_10249.solution
