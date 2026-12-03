import OMAStatements.S_arxiv_2109_09042

open scoped ENNReal
open OMA.S_arxiv_2109_09042

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042.main := by
  intro M X Y _ _ _ _ _ _ _ _ p hp V hV S T U hU P hP
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hbound : variation p U P ≤ ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by
    rw [variation]
    refine iSup_le fun x => iSup_le fun tr => ?_
    by_cases hT0 : ‖T‖₊ = 0
    · have hTeq : T = 0 := nnnorm_eq_zero.mp hT0
      have hsum0 : ∑ l ∈ terminal tr, (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [hU, hTeq, ContinuousLinearMap.zero_apply, map_zero, map_zero, nnnorm_zero,
          ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hp_pos]
      rw [hsum0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)]
      exact bot_le
    · have hTpos : (0 : ℝ) < ‖T‖ := by
        have : (0 : NNReal) < ‖T‖₊ := pos_iff_ne_zero.mpr hT0
        exact_mod_cast this
      let y : Y := ((‖T‖ : ℂ)⁻¹) • T x.val
      have hy_le : ‖y‖ ≤ 1 := by
        dsimp only [y]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
        calc
          ‖T‖⁻¹ * ‖T x.val‖ ≤ ‖T‖⁻¹ * (‖T‖ * ‖x.val‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm x.val) (inv_nonneg.mpr hTpos.le)
          _ = ‖x.val‖ := inv_mul_cancel_left₀ hTpos.ne' _
          _ ≤ 1 := x.2
      let ysub : {y : Y // ‖y‖ ≤ 1} := ⟨y, hy_le⟩
      have hterm : ∀ l ∈ terminal tr,
          (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p ≤
            ((↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞)) ^ p * (↑‖V (branch tr l P) ysub.val‖₊ : ℝ≥0∞) ^ p := by
        intro l _
        have hTx : T x.val = (‖T‖ : ℂ) • y := by
          dsimp only [y]
          rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hTpos.ne'), one_smul]
        have hnorm : ‖U (branch tr l P) x.val‖ ≤ ‖S‖ * ‖T‖ * ‖V (branch tr l P) ysub.val‖ := by
          rw [hU, hTx, map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
          calc
            ‖T‖ * ‖S (V (branch tr l P) y)‖ ≤ ‖T‖ * (‖S‖ * ‖V (branch tr l P) y‖) :=
              mul_le_mul_of_nonneg_left (S.le_opNorm _) hTpos.le
            _ = ‖S‖ * ‖T‖ * ‖V (branch tr l P) ysub.val‖ := by ring
        have hnn : (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ≤
            (↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞) * (↑‖V (branch tr l P) ysub.val‖₊ : ℝ≥0∞) := by
          rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
          exact_mod_cast hnorm
        calc
          (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p
              ≤ ((↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞) * (↑‖V (branch tr l P) ysub.val‖₊ : ℝ≥0∞)) ^ p :=
            ENNReal.rpow_le_rpow hnn hp_pos.le
          _ = ((↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞)) ^ p * (↑‖V (branch tr l P) ysub.val‖₊ : ℝ≥0∞) ^ p :=
            ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      have hsum_le :
          (∑ l ∈ terminal tr, (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p) ≤
            ((↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞)) ^ p *
              ∑ l ∈ terminal tr, (↑‖V (branch tr l P) ysub.val‖₊ : ℝ≥0∞) ^ p := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      calc
        (∑ l ∈ terminal tr, (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹
            ≤ (((↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞)) ^ p *
                ∑ l ∈ terminal tr, (↑‖V (branch tr l P) ysub.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow hsum_le (inv_nonneg.mpr hp_pos.le)
        _ = (((↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞)) ^ p) ^ p⁻¹ *
              (∑ l ∈ terminal tr, (↑‖V (branch tr l P) ysub.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
          ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp_pos.le)
        _ = (↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞) *
              (∑ l ∈ terminal tr, (↑‖V (branch tr l P) ysub.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one]
        _ ≤ (↑‖S‖₊ : ℝ≥0∞) * (↑‖T‖₊ : ℝ≥0∞) * variation p V P := by
          gcongr
          exact le_iSup_of_le ysub (le_iSup_of_le tr le_rfl)
        _ = ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by ring
  refine ⟨?_, hbound⟩
  refine lt_of_le_of_lt hbound ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (hV P hP)) ENNReal.coe_lt_top
