import OMAStatements.S_arxiv_2109_09042

open scoped ENNReal BigOperators

namespace Arxiv210909042Proof

open OMA.S_arxiv_2109_09042

lemma main_proof : type_of% @OMA.S_arxiv_2109_09042.main := by
  intro M X Y _ _ _ _ _ _ _ _ p hp V hV S T U hU P hP
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpinv : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
  have hle : variation p U P ≤ (‖S‖₊ : ℝ≥0∞) * variation p V P * (‖T‖₊ : ℝ≥0∞) := by
    unfold variation
    refine iSup_le fun x => iSup_le fun tr => ?_
    by_cases hT0 : ‖T‖ = 0
    · have hTx0 : T x.val = 0 := by
        have h1 := T.le_opNorm x.val
        rw [hT0, zero_mul] at h1
        exact norm_le_zero_iff.mp h1
      have hterm0 : ∀ l ∈ terminal tr, (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p = 0 := fun l _ => by
        rw [hU, hTx0, map_zero, map_zero, nnnorm_zero, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hp0]
      rw [Finset.sum_eq_zero hterm0, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp0)]
      exact zero_le
    · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
      let y : {y : Y // ‖y‖ ≤ 1} := ⟨(‖T‖⁻¹ : ℂ) • T x.val, by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
        calc ‖T‖⁻¹ * ‖T x.val‖ ≤ ‖T‖⁻¹ * (‖T‖ * ‖x.val‖) :=
              mul_le_mul_of_nonneg_left (T.le_opNorm x.val) (inv_nonneg.mpr hTpos.le)
          _ = ‖x.val‖ := by field_simp [hT0]
          _ ≤ 1 := x.2⟩
      have hTx : T x.val = (‖T‖ : ℂ) • y.val := by
        dsimp only [y]
        rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hT0, Complex.ofReal_one, one_smul]
      have hterm : ∀ l ∈ terminal tr,
          (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p ≤
            ((‖S‖₊ : ℝ≥0∞) * (‖T‖₊ : ℝ≥0∞)) ^ p * (↑‖V (branch tr l P) y.val‖₊ : ℝ≥0∞) ^ p := by
        intro l _
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        refine ENNReal.rpow_le_rpow ?_ hp0.le
        rw [hU, hTx, map_smul, map_smul]
        have h1 : ‖(‖T‖ : ℂ) • S (V (branch tr l P) y.val)‖ ≤
            ‖S‖ * ‖T‖ * ‖V (branch tr l P) y.val‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hTpos.le]
          calc ‖T‖ * ‖S (V (branch tr l P) y.val)‖
              ≤ ‖T‖ * (‖S‖ * ‖V (branch tr l P) y.val‖) :=
                mul_le_mul_of_nonneg_left (S.le_opNorm _) hTpos.le
            _ = ‖S‖ * ‖T‖ * ‖V (branch tr l P) y.val‖ := by ring
        have h1' : (‖(‖T‖ : ℂ) • S (V (branch tr l P) y.val)‖₊ : NNReal) ≤
            ‖S‖₊ * ‖T‖₊ * ‖V (branch tr l P) y.val‖₊ := by
          exact_mod_cast h1
        exact_mod_cast h1'
      have hsum : (∑ l ∈ terminal tr, (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p) ≤
          ((‖S‖₊ : ℝ≥0∞) * (‖T‖₊ : ℝ≥0∞)) ^ p *
            ∑ l ∈ terminal tr, (↑‖V (branch tr l P) y.val‖₊ : ℝ≥0∞) ^ p := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      calc (∑ l ∈ terminal tr, (↑‖U (branch tr l P) x.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹
          ≤ (((‖S‖₊ : ℝ≥0∞) * (‖T‖₊ : ℝ≥0∞)) ^ p *
              ∑ l ∈ terminal tr, (↑‖V (branch tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
            ENNReal.rpow_le_rpow hsum hpinv
        _ = (((‖S‖₊ : ℝ≥0∞) * (‖T‖₊ : ℝ≥0∞)) ^ p) ^ p⁻¹ *
              (∑ l ∈ terminal tr, (↑‖V (branch tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ :=
            ENNReal.mul_rpow_of_nonneg _ _ hpinv
        _ = (‖S‖₊ : ℝ≥0∞) * (‖T‖₊ : ℝ≥0∞) *
              (∑ l ∈ terminal tr, (↑‖V (branch tr l P) y.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := by
            rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one]
        _ ≤ (‖S‖₊ : ℝ≥0∞) * (‖T‖₊ : ℝ≥0∞) *
              (⨆ y' : {y : Y // ‖y‖ ≤ 1}, ⨆ tr' : OrthogonalTree M,
                (∑ l ∈ terminal tr', (↑‖V (branch tr' l P) y'.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            exact le_iSup_of_le y (le_iSup_of_le tr le_rfl)
        _ = (‖S‖₊ : ℝ≥0∞) *
              (⨆ y' : {y : Y // ‖y‖ ≤ 1}, ⨆ tr' : OrthogonalTree M,
                (∑ l ∈ terminal tr', (↑‖V (branch tr' l P) y'.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹) *
              (‖T‖₊ : ℝ≥0∞) := by
            ring
  refine ⟨?_, hle⟩
  refine lt_of_le_of_lt hle ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top (hV P hP)) ENNReal.coe_lt_top

end Arxiv210909042Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042.main :=
  Arxiv210909042Proof.main_proof
