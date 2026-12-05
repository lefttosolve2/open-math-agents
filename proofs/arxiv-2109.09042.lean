import OMAStatements.S_arxiv_2109_09042

open scoped ENNReal
open OMA.S_arxiv_2109_09042

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09042.main := by
  intro M X Y _ _ _ _ _ _ _ _ p hp V hV S T U hU P hP
  have hp' : 0 < p := by linarith
  have hbound : variation p U P ≤ ↑‖S‖₊ * variation p V P * ↑‖T‖₊ := by
    unfold variation
    refine iSup_le fun x => iSup_le fun A => ?_
    by_cases hT : T = 0
    · have hz : ∀ a, U a x.val = 0 := by simp [hU, hT]
      simp [hz, hT, ENNReal.zero_rpow_of_pos, hp', inv_pos.mpr hp']
    have hc : ‖T‖ ≠ 0 := norm_ne_zero_iff.mpr hT
    let c : ℂ := (‖T‖ : ℝ)
    let y : Y := c⁻¹ • T x.val
    have hcy : c • y = T x.val := by
      have hc' : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc
      simp [y, smul_smul, hc']
    have hy : ‖y‖ ≤ 1 := by
      have hnorm : ‖T x.val‖ ≤ ‖T‖ := T.unit_le_opNorm x.val x.property
      simpa [y, c, norm_smul, inv_mul_le_iff₀ (norm_pos_iff.mpr hT)] using hnorm
    let b : ℝ≥0∞ := (↑‖S‖₊ : ℝ≥0∞) * ↑‖T‖₊
    have hpoint (l : List ℕ) :
        (↑‖U (branch A l P) x.val‖₊ : ℝ≥0∞) ≤
          b * ↑‖V (branch A l P) y‖₊ := by
      simp only [b, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      change ‖U (branch A l P) x.val‖ ≤ ‖S‖ * ‖T‖ * ‖V (branch A l P) y‖
      rw [hU, ← hcy, map_smul, map_smul, norm_smul]
      rw [show ‖c‖ = ‖T‖ by simp [c]]
      calc
        _ ≤ ‖T‖ * (‖S‖ * ‖V (branch A l P) y‖) :=
          mul_le_mul_of_nonneg_left (S.le_opNorm _) (norm_nonneg _)
        _ = _ := by ring
    have hs (A' : OrthogonalTree M) :
        (∑ l ∈ terminal A', (↑‖V (branch A' l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹
          ≤ ⨆ (z : {z : Y // ‖z‖ ≤ 1}) (B : OrthogonalTree M),
            (∑ l ∈ terminal B, (↑‖V (branch B l P) z.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := by
      refine le_iSup_of_le ⟨y, hy⟩ ?_
      exact le_iSup (fun B : OrthogonalTree M =>
        (∑ l ∈ terminal B, (↑‖V (branch B l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹) A'
    calc
      _ ≤ (∑ l ∈ terminal A, (b * (↑‖V (branch A l P) y‖₊ : ℝ≥0∞)) ^ p) ^ p⁻¹ :=
        ENNReal.rpow_le_rpow
          (Finset.sum_le_sum fun l _ => ENNReal.rpow_le_rpow (hpoint l) hp'.le)
          (inv_nonneg.mpr hp'.le)
      _ = b * (∑ l ∈ terminal A, (↑‖V (branch A l P) y‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le]
        rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp'.le),
          ENNReal.rpow_rpow_inv hp'.ne']
      _ ≤ _ := by
        calc
          _ ≤ b * (⨆ (z : {z : Y // ‖z‖ ≤ 1}) (B : OrthogonalTree M),
              (∑ l ∈ terminal B, (↑‖V (branch B l P) z.val‖₊ : ℝ≥0∞) ^ p) ^ p⁻¹) :=
            by gcongr; exact hs A
          _ = _ := by unfold b; ac_rfl
  refine ⟨lt_of_le_of_lt hbound (lt_top_iff_ne_top.mpr ?_), hbound⟩
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hV P hP).ne) ENNReal.coe_ne_top
